/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0
   Adapted from the proof-term transport in Kristian Muri Knausgård's official
   knausgard-rh-localised-simple-71338 source. The source credits Claude for
   drafting and additional GPT-6.2 Astra assistance with earlier modules.
   Changed parameter, namespace, kernel-code dependency roots, and overrides.
   No theorem is accepted unless Lean's addDecl checks the transported proof. -/
import LocalisedPublic
import Lean

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FortyBoxMixed
structure Family where
  w : ℝ → ℕ → ℝ
  bounded : ∀ L k, |w L k| ≤ 1

theorem Family.abs_mul_le (g : Family) (z L : ℝ) (k : ℕ) :
    |z * g.w L k| ≤ |z| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (g.bounded L k)

end FortyBoxMixed

section FortyBoxTransport

open Lean Elab Command Meta Term

namespace FortyBoxMixed.Transport

def pre : Name := `FortyBoxMixed

def tapType : Expr := .const `FortyBoxMixed.Family []

def bases : List Name := [`LowBand.bcoefP, `PrincipalBand.mollifier,
    `Distinct67.WPD.molCoef, `Distinct67.Bmol]

def inBHB (env : Environment) (n : Name) : Bool :=
  !pre.isPrefixOf n && ((`BHB).isPrefixOf n || (`LowBand).isPrefixOf n ||
    (`PrincipalBand).isPrefixOf n || (`Distinct67).isPrefixOf n || (`D9).isPrefixOf n ||
    bases.any (fun k => (env.getModuleIdxFor? k).isSome &&
      env.getModuleIdxFor? n == env.getModuleIdxFor? k))

def cone (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let bs : NameSet := bases.foldl NameSet.insert {}
  let mut memo : Std.HashMap Name Bool := {}
  let mut visiting : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!
    stack := stack.pop
    if memo.contains n then continue
    if bs.contains n then
      memo := memo.insert n true
      continue
    if !inBHB env n then
      memo := memo.insert n false
      continue
    match env.find? n with
    | none => memo := memo.insert n false
    | some ci =>
      let deps := ci.getUsedConstantsAsSet
      if done then
        memo := memo.insert n (deps.toList.any fun k => memo.getD k false)
      else if !visiting.contains n then

        visiting := visiting.insert n
        stack := stack.push (n, true)
        for k in deps do
          if !memo.contains k && !visiting.contains k then stack := stack.push (k, false)
  return memo.fold (fun acc k v => if v then acc.insert k else acc) {}

def subst (env : Environment) (g : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const k ls => if env.contains (pre ++ k) then some (mkApp (.const (pre ++ k) ls) g) else none
    | _ => none

def gfv : Expr := .fvar ⟨`_forty_box_mixed⟩

def abstractPi (env : Environment) (e : Expr) : Expr :=
  .forallE `g tapType ((subst env gfv e).abstract #[gfv]) .default

def abstractLam (env : Environment) (e : Expr) : Expr :=
  .lam `g tapType ((subst env gfv e).abstract #[gfv]) .default

structure St where
  done : NameSet := {}
  failed : Std.HashMap Name String := {}
  primary : Array Name := #[]

partial def transport (cn : NameSet) (n : Name) (explore := false) : StateRefT St CoreM Bool := do
  if (← getEnv).contains (pre ++ n) then return true
  if !cn.contains n then return true
  if (← get).failed.contains n then return false
  if bases.contains n then
    modify fun s => { s with failed := s.failed.insert n "base constant without a supplied version",
                             primary := s.primary.push n }
    return false
  let ci ← getConstInfo n
  unless ci matches .thmInfo _ | .defnInfo _ do
    modify fun s => { s with failed := s.failed.insert n "not a definition or theorem",
                             primary := s.primary.push n }
    return false
  for k in ci.getUsedConstantsAsSet do
    if k != n then
      unless ← transport cn k explore do
        modify fun s => { s with failed := s.failed.insert n s!"depends on {k}" }
        return false
  let env ← getEnv
  let name := pre ++ n
  let decl : Declaration ← match ci with
    | .thmInfo t =>
      let tv : TheoremVal := { t with name := name, type := abstractPi env t.type,
                                      value := abstractLam env t.value, all := [name] }
      pure (Declaration.thmDecl tv)
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      let dv : DefinitionVal := { d with name := name, type := abstractPi env d.type,
                                         value := abstractLam env d.value, all := [name] }
      pure (Declaration.defnDecl dv)
    | _ => throwError "unreachable"
  try
    addDecl decl
    if decl matches .defnDecl _ then modifyEnv (addNoncomputable · name)
    modify fun s => { s with done := s.done.insert n }
    return true
  catch ex =>

    unless explore do setEnv env
    let msg ← ex.toMessageData.toString
    modify fun s => { s with failed := s.failed.insert n (msg.take 400).toString,
                             primary := s.primary.push n }
    return explore

elab "#boxmixed_transport " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n).run {}
  if st.primary.isEmpty then
    logInfo m!"transported {st.done.size} declarations (cone {cn.size})"
  else
    let lines := st.primary.toList.map fun n => m!"\n• {n}: {st.failed.getD n ""}"
    logError (m!"{st.primary.size} declarations failed ({st.done.size} transported):" ++
      MessageData.joinSep lines "")

elab "#boxmixed_explore " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n true).run {}
  let lines := st.primary.toList.map fun n => m!"\n• {n}: {(st.failed.getD n "").take 150}"
  logError (m!"EXPLORE: {st.primary.size} declarations failed ({st.done.size} transported, cone {cn.size}):" ++
    MessageData.joinSep lines "")

def transportedType (n : Name) : CommandElabM (Expr × List Name) := do
  let env ← getEnv
  let ci ← getConstInfo n
  let cn := cone env #[n]
  let (_, st) ← liftCoreM <| (ci.type.getUsedConstantsAsSet.toList.forM fun k =>
    discard <| transport cn k).run {}
  unless st.primary.isEmpty do
    throwError m!"the statement of {n} needs declarations that failed: {st.primary.toList}"
  return (abstractPi (← getEnv) ci.type, ci.levelParams)

elab "#boxmixed_stmt " id:ident : command => do
  let (ty, _) ← transportedType id.getId
  logInfo m!"{ty}"

elab "boxmixed_theorem " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the proof of {n}"
    let tv : TheoremVal := { name := pre ++ n, levelParams := lps, type := ty, value := v }
    addDecl (.thmDecl tv)

elab "boxmixed_def " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the definition of {n}"
    let dv : DefinitionVal := { name := pre ++ n, levelParams := lps, type := ty, value := v,
                                hints := .abbrev, safety := .safe }
    addDecl (.defnDecl dv)
    modifyEnv (addNoncomputable · (pre ++ n))

end FortyBoxMixed.Transport
end FortyBoxTransport

boxmixed_def LowBand.bcoefP := fun g P θ T k => LowBand.bcoefP P θ T k * g.w (Real.log T) k
boxmixed_def PrincipalBand.mollifier := fun g F L k => PrincipalBand.mollifier F L k * g.w L k
boxmixed_def Distinct67.WPD.molCoef := fun g P θ T k =>
  Distinct67.WPD.molCoef P θ T k * g.w (Real.log T) k
#boxmixed_transport LowBand.BmolP
boxmixed_def Distinct67.Bmol := fun g P θ T s =>
  FortyBoxMixed.LowBand.BmolP g (fun x => P.eval x) θ T s

boxmixed_theorem LowBand.abs_b_le := fun g D {_} hM {_} hT {k} hk =>
  (g.abs_mul_le _ _ k).trans (LowBand.abs_b_le D hM hT hk)

boxmixed_theorem LowBand.b_eq_zero_of_not_squarefree := fun g D {T} {k} hk => by
  change D.b T k * g.w (Real.log T) k = 0
  rw [LowBand.b_eq_zero_of_not_squarefree D hk, zero_mul]

boxmixed_theorem Distinct67.WPD.bcoefP_eq_mollifier := fun g D {T} hT {k} hk =>
  congrArg (fun z : ℝ => z * g.w (Real.log T) k)
    (Distinct67.WPD.bcoefP_eq_mollifier D hT hk)

boxmixed_theorem Distinct67.WPD.L1.abs_mollifier_le := fun g D {T} hT {k} hk =>
  (g.abs_mul_le _ (Real.log T) k).trans (Distinct67.WPD.L1.abs_mollifier_le D hT hk)

boxmixed_theorem Distinct67.WPD.Asm.molCoef_eq_b := fun g P {θ} hθ hθ' {T} hT {k} hk =>
  congrArg (fun z : ℝ => z * g.w (Real.log T) k)
    (Distinct67.WPD.Asm.molCoef_eq_b P hθ hθ' hT hk)

boxmixed_theorem Distinct67.WPD.Asm.molCoef_eq_zero := fun g P {θ} hθ {T} hT {k} hk => by
  change Distinct67.WPD.molCoef P θ T k * g.w (Real.log T) k = 0
  rw [Distinct67.WPD.Asm.molCoef_eq_zero P hθ hT hk, zero_mul]

#boxmixed_transport Distinct67.WPD.Asm.mixed_core
#check FortyBoxMixed.Distinct67.WPD.Asm.mixed_core
#print axioms FortyBoxMixed.Distinct67.WPD.Asm.mixed_core
