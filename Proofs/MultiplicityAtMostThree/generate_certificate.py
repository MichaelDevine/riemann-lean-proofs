# Michael Devine | mike@circumjovial.com | https://circumjovial.com
"""Regenerate the M20 Lean arrays from the deposited at-most-three.json."""

import json
import sys
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path


OUTPUT = Path(__file__).resolve().parent


def integer_gram(matrix):
    """Return S, w and V such that S A = V diag(w) Vᵀ, with S,w positive integers."""
    order = len(matrix)
    schur = [row[:] for row in matrix]
    columns = []
    weights = []
    for k in range(order):
        pivot = schur[k][k]
        assert pivot > 0
        column = [Fraction(0)] * k + schur[k][k:]
        denominator = lcm(*(q.denominator for q in column))
        integers = [int(q * denominator) for q in column]
        content = reduce(gcd, integers)
        columns.append([x // content for x in integers])
        weights.append(Fraction(content**2, denominator**2) / pivot)
        for i in range(k + 1, order):
            for j in range(i, order):
                schur[i][j] -= column[i] * column[j] / pivot

    scale = lcm(*(q.denominator for q in weights))
    numerators = [int(q * scale) for q in weights]
    factor = list(map(list, zip(*columns)))
    for i in range(order):
        for j in range(order):
            assert matrix[i][j] * scale == sum(
                numerators[k] * factor[i][k] * factor[j][k] for k in range(order)
            )
    return scale, numerators, factor


def array(entries):
    return '#[' + ', '.join(map(str, entries)) + ']'


def table(rows):
    return '#[\n  ' + ',\n  '.join(array(row) for row in rows) + '\n]'


def write_module(name, body):
    (OUTPUT / (name + '.lean')).write_text(
        '-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com\n'
        'import Mathlib\n\nnamespace ZenodoM20\n\n' + body + '\nend ZenodoM20\n'
    )


def main(path):
    witness = json.loads(path.read_text())
    scale = witness['scale']
    triangle = witness['real_upper']
    overrides = witness['imag_interior_upper']
    assert scale == 10**8 and [len(row) for row in triangle] == list(range(33, 0, -1))
    assert [len(row) for row in overrides] == list(range(19, 0, -2))
    assert Fraction(*witness['theta']) == Fraction(49999, 100000)
    h = Fraction(*witness['h'])
    assert h == Fraction(9999, 10000)
    real = [[Fraction(triangle[min(i, j)][abs(i-j)], scale) for j in range(33)] for i in range(33)]
    imag = [row[1:] for row in real[1:]]
    for i, row in enumerate(overrides):
        for j, value in enumerate(row, i):
            imag[12+i][12+j] = imag[12+j][12+i] = Fraction(value, scale)

    global_slack = [row[:] for row in real]
    global_slack[0][0] -= Fraction(4074498144, 10**15)
    indices = [0, *range(13, 33)]
    local_slack = [[real[i][j] for j in indices] for i in indices]
    bound = Fraction(1000223778830, 10**12)
    multiplier = Fraction(505377504, 10**9)
    local_slack[0][0] -= bound + multiplier * (1/h - 4)
    for j in range(1, 21):
        local_slack[0][j] += multiplier
        local_slack[j][0] += multiplier

    write_module('ZenodoM20Data',
        '/-- Upper triangles of the two coefficient blocks in the deposit. -/\n'
        'def realTriangle : Array (Array Int) := ' + table(triangle) + '\n\n'
        'def imagOverrides : Array (Array Int) := ' + table(overrides) + '\n')
    for name, matrix in [('Imag', imag), ('Global', global_slack), ('Local', local_slack)]:
        scale, weights, factor = integer_gram(matrix)
        key = name.lower()
        options = 'set_option maxHeartbeats 0 in\n' if name == 'Global' else ''
        write_module('ZenodoM20' + name + 'Data',
            f'def {key}Scale : Int := {scale}\n\n'
            f'def {key}Weights : Array Int := ' + array(weights) + '\n\n'
            f'{options}def {key}Factor : Array (Array Int) := ' + table(factor) + '\n')
        print(f'{name}: {len(matrix)}×{len(matrix)} entries checked, scale has {scale.bit_length()} bits')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the arithmetic assertions.')
    main(Path(sys.argv[1]))
