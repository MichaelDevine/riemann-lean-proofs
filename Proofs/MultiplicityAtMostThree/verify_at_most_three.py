# Michael Devine | mike@circumjovial.com | https://circumjovial.com
"""Verify the rational at-most-three certificate using only Python's standard library."""

import json
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb
from pathlib import Path


def gram_entry(theta, m, d, n, e):
    """Bui–Goldston–Milinovich–Montgomery, Theorem 4, at zero shifts.

    g1=x^d, g2=x^e, Q1=(-x)^m, Q2=(-x)^n.  Since Q1(0)=Q2(0)=0,
    the differentiated expression simplifies to theta^-1 U(V-JK)+HV.
    U,V integrate the products of the two translated tapers and operators,
    respectively. H,JK are the corresponding products of separate integrals.
    """
    value = F(0)
    for i in (0, 1):
        for j in (0, 1):
            u = F(d**i * e**j, d + e - i - j + 1)
            h = F(d**i * e**j, (d - i + 1)*(e - j + 1))
            k, l = 1-i, 1-j
            sign_weight = (-1)**(m+n) * m**k * n**l * theta**(k+l)
            v = sign_weight / (m+n-k-l+1)
            jk = sign_weight / ((m-k+1)*(n-l+1))
            value += u*(v-jk)/theta + h*v
    return value


def integrate_bin(power, lower, upper, h, degree=1):
    """Integral of x^power times ((1-x/h)/h)^degree on [lower,upper]."""
    return sum(
        F((-1)**k * comb(degree, k), power+k+1) *
        (upper**(power+k+1) - lower**(power+k+1)) / h**(degree+k)
        for k in range(degree+1)
    )


def reflected(theta, h, m, d, lower, upper):
    def moment(k):
        return integrate_bin(k, lower, upper, h)
    taper_mean = theta/(d+1)
    integral = (F(1, m+1)+taper_mean)*moment(0)
    integral -= (1+taper_mean)*moment(m) + moment(m+1)/(m+1)
    if lower < theta:
        for degree, weight in ((d, F(1, m+1)), (d+1, taper_mean)):
            integral -= weight * sum(
                (-1)**j * comb(degree, j) / theta**j *
                integrate_bin(j, lower, min(upper, theta), h)
                for j in range(degree+1)
            )
    return (-1)**(m-1) * integral


def positive_definite(matrix):
    """Exact Schur complements with pivots strictly positive."""
    a = [row[:] for row in matrix]
    assert all(len(row)==len(a) for row in a)
    assert all(a[i][j]==a[j][i] for i in range(len(a)) for j in range(i))
    for i in range(len(a)):
        assert a[i][i] > 0
        for j in range(i+1, len(a)):
            multiplier = a[j][i]/a[i][i]
            for k in range(j, len(a)):
                a[k][j] -= multiplier*a[k][i]


def verify_derivative_witness():
    rows = [
        [17568, 4008, -1032, -456, 336, -56],
        [-41040, 19800, -864, -1680, 336],
        [26208, -25536, 8960, -1120],
    ]
    indices = [(j, d) for j, row in enumerate(rows, 1) for d in range(1, len(row) + 1)]
    # gram_entry uses unsigned derivatives. Transfer the signs to the coefficients.
    b = [(-1)**(j-1) * F(rows[j-1][d-1], 5527) for j, d in indices]
    theta = F(1, 2)
    mean = [(-1)**(j-1) * (F(1, j+1) + theta/(d+1)) for j, d in indices]
    for index, expected in zip(indices, mean):
        observed = sum(gram_entry(theta, *index, *other) * c for other, c in zip(indices, b))
        assert observed == expected
    assert sum(m*c for m, c in zip(mean, b)) == F(27507, 27635)
    print("Three-derivative witness:", F(27507, 27635))


def main():
    verify_derivative_witness()
    w = json.loads(Path(__file__).with_name("at-most-three.json").read_text())
    theta, h = F(*w["theta"]), F(*w["h"])
    assert 0 < theta < F(1, 2) and 0 < h < 1
    bins = 20
    detectors = [(m,d) for m in range(1,4) for d in range(1,5)]
    start = 1+len(detectors)
    size = start+bins
    scale = w["scale"]
    assert scale > 0 and len(w["real_upper"]) == size
    real = [[F(0)]*size for _ in range(size)]
    for i, row in enumerate(w["real_upper"]):
        assert len(row) == size-i
        for j, num in enumerate(row, i):
            real[i][j] = real[j][i] = F(num, scale)
    # For all unknown forward moments reproduce the real coefficient exactly.
    imag = [row[1:] for row in real[1:]]
    assert len(w["imag_interior_upper"]) == bins//2
    for i, row in enumerate(w["imag_interior_upper"]):
        assert len(row) == bins-2*i-1
        for j, num in enumerate(row, i):
            assert (i+j+2)*h/bins < 1
            a, b = start-1+i, start-1+j
            imag[a][b] = imag[b][a] = F(num, scale)
    positive_definite(imag)

    expected = real[0][0]
    for a,(m,d) in enumerate(detectors,1):
        expected += 2*real[0][a]*(-1)**(m-1)*(F(1,m+1)+theta/(d+1))
        for b,(n,e) in enumerate(detectors,1):
            expected += real[a][b]*gram_entry(theta,m,d,n,e)
    for i in range(bins):
        b = start+i
        lower,upper = h*i/bins,h*(i+1)/bins
        expected -= 2*real[0][b]*integrate_bin(1,lower,upper,h)
        expected += (real[b][b]+imag[b-1][b-1])*integrate_bin(1,lower,upper,h,2)/2
        for a,(m,d) in enumerate(detectors,1):
            expected += 2*real[a][b]*reflected(theta,h,m,d,lower,upper)
    assert expected == F(*w["expectation"])

    # Certify Q >= a at every zero.  On multiplicity >= 4, the real detector
    # coordinates vanish and 1/h-4-2 sum Re W_i >= -o(1) on [T,2T].
    # All explicit-formula errors thus contribute o(1) at the chosen multiplier.
    a = F(4074498144,10**15)
    b = F(1000223778830,10**12)
    multiplier = F(505377504,10**9)
    assert multiplier > 0 and b > a
    global_slack = [row[:] for row in real]
    global_slack[0][0] -= a
    positive_definite(global_slack)
    indices = [0] + list(range(start,size))
    for bound, factor in ((1+F(*w["clearance"]), F(*w["lambda"])),(b,multiplier)):
        assert factor > 0
        slack = [[real[i][j] for j in indices] for i in indices]
        slack[0][0] -= bound+factor*(1/h-4)
        for j in range(1,len(indices)):
            slack[0][j] += factor
            slack[j][0] += factor
        positive_definite(slack)
    rate = (b-expected)/(b-a)
    assert rate >= F("0.99738902533331551278")
    print("Raw complement",1-expected)
    print("Certified lower bound",rate)
    with localcontext() as ctx:
        ctx.prec = 38
        print("Percent",Decimal(100*rate.numerator)/Decimal(rate.denominator))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this verifier without Python's -O option so its assertions execute.")
    main()
