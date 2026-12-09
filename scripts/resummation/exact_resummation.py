"""Exact anisotropic Ising strip perturbation, using rational arithmetic only.

x = tanh(K_longitudinal)**2; y,z = tanh(K_transverse).
The normalized longitudinal transfer matrix is D V in the Walsh basis,
D[S,S] = x**(|S|/2) in the even sector, and
V = product_edges (I + y_or_z X_boundary(edge)).

All arithmetic is exact over Q(x), with cyclotomic denominators for at most
ten spins. This script verifies low transverse orders, not non-D-finiteness.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return tuple(a) if a else (Q(0),)


def add(a, b):
    c = [Q(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        c[i] += v
    for i, v in enumerate(b):
        c[i] += v
    return trim(c)


def mul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                if w:
                    c[i + j] += v * w
    return trim(c)


def divmod_poly(a, b):
    a = list(a)
    c = [Q(0)] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and a != [0]:
        k = len(a) - len(b)
        v = a[-1] / b[-1]
        c[k] = v
        for j, w in enumerate(b):
            a[k + j] -= v * w
        a = list(trim(a))
    return trim(c), trim(a)


FACTORS = ((Q(1), Q(-1)), (Q(1), Q(1)), (Q(1), Q(1), Q(1)),
           (Q(1), Q(0), Q(1)), (Q(1), Q(1), Q(1), Q(1), Q(1)))


@lru_cache(None)
def denominator(exps):
    out = (Q(1),)
    for f, n in zip(FACTORS, exps):
        for _ in range(n):
            out = mul(out, f)
    return out


class RF:
    __slots__ = ('num', 'den')

    def __init__(self, num=(1,), den=(0, 0, 0)):
        num = trim(tuple(Q(c) for c in num))
        den = list(den) + [0] * (len(FACTORS) - len(den))
        if not any(num):
            self.num, self.den = (Q(0),), (0,) * len(FACTORS)
            return
        for i, f in enumerate(FACTORS):
            while den[i]:
                quot, rem = divmod_poly(num, f)
                if any(rem):
                    break
                num = quot
                den[i] -= 1
        self.num, self.den = num, tuple(den)

    def __bool__(self):
        return any(self.num)

    def __add__(self, other):
        if not isinstance(other, RF):
            other = RF((other,))
        if not self:
            return other
        if not other:
            return self
        exps = tuple(max(a, b) for a, b in zip(self.den, other.den))
        a = mul(self.num, denominator(tuple(e - d for e, d in zip(exps, self.den))))
        b = mul(other.num, denominator(tuple(e - d for e, d in zip(exps, other.den))))
        return RF(add(a, b), exps)

    __radd__ = __add__

    def __neg__(self):
        return RF(tuple(-v for v in self.num), self.den)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, RF):
            other = RF((other,))
        if not self or not other:
            return ZERO
        return RF(mul(self.num, other.num), tuple(a + b for a, b in zip(self.den, other.den)))

    __rmul__ = __mul__

    def shift(self, n):
        return RF((Q(0),) * n + self.num, self.den) if self else ZERO

    def divide_gap(self, k):
        delta = {1: (1, 0, 0, 0, 0), 2: (1, 1, 0, 0, 0),
                 3: (1, 0, 1, 0, 0), 4: (1, 1, 0, 1, 0),
                 5: (1, 0, 0, 0, 1)}[k]
        return RF(self.num, tuple(a + b for a, b in zip(self.den, delta)))

    def evaluate(self, x):
        def ev(p):
            out = Q(0)
            for a in reversed(p):
                out = out * x + a
            return out
        return ev(self.num) / ev(denominator(self.den))

    def as_dict(self):
        return {'numerator_ascending': [str(c) for c in self.num],
                'denominator_factors': {'1-x': self.den[0], '1+x': self.den[1],
                                        '1+x+x^2': self.den[2], '1+x^2': self.den[3],
                                        '1+x+x^2+x^3+x^4': self.den[4]}}


ZERO, ONE = RF((0,)), RF((1,))


def potential_terms(a, b, max_y, max_z):
    edges = []
    for i in range(a):
        for j in range(b):
            u = i * b + j
            if i + 1 < a:
                edges.append((1, 0, (1 << u) ^ (1 << (u + b))))
            if j + 1 < b:
                edges.append((0, 1, (1 << u) ^ (1 << (u + 1))))
    terms = {(0, 0, 0): 1}
    for dy, dz, mask in edges:
        nxt = dict(terms)
        for (p, q, s), count in terms.items():
            if p + dy <= max_y and q + dz <= max_z:
                key = p + dy, q + dz, s ^ mask
                nxt[key] = nxt.get(key, 0) + count
        terms = nxt
    return [(p, q, s, c) for (p, q, s), c in terms.items() if p or q]


def strip_log(a, b, max_y, max_z):
    n = a * b
    assert n <= 10
    states = [s for s in range(1 << n) if s.bit_count() % 2 == 0]
    indices = sorted(((p, q) for p in range(max_y + 1) for q in range(max_z + 1)),
                     key=lambda v: (sum(v), v))
    terms = potential_terms(a, b, max_y, max_z)
    psi = {(0, 0): {0: ONE}}
    eigen = {(0, 0): ONE}
    logs = {(0, 0): ZERO}
    for p, q in indices[1:]:
        v = {}
        for dy, dz, mask, count in terms:
            if dy <= p and dz <= q:
                for state, value in psi[p-dy, q-dz].items():
                    target = state ^ mask
                    v[target] = v.get(target, ZERO) + count * value
        eigen[p, q] = v.get(0, ZERO)
        out = {}
        for state in states[1:]:
            rhs = v.get(state, ZERO).shift(state.bit_count() // 2)
            for (u, w), lam in eigen.items():
                if (u or w) and u <= p and w <= q and (u, w) != (p, q) and lam:
                    rhs = rhs - lam * psi[p-u, q-w].get(state, ZERO)
            if rhs:
                out[state] = rhs.divide_gap(state.bit_count() // 2)
        psi[p, q] = out
        # Formal log via (d log lambda) lambda = d lambda.
        deriv = p if p else q
        val = eigen[p, q]
        for (u, w), logterm in logs.items():
            weight = u if p else w
            if weight and u <= p and w <= q and logterm:
                val = val - Q(weight, deriv) * logterm * eigen[p-u, q-w]
        logs[p, q] = val
        if p % 2 or q % 2:
            assert not eigen[p, q], ('parity', a, b, p, q)
    print('strip_complete', a, b, flush=True)
    return logs


def main():
    # Exercise arithmetic, including nontrivial cancellations.
    assert not (RF((1, -1), (1, 0, 0)) - ONE)
    assert not (RF((1,), (1, 0, 0)) - RF((0, 1), (1, 0, 0)) - ONE)
    assert (RF((1, 2, 3), (2, 1, 0)) * RF((2, -1), (0, 0, 1))).evaluate(Q(1, 3)) == (
        RF((1, 2, 3), (2, 1, 0)).evaluate(Q(1, 3)) * RF((2, -1), (0, 0, 1)).evaluate(Q(1, 3)))
    f21 = strip_log(2, 1, 4, 0)
    f31 = strip_log(3, 1, 4, 0)
    f22 = strip_log(2, 2, 4, 2)
    f32 = strip_log(3, 2, 4, 2)
    results = {
        'R10': f21[2, 0],
        'R20': f31[4, 0] - f21[4, 0],
        'R11': f22[2, 2],
        'R21': f32[4, 2] - f22[4, 2],
    }
    expected = {
        'R10': RF((0, 1), (1, 0, 0)),
        'R20': RF((0, 1, Q(-1, 2), Q(1, 2)), (3, 0, 0)),
        'R11': RF((1, 13, 13, 1), (3, 0, 0)),
        'R21': RF((1, 54, 293, 472, 293, 54, 1), (5, 1, 0)),
    }
    output = {}
    for name, value in results.items():
        output[name] = value.as_dict()
        output[name]['matches_hansel_formula'] = not (value - expected[name])
        print(name, json.dumps(output[name]), flush=True)
        assert not (value - expected[name]), (name, value.as_dict())
    pole_numerator = sum(c * (-1)**i for i, c in enumerate(results['R21'].num))
    assert pole_numerator == 8
    output['R21']['residue_at_minus_one'] = str(pole_numerator / Q(2**5))
    output['scope'] = 'Exact low-transverse-order reproduction; no claim of non-D-finiteness.'
    Path(__file__).with_name('exact_resummation_results.json').write_text(
        json.dumps(output, indent=2), encoding='utf-8')


if __name__ == '__main__':
    main()
