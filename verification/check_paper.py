"""Exact example checks for Eqs. (10), (15), (20), and the step-template lift.

Run with Python 3.10 or newer. General theorems and representative full-space
certificates have separate proofs in the manuscript and supplements.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


def normalized(weights):
    return tuple(F(w, sum(weights)) for w in weights)


def convolution(left, right):
    values = [F(0)] * (len(left) + len(right) - 1)
    for i, p in enumerate(left):
        for j, q in enumerate(right):
            values[i + j] += p * q
    return values


def sum_law(laws):
    law = [F(1)]
    for item in laws:
        law = convolution(law, item)
    return law


def mean_conditional_variance(law, r):
    mass = defaultdict(F)
    first = defaultdict(F)
    second = defaultdict(F)
    for s, p in enumerate(law):
        k, j = divmod(s, r)
        mass[j] += p
        first[j] += k * p
        second[j] += k * k * p
    return sum(second[j] - first[j] ** 2 / q for j, q in mass.items() if q)


def check_variance_formulas():
    cases = 0
    for r in (2, 3, 5, 7):
        endpoint = normalized([1] + [0] * (r - 1) + [1])
        increasing = normalized(range(1, r + 2))
        uneven = normalized([3] + [value % 3 for value in range(1, r)] + [1])
        for ordinary in ([endpoint, endpoint], [increasing, uneven],
                         [uneven, endpoint, increasing]):
            n = len(ordinary) + 1
            residues = [F(0)] * r
            for s, p in enumerate(sum_law(ordinary)):
                residues[s % r] += p
            norm_squared = sum(p * p for p in residues)
            cdf_loss = F(0)
            for law in ordinary:
                cdf = F(0)
                for p in law[:-1]:
                    cdf += p
                    cdf_loss += (cdf - F(1, 2)) ** 2 / r
            for bias in (F(0), F(1, 3), F(1, 2), F(1)):
                free = [(1 - bias) / r] + [F(1, r)] * (r - 1) + [bias / r]
                output = sum_law([*ordinary, free])
                loss = F(n, 4) - mean_conditional_variance(output, r)
                lower = (F(r - 1, 4 * r) + cdf_loss + (1 - norm_squared) / (4 * r)
                         + norm_squared * (bias - F(1, 2)) ** 2 / r)
                assert loss >= lower
                if all(law == endpoint for law in ordinary):
                    assert loss == lower
                cases += 1

            symmetric = [tuple((p + q) / 2 for p, q in zip(law, reversed(law)))
                         for law in ordinary]
            amount = sum(F(x * (r - x), r * r) * p
                         for law in symmetric for x, p in enumerate(law))
            deficit = cross = residue_mean = F(0)
            for s, p in enumerate(sum_law(symmetric)):
                k, j = divmod(s, r)
                dimension = len(symmetric) - int(j != 0)
                centered = k - F(dimension, 2)
                sawtooth = F(j, r) - F(1, 2) if j else F(0)
                deficit += p * (F(dimension, 4) - centered ** 2)
                cross += p * centered * sawtooth
                residue_mean += p * F(j * (r - j), r * r)
            assert deficit >= 0 and amount - residue_mean == deficit - 2 * cross
    return cases


def check_single_replacements():
    cases = 0
    for r in range(2, 34):
        for inward in range(1, r):
            shift_squares = F(0)
            for residue in range(r):
                total = residue + inward
                shift = (total // r - F(1, 2) + F(residue == 0, 2)
                         - F(total % r == 0, 2))
                shift_squares += shift * shift / r
            assert 2 * (shift_squares - F(1, 4)) == -F(1, r)
            cases += 1
    return cases


def template_site(position, span, step, width, short):
    representative = 2 * width + 5
    for boundary in range(4):
        layer, offset = divmod(position - boundary * span, step)
        if -width <= layer <= width:
            return ("adjusted", bool(short or offset), boundary * representative + layer)
    return ("bulk", position // span)


def adjustable_multiplicities(span, step, width, short):
    counts = Counter()
    for position in range(3 * span + 1 - short):
        site = template_site(position, span, step, width, short)
        if site[0] == "adjusted":
            counts[site] += 1
    return counts


def check_step_lifting():
    choices = ((0, 0), (0, 1), (1, -1), (1, 0))
    paths = [(k1 + k2, z1 + z2) for (k1, z1), (k2, z2) in product(choices, repeat=2)]
    checks = 0
    for width, step in product((4, 6, 10), (1, 2, 3, 5, 11)):
        base = 2 * width + 5
        for span in {base * step, base * step + 1, (base + 3) * step - 1,
                     (base + 11) * step + 2}:
            for short in (False, True):
                expected = Counter()
                for offset in range(step):
                    expected.update(adjustable_multiplicities(base, 1, width, short or offset > 0))
                assert expected == adjustable_multiplicities(span, step, width, short)
                for x in range(span + 1 - short):
                    left, left_offset = divmod(x, step)
                    right, right_offset = divmod(x - span, step)
                    if left <= width + 2:
                        row, short_row = left, short or left_offset > 0
                    elif right >= -width - 2:
                        row, short_row = base + right, short or right_offset > 0
                    else:
                        row, short_row = None, short
                    for k, z in paths:
                        actual = template_site(k * span + z * step + x, span, step, width, short)
                        reference = (("bulk", k) if row is None else
                                     template_site(k * base + z + row, base, 1, width, short_row))
                        assert actual == reference
                        checks += 1
    return checks


if __name__ == "__main__":
    print(f"Uniform-residue variance examples: {check_variance_formulas()}")
    print(f"One-user score identities: {check_single_replacements()}")
    print(f"Boundary-path comparisons: {check_step_lifting()}")
