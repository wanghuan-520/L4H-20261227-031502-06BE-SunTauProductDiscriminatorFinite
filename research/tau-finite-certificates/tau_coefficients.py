import sys


def power_of_sparse_series(terms, exponent, length):
    coefficients = [1] + [0] * (length - 1)
    for _ in range(exponent):
        updated = coefficients.copy()
        for shift, multiplier in terms:
            for i in range(shift, length):
                updated[i] += multiplier * coefficients[i - shift]
        coefficients = updated
    return coefficients


def tau_from_jacobi(length):
    terms = []
    index = 1
    while (shift := index * (index + 1) // 2) < length:
        terms.append((shift, (-1)**index * (2 * index + 1)))
        index += 1
    return power_of_sparse_series(terms, 8, length)


def tau_from_euler(length):
    terms = []
    index = 1
    while (low := index * (3 * index - 1) // 2) < length:
        terms.append((low, (-1)**index))
        high = index * (3 * index + 1) // 2
        if high < length:
            terms.append((high, (-1)**index))
        index += 1
    return power_of_sparse_series(terms, 24, length)


length = int(sys.argv[1])
assert length >= 5
tau = tau_from_jacobi(length)
assert tau == tau_from_euler(length)
assert tau[:5] == [1, -24, 252, -1472, 4830]
mask = (1 << 32) - 1
for value in tau:
    magnitude = abs(value)
    assert magnitude.bit_length() <= 96
    print(int(value < 0), magnitude >> 64, (magnitude >> 32) & mask, magnitude & mask)
print(f"Euler and Jacobi coefficient methods agree at all {length} indices", file=sys.stderr)
