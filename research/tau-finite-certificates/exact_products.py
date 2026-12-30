import sys

mask = (1 << 32) - 1
for line in sys.stdin:
    negative, hi, middle, low = map(int, line.split())
    absolute = (hi << 64) + (middle << 32) + low
    tau = -absolute if negative else absolute
    product = tau * (tau - 1)
    assert 0 <= product < (1 << 192)
    print(*(product >> shift & mask for shift in range(160, -1, -32)))
