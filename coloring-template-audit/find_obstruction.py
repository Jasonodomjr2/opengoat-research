"""Find a Grötzsch homomorphism and print its 11 images in original vertex order.

Usage: python3 find_obstruction.py VERTEX_COUNT COMPACT_MASK
A missing map leaves the input's three-colorability open.
"""
import sys
from itertools import combinations


def find_image(n, mask):
    if n < 0 or mask < 0 or mask.bit_length() > n * (n - 1) // 2:
        raise ValueError("Expected a nonnegative vertex count and a bounded adjacency mask")
    adjacency = [set() for _ in range(n)]
    for u, v in combinations(range(n), 2):
        if (mask >> (v * (v - 1) // 2 + u)) & 1:
            adjacency[u].add(v)
            adjacency[v].add(u)

    pattern = [set() for _ in range(11)]
    for i in range(5):
        for u, v in [(i, (i+1) % 5), (i, 5+(i+1) % 5), (i, 5+(i-1) % 5), (5+i, 10)]:
            pattern[u].add(v)
            pattern[v].add(u)
    image = {}

    def extend():
        if len(image) == 11:
            return [image[u] for u in range(11)]
        u = max((v for v in range(11) if v not in image),
                key=lambda v: (sum(w in image for w in pattern[v]), len(pattern[v])))
        required = [image[v] for v in pattern[u] if v in image]
        choices = range(n) if not required else set.intersection(*(adjacency[v] for v in required))
        for target in choices:
            image[u] = target
            result = extend()
            if result is not None:
                return result
            del image[u]
        return None

    return extend()


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    result = find_image(int(sys.argv[1]), int(sys.argv[2], 0))
    print("No obstruction map found" if result is None else " ".join(map(str, result)))
