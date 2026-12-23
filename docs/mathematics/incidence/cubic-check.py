"""Independent integer orbit enumeration and exact ranks by minors."""
from itertools import combinations, permutations


def orbit(x, y):
    return sorted(set(permutations((x, y, -x-y))))


def row(point):
    x, y, z = point
    return (1, (x-y)*(y-z)*(z-x), x*y*z)


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def rank(rows):
    for k in range(len(rows[0]), 0, -1):
        for cols in combinations(range(len(rows[0])), k):
            for sub in combinations(rows, k):
                if det([[r[j] for j in cols] for r in sub]):
                    return k
    return 0


if __name__ == "__main__":
    doubles = orbit(1, 1) + orbit(2, 2)
    good, control = orbit(1, 2), orbit(0, 1)
    for points, expected in [(doubles, (6, 1, 2)), (good, (6, 2, 2)),
                             (control, (6, 1, 2)), (good+control, (12, 2, 3))]:
        rows = list(map(row, points))
        actual = len(set(points)), rank([r[1:] for r in rows]), rank(rows)
        print(actual, sorted(set(rows)))
        if actual != expected:
            raise AssertionError((actual, expected))
