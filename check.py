"""Checks for the reversing elevator.  Python 3.8 or newer, nothing else needed.

python check.py          all checks
python check.py 14 5     print a best schedule for 14 floors and 5 places
"""
import sys


def need(condition, where=""):
    """Stop with an error if a check fails.  (Python can switch off `assert`, but not this.)"""
    if not condition:
        raise SystemExit("CHECK FAILED %s" % (where,))


def formula(n, c):
    if n < 2:
        return 0
    q = (n - 2) // (2 * c)
    r = n // 2 - q * c
    return 2 * (q + 1) * (n - 1 - q * c) + (0 if q == 0 else (q - 1) * c + min(c, 2 * r))


def schedule(n, c):
    """List of rides (from, to, people), floors 1..n.  Each ride picks up its people on the way."""
    rides, p, h = [], 0, n // 2
    up = lambda lo, hi: list(range(lo, hi + 1))
    down = lambda lo, hi: [n + 1 - i for i in range(lo, hi + 1)]
    while h - p > c:
        r = h - p - c
        if 2 * r < c:
            rides += [(p + 1, n - p - c, up(p + 1, p + c - r) + up(p + c + 1, p + c + r)),
                      (n - p - c, p + c - r + 1, down(p + c + 1, p + c + r)),
                      (p + c - r + 1, n - p, up(p + c - r + 1, p + c)),
                      (n - p, p + 1, down(p + 1, p + c))]
            return rides
        rides += [(p + 1, n - p, up(p + 1, p + c)), (n - p, p + 1, down(p + 1, p + c)),
                  (p + 1, p + c + 1, [])]
        p += c
    if h > p:
        rides += [(p + 1, n - p, up(p + 1, h)), (n - p, p + 1, down(p + 1, h))]
    return rides


def simulate(n, c, rides):
    """Follow the rides floor by floor with the rules of the problem.  Returns the distance."""
    waiting, inside, floor, dist = set(range(1, n + 1)), set(), 1, 0
    if n % 2:
        waiting.discard((n + 1) // 2)
    for start, end, people in rides:
        need(start == floor, "a ride starts on the wrong floor")
        step = 1 if end >= start else -1
        while True:
            inside -= {i for i in inside if n + 1 - i == floor}
            if floor in people and floor in waiting:
                waiting.remove(floor)
                inside.add(floor)
                need(len(inside) <= c, "the elevator is too full")
            if floor == end:
                break
            floor += step
            dist += 1
    need(not waiting and not inside, "somebody is not at home")
    return dist


def search(n, c):
    """Smallest distance, by trying everything (breadth-first).

    People leave as soon as they reach their floor.  Leaving later never helps, because leaving
    only frees a place."""
    people = [i for i in range(1, n + 1) if 2 * i != n + 1]
    goal = frozenset(people)
    level, seen, dist = {(1, frozenset(), frozenset())}, set(), 0
    while True:
        todo, following = list(level), set()
        while todo:
            state = todo.pop()
            if state in seen:
                continue
            seen.add(state)
            floor, inside, home = state
            if home == goal:
                return dist
            other = n + 1 - floor
            if other in inside:                       # leaving at once never hurts
                todo.append((floor, inside - {other}, home | {other}))
                continue
            if floor in goal and floor not in inside and floor not in home and len(inside) < c:
                todo.append((floor, inside | {floor}, home))
            for g in (floor - 1, floor + 1):
                if 1 <= g <= n:
                    following.add((g, inside, home))
        level, dist = following, dist + 1


OEIS = {1: [0, 2, 4, 9, 13, 20, 26, 35, 43, 54, 64, 77, 89, 104, 118, 135, 151, 170,
            188, 209, 229, 252, 274, 299, 323, 350, 376, 405, 433, 464, 494, 527, 559, 594, 628, 665,
            701, 740, 778, 819, 859, 902, 944, 989, 1033, 1080, 1126, 1175, 1223, 1274, 1324, 1377, 1429],
        2: [0, 2, 4, 6, 8, 14, 18, 22, 26, 34, 40, 46, 52, 62, 70, 78, 86],
        3: [0, 2, 4, 6, 8, 10, 12, 18, 22, 27, 31, 35, 39, 47, 53, 60],
        4: [0, 2, 4, 6, 8, 10, 12, 14, 16, 22, 26, 32, 36, 40, 44]}


def main():
    if len(sys.argv) == 3:
        n, c = map(int, sys.argv[1:])
        for a, b, people in schedule(n, c):
            print("floor %d to %d, picking up on the way: %s" % (a, b, sorted(people) or "nobody"))
        print("distance", simulate(n, c, schedule(n, c)), "formula", formula(n, c))
        return
    for c, values in OEIS.items():
        need([formula(n, c) for n in range(1, len(values) + 1)] == values,
             "OEIS values for %d places" % c)
    print("the formula gives all values printed in OEIS A162761 to A162764")
    for n in range(2, 121):
        for c in range(1, 63):
            need(simulate(n, c, schedule(n, c)) == formula(n, c), ("schedule", n, c))
    print("the schedules follow the rules and reach the formula, 2 to 120 floors, 1 to 62 places")
    for n in range(2, 11):
        for c in range(1, 6):
            need(search(n, c) == formula(n, c), ("search", n, c))
    print("trying everything gives the same number, 2 to 10 floors, 1 to 5 places")
    for c in range(1, 40):
        for n in range(2 * c + 2, 200):
            same = formula(n, c) == 2 * n - 2 + c + formula(n - 2 * c, c)
            need(same or c > 2 * (n // 2 - c), ("recursion", n, c))
            if c <= 4 and n > 2 * c + 3:
                need(same, ("conjecture", n, c))
            if c >= 5 and n == 2 * c + 4:
                need(not same, ("recursion", n, c))
    print("the recursion holds and fails where PROOF.md says")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
