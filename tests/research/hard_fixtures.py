"""Repeated synthetic patterns for exercising custody. Never use as a benchmark."""
import json


def fixtures():
    result = []
    for split, repetitions in (("dev", 1), ("held", 3)):
        for verdict in ("valid", "invalid", "incomplete", "conditional"):
            for hard in (False, True):
                for _ in range(repetitions):
                    n = len(result) + 1
                    key = f"{n:012x}"
                    true = verdict in ("valid", "incomplete")
                    steps = [[["H1"], "x-y >= 0"],
                             [["1", "H2"], "(x-y)*(x+y) >= 0"],
                             [["2"], "x*x >= y*y"]]
                    if hard:
                        steps += [[["3"], "2*x*x >= 2*y*y"],
                                  [["4"], "y*y <= x*x"],
                                  [["5"], "3*x*x >= 3*y*y"]]
                    goals = ["x*x >= y*y"]
                    if verdict == "incomplete":
                        goals.append("x-y+1 >= 1")
                    result.append(dict(id=key, family="mock-"+key, split=split,
                                       domain=[[-2, -1, 0, 1, 2]]*2,
                                       given=["x >= y", "x+y >= 0" if true else "x == x"],
                                       goals=goals, steps=steps,
                                       guards=["x+y >= 0" if verdict == "conditional" else "x == y",
                                               "x < 0", f"y == {n+10}"]))
    return result


if __name__ == "__main__":
    print(json.dumps(fixtures()))
