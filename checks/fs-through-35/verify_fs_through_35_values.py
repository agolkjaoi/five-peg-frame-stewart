"""Check the arithmetic matching the proved lower bounds to FS constructions.

This does not prove the Hanoi lower bounds. Those are proved in the report
using the separately certified four-peg cap-three lemma.
"""
import json

limit = 36
counts = {3: [(1 << n) - 1 for n in range(limit + 1)]}
for pegs in (4, 5):
    row = [0] * (limit + 1)
    for n in range(1, limit + 1):
        row[n] = min(2 * row[k] + counts[pegs - 1][n - k] for k in range(n))
    counts[pegs] = row

rows = []
for n in range(1, limit + 1):
    gamma_lower = max(n, 2 * n - 10, 4 * n - 50)
    tower_lower = max(2 * n - 1, 4 * gamma_lower - 9)
    upper = counts[5][n]
    if n <= 35:
        assert tower_lower == upper, (n, tower_lower, upper)
    rows.append(dict(disks=n, essential_lower=gamma_lower,
                     transfer_lower=tower_lower, frame_stewart_upper=upper))
print(json.dumps(rows, indent=2))
