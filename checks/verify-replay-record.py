"""Check the legal witnesses in docs/en/seven-proof-review.md.
The uniform upper bound follows from the repeated edge in each triple.
This file checks constructions, without searching for optimal replays.
"""

def trace(start, moves):
    board = dict(start)
    word = []
    for disk, dst in moves:
        src = board[disk]
        assert src != dst
        assert all(pos not in (src, dst) for d, pos in board.items() if d < disk)
        word.append(tuple(sorted((src, dst))))
        board[disk] = dst
    return word


def check(g):
    # z = 0, x_i = 2i-1, y_i = 2i, other private peg = 2g+1.
    up = range(1, g+1)
    down = range(g, 0, -1)
    small = {2*i-1: 0 for i in up}
    shared = {2*i: 2*i for i in up}
    start = small | shared
    body = [(2*i-1, 2*i-1) for i in up]
    for i in down:
        body.extend([(2*i, 0), (2*i-1, 2*i), (2*i-1, 0)])
    other = [(2*i, 2*g+1) for i in down]
    full = trace(start, body)
    opposite = trace(start, other)
    assert all(0 not in e for e in opposite)
    assert all(2*g+1 not in e for e in full)
    assert {d for d, _ in body} == set(start)
    assert {d for d, _ in other} == set(shared)
    first_private = max(next(j for j, (d, _) in enumerate(body) if d == i) for i in small)
    first_finish = min(max(j for j, (d, _) in enumerate(body) if d == i) for i in start)
    assert (first_private, first_finish) == (g-1, g)
    proj = trace(small, [(d, x) for d, x in body if d in small])
    assert proj == [e for e, (d, _) in zip(full, body) if d in small]
    for j in range(g, 4*g, 3):
        assert full[j] == full[j+2]
    # B_i < A_i < C_i, increasing inside each class.
    replay_start = {i: 2*i for i in up} | {g+i: 0 for i in up} | {2*g+i: 2*i for i in up}
    replay = [(g+i, 2*i-1) for i in up]
    for i in down:
        replay.extend([(i, 2*i-1), (2*g+i, 0)])
    assert trace(replay_start, replay) == proj
    assert len(set(d for d, _ in replay)) == len(replay) == 3*g


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for size in range(1, 65):
        check(size)
    print("Both arms, projection and replay verified for 1 through 64 shared disks.")
