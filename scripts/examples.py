#!/usr/bin/env python3
"""Independent small example. Use the dense Fourier formula, with integer arithmetic."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

N = 72
ONE = (1, 0)
ZERO = (0, 0)
ROOTS = {2: (ONE, (-1, 0)), 3: (ONE, (0, 1), (-1, -1))}


def times(x, y):
    a, b = x
    c, d = y
    return a*c - b*d, a*d + b*c - b*d


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def cycles(classes):
    perm = {}
    for indices in classes:
        for x, y in zip(indices, indices[1:]+indices[:1]):
            perm[x] = y
    assert sorted(perm) == sorted(perm.values()) == list(range(N))
    return perm


def dense_circuit(radix, size, shift):
    """Return the two transforms, a phase layer and unnormalized outputs."""
    gates = []

    def gate(u, v, a, b):
        gates.append((u, v, a, b))
        return size + len(gates)-1

    def character(u, v):
        power = bin(u & v).count("1") if radix == 2 else u*v
        return ROOTS[radix][power % radix]

    def fourier(inputs, f):
        acc = gate(inputs[0], inputs[1], ONE, character(f, 1))
        for j in range(2, size):
            acc = gate(acc, inputs[j], ONE, character(f, j))
        return acc

    first = [fourier(range(size), f) for f in range(size)]
    second = [gate(i, i, character(f, shift), ZERO) for f, i in enumerate(first)]
    last = [fourier(second, f if radix == 2 else -f) for f in range(size)]
    for i in last:
        gate(i, i, ONE, ZERO)
    return gates


def simulate(x, p, size):
    """Simulate active sends only. A return to the origin is unnecessary."""
    plans = [dense_circuit(p, size, d) for d in range(size)]
    wires = [[g[:2] for g in plan] for plan in plans]
    assert all(w == wires[0] for w in wires)
    cells = size + len(wires[0])
    old = 2*cells
    assert old <= N <= 2*old
    coord = p-1
    group = [[2*a+b for a in range(g, cells, size) for b in range(2)]
             for g in range(size)]
    owners = [[v] + ([old+v] if old+v < N else []) for v in range(old)]
    extra = [[v] for v in range(old, N)]
    bus = cycles(group + extra)
    flip = cycles([[2*i, 2*i+1] for i in range(cells)] + extra)
    relay = []
    for b in range(2):
        fan = [[2*i] for i in range(cells)]
        for i, uv in enumerate([(j, j) for j in range(size)]+wires[0]):
            fan[uv[b]].append(2*i+1)
        relay.append(cycles(fan+extra))
    pad = cycles(owners)
    loads = Counter()

    def send(perm, v, value):
        w = perm[v]
        assert v != w
        loads[min(v, w), max(v, w)] += coord
        if coord == 1:
            assert value[1] == 0
        return w, value

    def broadcast(perm, v, value):
        at = {v: value}
        while perm[v] not in at:
            v, value = send(perm, v, at[v])
            at[v] = value
        return at

    result = {}
    width = len(group[0])
    for src_pos, dst_pos in product(range(2), repeat=2):
        pick = lambda v, i: owners[v][i % len(owners[v])]
        for d, i, j in product(range(size), range(width), range(width)):
            upstream, dest = [], []
            for g in range(size):
                h = g ^ d if p == 2 else (g+d) % size
                u = pick(group[g][i], src_pos)
                v = pick(group[h][j], dst_pos)
                value = broadcast(pad, u, (x[u, v], 0))[group[g][i]]
                upstream.append(broadcast(bus, group[g][i], value)[2*g])
                dest.append((u, v, h))

            registers = {}
            for a in range(cells):
                if a < size:
                    value = upstream[a]
                else:
                    l, r, b, c = plans[d][a-size]
                    z = 2*a+1
                    left = send(flip, z, registers[l, 0][z])[1]
                    right = send(flip, z, registers[r, 1][z])[1]
                    value = plus(times(b, left), times(c, right))
                for side in range(2):
                    registers[a, side] = broadcast(relay[side], 2*a, value)
            for u, v, h in dest:
                idx = 2*(cells-size+h)
                value = broadcast(bus, idx, registers[cells-size+h, 0][idx])[group[h][j]]
                out = broadcast(pad, group[h][j], value)[v]
                assert out == (size*x[u, v], 0)
                result[u, v] = out[0]
    assert result.keys() == x.keys()
    return result, loads, [bus, flip, *relay, pad]

def check():
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are active.")
    rng = Random(20261218)
    x = {(i, j): rng.randrange(-10**8, 10**8) for i, j in product(range(N), repeat=2)}
    four, a, p = simulate(x, 2, 4)
    three, b, q = simulate(x, 3, 3)
    loads = a+b
    assert all(four[k]-three[k] == value for k, value in x.items())
    adjacency = defaultdict(set)
    for perm in p+q:
        for v, w in perm.items():
            if v != w:
                adjacency[v].add(w)
                adjacency[w].add(v)
    assert all(v in adjacency[u] for u, v in loads)
    degree = max(map(len, adjacency.values()))
    assert degree <= 20 and max(loads.values()) <= 1600*N*9
    print(f"All {N*N} ordered pairs recovered over the integers by 4x minus 3x.")
    print(f"Maximum degree {degree}. Maximum active shared load {max(loads.values())}.")
    ports = defaultdict(set)

    def edge(v, w):
        assert v[2] != w[2]
        ports[v].add(w)
        ports[w].add(v)

    for c, perm in enumerate(p+q):
        for v, w in perm.items():
            edge((v, c, 0), (v, c, 1))
            edge((v, c, 1), (v, (c+1) % 10, 0))
            edge((v, c, 0), (w, (c+1) % 10, 1))
    assert len(ports) == 20*N and all(len(ns) == 3 for ns in ports.values())
    print(f"Checked the cubic bipartite topology on {len(ports)} vertices.")


if __name__ == "__main__":
    check()
