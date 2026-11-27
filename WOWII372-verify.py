"""Build the extremal tree and compute its three invariants from the edges."""

import argparse
from itertools import accumulate
from math import inf


def extremal_tree(path_cover, total_domination):
    if min(path_cover, total_domination) < 2:
        raise ValueError("Both parameters must be at least two")
    gap = min(path_cover - 2, total_domination // 2 - 1)
    path_count = gap + 2
    repetitions, parity = divmod(total_domination - 2 * (path_count - 1), 2)
    sizes = [3 + 4 * repetitions + parity, *([6] * (path_count - 2)), 3]
    starts = [0, *accumulate(sizes)]
    edges = []
    for start, stop in zip(starts, starts[1:]):
        edges.extend((v, v + 1) for v in range(start, stop - 1))
    for index in range(path_count - 1):
        outgoing = 1 if index == 0 else 4  # Zero-based path positions.
        edges.append((starts[index] + outgoing, starts[index + 1] + 1))
    order = starts[-1] + path_cover - path_count
    edges.extend((1, v) for v in range(starts[-1], order))
    return order, edges


def invariants(order, edges):
    if len(edges) != order - 1:
        raise ValueError("Tree must have one fewer edge than vertices")
    neighbors = [[] for _ in range(order)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)

    children = [[] for _ in neighbors]
    traversal = [0]
    seen = {0}
    for vertex in traversal:
        for child in neighbors[vertex]:
            if child not in seen:
                seen.add(child)
                children[vertex].append(child)
                traversal.append(child)
    if len(traversal) != order:
        raise ValueError("The graph is disconnected")

    cover = [None] * order
    domination = [None] * order
    path_edges = [None] * order
    for vertex in reversed(traversal):
        kids = children[vertex]
        # Minimum vertex cover with this vertex excluded or included.
        cover[vertex] = (
            sum(cover[child][1] for child in kids),
            1 + sum(min(cover[child]) for child in kids),
        )

        # Minimum total dominating set for the choices of parent and vertex.
        states = [[inf, inf], [inf, inf]]
        for selected in (0, 1):
            costs = [domination[child][selected] for child in kids]
            cheapest = [min(pair) for pair in costs]
            base = selected + sum(cheapest)
            states[1][selected] = base
            if base < inf:
                # With an unselected parent, at least one child must be selected.
                extra = min((pair[1] - low for pair, low in zip(costs, cheapest)),
                            default=inf)
                states[0][selected] = base + extra
        domination[vertex] = states

        # Maximum edges in a degree-two forest, according to use of the parent edge.
        base = sum(path_edges[child][0] for child in kids)
        gains = sorted((1 + path_edges[child][1] - path_edges[child][0]
                        for child in kids), reverse=True)
        beneficial = [gain for gain in gains[:2] if gain > 0]
        path_edges[vertex] = (base + sum(beneficial), base + sum(beneficial[:1]))

    return order - path_edges[0][0], min(domination[0][0]), min(cover[0])


def check(path_cover, total_domination):
    order, edges = extremal_tree(path_cover, total_domination)
    expected_cover = total_domination + min(path_cover - 2, total_domination // 2 - 1)
    actual = invariants(order, edges)
    expected = (path_cover, total_domination, expected_cover)
    if actual != expected:
        raise AssertionError(f"Expected {expected}, computed {actual}")
    return order, actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, default=60, help="largest parameter in the check grid")
    parser.add_argument("--pair", type=int, nargs=2, metavar=("PATH_COVER", "TOTAL_DOMINATION"))
    args = parser.parse_args()
    if args.pair:
        order, values = check(*args.pair)
        print(f"{order} vertices, (path cover, total domination, vertex cover) = {values}")
        return
    if args.grid < 2:
        parser.error("The grid limit must be at least two")
    for path_cover in range(2, args.grid + 1):
        for total_domination in range(2, args.grid + 1):
            check(path_cover, total_domination)
    print(f"Verified {(args.grid - 1) ** 2:,} parameter pairs through {args.grid}.")


if __name__ == "__main__":
    main()
