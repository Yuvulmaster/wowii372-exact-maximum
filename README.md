# Maximum vertex cover size for prescribed domination and path cover numbers

For a finite simple tree $T$, let $\tau(T)$ be its vertex cover number, $\gamma_t(T)$ its total domination number, and $p(T)$ its minimum number of vertex-disjoint paths covering all vertices. A single vertex counts as a path. For every pair of integers $p\ge2$ and $g\ge2$,

$$
\max_{T:\,p(T)=p,\ \gamma_t(T)=g}\tau(T)
=g+\min\left\{p-2,\left\lfloor\frac g2\right\rfloor-1\right\}.
$$

Written on the Wall II Conjecture 372 bounds $\tau$ by $\gamma_t(p-1)$. Prior Lean proofs establish the conjecture, and Hurst's additive bound $\tau\le\gamma_t+p-2$ comes with examples attaining equality for every $p\ge2$. The construction below attains the exact maximum with **both** parameters prescribed. [Left to Solve statement](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture372.conjecture372) · [Hurst's additive bound](https://github.com/josh-hurst/wowii372-additive-lean/blob/d2d3c279d09e2e829dca56b8350856ea25a9f254/README.md) · [Prior Lean proof and three-halves bound](https://github.com/8xp4jtb47i5h/wowii372-lean/blob/46be78f7ae571240a2cb9ae7f0408c0f8642f8c5/README.md)

## Upper bounds

Let $D$ be a minimum total dominating set, with $s=|D|$, and let $n=|V(T)|$. Every vertex has a neighbour in $D$. Each vertex outside $D$ accounts for at least one edge into $D$, and the edges within $D$ number at least $\lceil s/2\rceil$, since they meet every vertex of $D$. Of the $n-1$ tree edges, at most $\lfloor s/2\rfloor-1$ therefore have both endpoints outside $D$. Add one endpoint of each such edge to $D$ to get a vertex cover. This gives $\tau(T)\le s+\lfloor s/2\rfloor-1$.

For the path-cover bound, partition the vertices into $p=p(T)$ paths. There are $p-1$ edges outside the paths, since the paths use $n-p$ of the tree's $n-1$ edges. Count incidences from vertices of $D$ to their neighbours. Each vertex of $D$ contributes at most two incidences within the paths, and the edges outside the paths contribute at most two apiece. Total domination gives $n\le 2s+2(p-1)$. A tree is bipartite, so its smaller colour class gives a vertex cover of size at most $\lfloor n/2\rfloor$. This proves $\tau(T)\le s+p-2$ whenever the incidence bound is strict.

Suppose $n=2s+2(p-1)$. Every vertex has exactly one neighbour in $D$. Every vertex of $D$ has two neighbours within its path, and both ends of every edge between paths belong to $D$. Contract the paths to obtain a tree on $p\ge2$ vertices, and choose a path $P$ corresponding to a leaf. Let $u$ be the endpoint in $P$ of its sole edge to another path. Then $u\in D$, and $u$ is the only vertex of $P$ without a neighbour in $D\cap P$. Because each vertex of $D\cap P$ contributes two incidences within $P$, $|P|=2|D\cap P|+1$ is odd.

Number the positions in $P$ from one. If $u$ were at an odd position, the even-position vertices in $D$ would pair off all odd positions except $u$ by covering two consecutive odd positions each. The number of odd positions before $u$ would then be even, so $u$ would be at a position congruent to $1\pmod4$. Every even position has exactly one of its two odd neighbours in $D$, and the first vertex is outside $D$ because it has only one path-neighbour. Thus the odd positions in $D$ are precisely those congruent to $3\pmod4$, contradicting $u\in D$. Hence $u$ is even. The even positions in $P$ cover its edges and its sole edge to the rest of the tree. The remaining $n-|P|$ vertices are odd in number, so their induced forest has a vertex cover of size at most $(n-|P|-1)/2$. Together these covers use at most $n/2-1=s+p-2$ vertices.

Since $s\ge2$, the additive bound implies $\tau(T)\le s+p-2\le s(p-1)$, the inequality in Conjecture 372.

## Construction for every pair

For the prescribed $p,g$, set $d=\min\{p-2,\lfloor g/2\rfloor-1\}$, $r=d+2$, and write $g-2(r-1)=2q+\epsilon$ with $\epsilon\in\{0,1\}$. Take a chain of $r$ disjoint paths. The first has $3+4q+\epsilon$ vertices, the last has three, and every intermediate path has six. Number vertices from one on each path. Join position 2 of the first path to position 2 of the next. From each intermediate path, join position 5 to position 2 of the next. Add $p-r$ new leaves at position 2 of the first path.

- **Path cover.** Deleting the joining and extra leaf edges leaves $p$ paths. In any path cover, each first or intermediate path's exit vertex can use at most two of its incident edges. The first exit has degree $3+(p-r)$ and each of the $r-2$ intermediate exits has degree three. No edge joins two exit vertices, so their incident edges count at least $(p-r)+1+(r-2)=p-1$ distinct deletions. Deleting $p-1$ edges of a tree leaves $p$ components, so the minimum path cover has exactly $p$ paths.
- **Vertex cover.** The even positions on the original $r$ paths cover every edge, including the joining and new leaf edges. Pairing positions $(1,2),(3,4),\ldots$ along each path gives an equally large matching, so the cover is minimum. Its size is $3r-4+2q+\epsilon=g+d$.
- **Total domination.** Select positions 2 and 5 in each intermediate path and position 2 in the last path. In the first path when $\epsilon=0$, select position 2 and positions $4j+1,4j+2$ for $1\le j\le q$. When $\epsilon=1$, select positions $4j+2,4j+3$ for $0\le j\le q$. Their path-neighbours cover the first path except possibly position 2. The joining edges cover that position and the selected positions of the other paths. The new leaves are adjacent to the selected position 2 of the first path. The set has size $g$ and totally dominates the tree. If the tree had total domination number $s<g$, the two upper bounds would give $\tau(T)\le s+\min\{p-2,\lfloor s/2\rfloor-1\}<g+d$, contrary to the computed cover number.

For example, $(p,g)=(5,6)$ gives a 19-vertex tree with $\tau=8$. The [companion Python program](WOWII372-verify.py) computes the three invariants independently from the edges of each tree.

## Verification and provenance

OpenAI Codex developed the two-parameter construction and wrote the proof, Lean formalization, and Python verifier at the repository maintainer's request. The Lean proof reuses Josh Hurst's checked additive bound and adapts the earlier Lean proof of the three-halves bound credited above. Independent human mathematical review has yet to be reported.

## Verification

Run these commands from the repository root with the pinned Lean toolchain:

```sh
lake exe cache get Solution.lean Challenge.lean
lake build +Solution +Challenge
```

[Solution.lean](Solution.lean) proves `WOWII372Exact.exactMaximum`. The reported axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. [Challenge.lean](Challenge.lean) states the theorem and supplies the intentional proof hole for Comparator.

Run `python3 WOWII372-verify.py` to compute all three invariants for small constructions using dynamic programming. The verifier was run for all 3,481 pairs with both parameters from 2 through 60.
