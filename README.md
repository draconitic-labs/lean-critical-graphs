# Critical graphs with few edge deletions

Fix an integer $r\ge 3$. For **every exact order** $n\ge \max(2r,\lceil r^2/2\rceil)$ there is an $(r+1)$-critical simple graph on $n$ vertices that simultaneously minimizes the number of edge deletions needed for each target $q\ge2$. The minimum is

$$
\binom r2 - e(T_{q-1}(r)),
$$

where $T_k(r)$ is the balanced complete $k$-partite graph on $r$ vertices. The graph is fixed before $q$ is chosen. The deleted edges may depend on $q$.

For two colors the second term is zero. This gives the eventual constant in [Erdős problem 744](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0744/) and rules out a lower bound tending to infinity. The starting order matters. The four-chromatic problem has minimum two on four vertices and three at every order from six onwards.

| Chromatic number | Starting order proved here | To 2 colors | To 3 colors | To 4 colors |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 6 | 3 | 1 | 0 |
| 5 | 8 | 6 | 2 | 1 |
| 6 | 13 | 10 | 4 | 2 |
| 7 | 18 | 15 | 6 | 3 |

## Lean statements

[Critical/Base.lean](Critical/Base.lean) defines criticality using **every proper subgraph**, including edge deletions. A deletion set is a finite set of existing unordered edges. The feasible counts range over actual graphs on `Fin n` and their actual deletion sets. The extended natural minimum is infinite for an empty family.

- [`simultaneous`](Critical/Main.lean) proves the formula, attainment and common choice of graph. [`equality`](Critical/Lower.lean) describes the graph on the unused color pairs at equality.
- [`minimum`, `value_eq` and `erdos744_eventual`](Critical/Main.lean) specialize to the bipartite case. The last uses the actual chromatic number $k=r+1$.
- [`no_growing_bound` and `erdos744`](Critical/Main.lean) directly refute the proposed divergence, even if the bound is only required eventually for graphs of order strictly greater than the argument of the bound.
- [`first_minimum` and `four`](Critical/Small.lean) handle the complete graph at the first possible order, including $K_4$.

All declarations are in the `Bipartization` namespace. [Proof.md](Proof.md) gives the argument and the sources for each part.

## Verify

Use [Lean 4.36.0](lean-toolchain) and the [locked dependencies](lake-manifest.json), including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Critical
```

[Audit.lean](Audit.lean) lists the declarations for axiom checks. The small graphs and coloring tables are included in [Seeds.lean](Critical/Seeds.lean). Their verification uses the Lean kernel, including the finite decisions. No external solver or numerical search is needed to replay them.

## Sources

The original result is due to Vojtěch Rödl and Zsolt Tuza, [On color critical graphs](https://www.sciencedirect.com/science/article/pii/0095895685900668), *Journal of Combinatorial Theory, Series B* 38 (1985), 204–213. See also [Erdős (1981), PDF page 15](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=15), and the [later account by Kostochka and Reiniger](https://kostochk.web.illinois.edu/docs/2016/ejc15-r.pdf).

There are prior Lean formalizations. [plby's proof](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos744.lean) obtains the eventual bipartite value from $n\ge\max(2r,r(r-1)-1)$. [Another formalization](https://github.com/TheJustinSunPrize/awards/pull/825) addresses divergence using unbounded orders. This development uses a degree-sum argument to reduce the sufficient order, constructs common extremizers for the different targets and records the equality condition. No optimality of the starting order is assumed.

[Apache 2.0 license](LICENSE).
