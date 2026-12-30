# How the order bound arises

Let $G$ have chromatic number $r+1$, where $r\ge 3$, and assume that every proper subgraph is $r$-colorable. Let $F$ be a set of $d$ edges whose deletion leaves a graph with a proper $q$-coloring $c$. Write

$$
q=k+1,\qquad k\ge 1,\qquad D=\binom{r}{2}-e(T_k(r)).
$$

Here $T_k(r)$ is the balanced complete $k$-partite graph. Empty parts are allowed. The question is whether $d$ can be less than $D$, and whether one graph works at every target.

## The lower bound when some vertex is missed

This is the color-pair argument of Rödl and Tuza, Theorem 1.3 of [On color critical graphs](https://www.sciencedirect.com/science/article/pii/0095895685900668). Let $S$ consist of the endpoints of $F$. Suppose $G[S]$ has a proper $r$-coloring $f$. This holds in particular if $S$ misses a vertex. On the $r$ colors draw all unordered pairs **except** those realized by the endpoints of an edge of $F$.

If this graph contained a $q$-clique, relabel $c$ by the clique colors. Keep $f$ on those vertices of $S$ whose colors lie outside the clique. Use the relabeled $c$ everywhere else. An edge with both ends in the first group is proper by $f$, and an edge between the two groups is proper because their colors are disjoint. A conflict inside the second group would have to be in $F$, hence both endpoints would be in $S$ with distinct $f$-colors in the clique. That pair was excluded. This contradicts the chromatic number of $G$.

By Turán's theorem there are at most $e(T_k(r))$ drawn pairs, so $d\ge D$. If $d=D$, every deleted edge accounts for a distinct pair, and the drawn graph must be isomorphic to $T_k(r)$. This equality statement assumes the specified coloring of $G[S]$ exists.

Since $|S|\le 2d$, the argument proves the bound whenever $2D\le n+1$. For $q\ge3$, the inequality $e(T_k(r))\ge\lfloor r^2/4\rfloor$ shows that $2n\ge r^2$ suffices. See [Paint](Critical/Paint.lean), [Lower](Critical/Lower.lean) and [Main](Critical/Main.lean).

## The lower bound when the deleted edges cover the graph

Suppose $d<D$. The preceding argument shows that the graph $H=(V(G),F)$ has no isolated vertices. For each color class $S_i$ of $c$, write $a_i$ for the chromatic number of $H[S_i]$, allowing zero for an empty class. We claim that

$$
a_i^2+|S_i|\ \le\ 2a_i+\sum_{x\in S_i}\deg_H(x).
$$

For $a_i\le1$ this follows from the absence of isolates. Otherwise remove all vertices of degree less than $a_i-1$ in $H$ from this class. The remaining graph still needs $a_i$ colors. Any coloring with fewer colors could be extended by putting the removed vertices back one by one using a palette of size $a_i-1$. So at least $a_i$ vertices contribute at least $a_i-1$ each, and the others contribute at least one each. This proves the claim. Degrees here are measured in all of $H$.

Put $A=\sum_i a_i$. Using disjoint palettes gives a proper coloring of $G$ because every edge inside a class belongs to $F$. Thus $A\ge r+1$. For $q\le r+1$ the sum of the displayed inequalities and Cauchy–Schwarz give

$$
(r+1)^2-2q(r+1)\ \le\ A^2-2qA\ \le\ q(2d-n).
$$

In particular if $q=2$ and $d\le\binom{r}{2}-1$, then $2n\le r^2-1$. This is impossible in our range. See [Degree](Critical/Degree.lean) and [Threshold](Critical/Threshold.lean).

## One construction for all targets

Start with a bipartite graph with $r$ labeled roots on one side. Require two properties.

1. No proper $r$-coloring gives the roots distinct colors.
2. After any one vertex is removed, the identity coloring of the remaining roots extends to an $r$-coloring.

Add a clique on the roots. From this graph take a spanning subgraph minimal under edge deletion among those that cannot be colored with $r$ colors. Deleting a vertex still permits $r$ colors by property 2. Thus every proper subgraph is $r$-colorable, and restoring a deleted vertex with one extra color gives chromatic number exactly $r+1$.

For any $k\ge1$, color root $i$ by $i\bmod k$, and use the first $k$ colors on the rest of its side. Color the opposite side with one new color. Delete just the monochromatic root edges still present. There are at most $D$ of them by the balanced sizes of the residue classes. The edge minimization preceded the choice of $k$. See [Panel](Critical/Panel.lean), [Prune](Critical/Prune.lean) and [Palette](Critical/Palette.lean).

## Fitting every order

In either construction below, to delete root $i$ give the whole opposite side color $i$. Color all non-roots on the root side with one other color. Keep the colors on the surviving roots.

### Orders from $3r+1$ onwards

The starting point is the layered graph of Rödl and Tuza, Theorem 1.2. Use three layers of $r$ vertices each and one apex, with consecutive layers joined except at equal labels. The apex sees the whole last layer. Distinct root colors would propagate through both following layers, leaving no color for the apex.

For an additional $s$ vertices, $0\le s<r$, duplicate the first $s$ labels of the middle layer. Both copies have the same root neighbors. Distribute the links from a doubled label $i$ to the last layer by giving the extra copy the link to label $1$ if $i=0$ and label $0$ otherwise. Keep all other links on the original. Both copies are used since $r\ge3$. The color propagation still holds.

When a middle vertex disappears, choose a last-layer vertex $j$ it served. Give that vertex the missing middle label and the apex color $j$, keeping all other labels. For deletion of a last-layer vertex, give its color to the apex. Deleting the apex leaves the labeling itself.

To add another $r$ vertices, prepend a new root layer and join it to the old roots except at equal labels. The old roots are forced to copy the new colors. A deletion in the old graph uses the old extension with the new roots colored by their labels. This accounts for all larger orders. See [Split](Critical/Split.lean), [Core](Critical/Core.lean), [Drop](Critical/Drop.lean) and [Prepend](Critical/Prepend.lean).

### Intermediate orders

For $n=2r+2+s$, $1\le s<r$, add two vertices $u,v$ on the root side. On the opposite side put $b_0,\ldots,b_{r-1}$ and $c_1,\ldots,c_s$.

- Vertex $b_i$ sees every root except $i$. Also $u$ sees every $b_i$ except $b_0$, and $v$ sees precisely those $b_i$ with $i\notin\{1,\ldots,s\}$.
- Vertex $c_j$ sees $u,v$ and all roots except $0,j$.

With distinct root colors, $b_i$ must take $i$, so $u$ takes 0 and $v$ takes some $j$ in the specified range. Then $c_j$ is blocked.

For the remaining deletion checks, color every surviving $b_i$ by $i$. Removing $b_i$ permits $u=v=i$ in color, and each $c_j$ can take a color in $\{0,j\}$ different from $i$. Removing $c_j$ permits colors $0,j$ on $u,v$ and color $h$ on each remaining $c_h$. If $u$ is removed, give $v$ color 1 and each $c_j$ color 0. If $v$ is removed, give $u$ color 0 and each $c_j$ color $j$. See [Terminals](Critical/Terminals.lean) and [Exceptions](Critical/Exceptions.lean).

### Six small graphs

In the stated range the only orders below $2r+3$ occur at $r=3,4$. For each of those values [Seeds](Critical/Seeds.lean) supplies a graph for $n=2r,2r+1,2r+2$. Each has an initial clique of size $r$. All other vertices in a putative $r$-coloring would have to use colors on that clique. Lean rules this out from the listed edges. It checks each vertex-deletion coloring and counts the conflicts in a coloring for each target from 2 through $r$. The same minimal-subgraph argument gives full criticality, which already handles larger targets. [Certificate](Critical/Certificate.lean) connects these checks to the general statement.

[Main](Critical/Main.lean) combines the ranges. At the other extreme, the first possible order $r+1$ forces a complete graph. There the answer is $\binom{r+1}{2}-e(T_q(r+1))$, as proved separately in [Small](Critical/Small.lean).
