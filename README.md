# A Paley tournament obstruction for subdivided parallel arcs

## Original statement

For every positive integer $j$, write $3^{2j+1}=4k+3$. Some tournament of order $4k+3$ avoids the one-subdivision of the two-vertex digraph with $k+2$ parallel arcs in the same direction.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Graphs are finite. Arc indices are distinct even when their endpoints coincide. Embeddings into tournaments preserve oriented edges.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 6, Paley tournament lower bound

Let $q=3^{2j+1}=4k+3$ for some positive integer $j$, and let $T$ be the Paley tournament on $\mathbb{F}_{q}$, where $x\to y$ if and only if $y-x$ is a nonzero square. Recall that $T$ is doubly regular. Indeed, every vertex has out-degree $2k+1$, and the affine maps $z\mapsto az+b$ with $a$ a nonzero square act transitively on the arcs of $T$. Thus every pair of distinct vertices has the same number of common out-neighbours, which by double counting is $q\binom{2k+1}{2}/\binom{q}{2}=k$. Hence, if $x\to y$, then $|\Lambda(x,y)|=(2k+1)-k-1=k\quad\text{and}\quad|\Lambda(y,x)|=(2k+1)-k=k+1.$ Now let $D$ consist of two vertices $u,v$ and $k+2$ parallel arcs from $u$ to $v$, and let $H=\operatorname{Sub}_{1}(D)$. A copy of $H$ in $T$ would require an ordered pair $x,y$ with $|\Lambda(x,y)|\geq k+2$, which is impossible. Since $|V(H)|=k+4$, we obtain $\vec{r}(H)\geq 4k+4=4|V(H)|-12.$
