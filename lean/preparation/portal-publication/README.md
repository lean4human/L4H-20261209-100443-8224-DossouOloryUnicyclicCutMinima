# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dossou-Olory’s Problem 4.1 on unicyclic graphs with the fewest connected induced subgraphs

## Original statement

    For an $n$-vertex graph $G$, let $N(G)$ be the number of nonempty vertex sets $S\subseteq V(G)$ for which the induced graph $G[S]$ is connected. For each pair $(n,c)$ with $5\le c\le n-5$ or $c=n-3$, determine the minimum of $N(G)$ over the unicyclic graphs of order $n$ with exactly $c$ cut vertices. Give a construction of all graphs attaining the minimum, up to graph isomorphism.

## Source or original work

    Ahmed Alghafri and Audace A. V. Dossou-Olory, Graphs with a given number of cut vertices and the fewest connected induced subgraphs, arXiv:2612.00029v1 (2026). §8.4, item (4), printed p. 39. The question is introduced in §1.1, printed p. 3, as [10, Problem 4.1]. Definitions appear in §1.1, printed p. 2, and §2.1, printed p. 10.

## Definitions and assumptions

    The graphs are finite, simple and undirected. A unicyclic graph is connected and has $|E(G)|=|V(G)|$. A cut vertex $v$ is one for which the graph induced by $V(G)\setminus\{v\}$ is disconnected. The parameters are integers with $n\ge 3$ and $c\ge 0$, and there is no upper bound on $n$.
