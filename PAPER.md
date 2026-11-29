# Pure Nash Equilibrium Existence and Price of Stability for Lifetime-3 Temporal Network Creation Games

**Saurabh Kumar**  
*Machine-checked in Lean 4.35.0 + Mathlib*

---

## Abstract

We prove that every finite complete (simple or multi-label) $k$-terminal **Temporal Network Creation Game (tNCG)** with lifetime $\lambda^{\max} \le 3$ and any nonempty terminal set $T \subseteq V$ admits a **local**, pairwise-disjoint strategy profile $\mathbf{s}$ that is simultaneously a **Pure Nash Equilibrium (NE)** in both the **local** and **global** edge-buying models. Moreover, its social cost satisfies
$$\mathrm{SC}(\mathbf{s}) \le \min(n + |T| - 2,\; 2n - 3) \quad (n \ge 3), \qquad \mathrm{SC}(\mathbf{s}) = n - 1 \quad (n \le 2).$$
Since every terminal spanner requires at least $n - 1$ time-edges, this immediately yields a universal **Price of Stability strictly below $2$** for all $n \ge 2$ and all nonempty $T \subseteq V$ in both models. This resolves the lifetime-$3$ case left open by Bilò, Cohen, Friedrich, Gawendowicz, Klodt, Lenzner, and Skretas (IJCAI 2023; *AAMAS* 2026, arXiv:2411.03973), who proved Pure NE existence only for $\lambda^{\max} \le 2$ and for $|T| \le 2$.

Our proof rests on a new **3-Layer Multi-Label Trichotomy of $K_n$**: every 3-layer multi-label covering of $K_n$ either contains a connected single-timestamp layer, admits a 4-quadrant blow-up of $K_4$'s 1-factorization, or admits a 3-partite decomposition $(X, Q_{12}, Q_{21})$ plus $Y$ whose complement $C_{\mathrm{big}} = Y \cup Q_{12} \cup Q_{21}$ is connected in layer $2$. Global equilibrium stability is established uniformly through a timestamp-filtered undirected connected-component lower bound. We also prove two complementary structural theorems: (i) for all-pairs reachability ($T = V$) and $\lambda^{\max} \le 3$, a spanning-tree temporal spanner exists if and only if some single time-layer is connected; and (ii) for arbitrary lifetime $\lambda^{\max}$, any vertex $v \notin T$ incident to a unique strict minimum-label edge can be eliminated cleanly in local tNCG. Every theorem in this paper is completely formalized and verified without `sorry` in Lean 4 (`v4.35.0` + Mathlib) and independently accepted by six proof-checking kernels via `lake comparator --paranoid`.

---

## 1. Introduction

Temporal graphs model time-varying networks in which edges are only available at discrete timestamps, and connectivity requires **temporal paths** whose edge timestamps are non-decreasing. Bilò, Cohen, Friedrich, Gawendowicz, Klodt, Lenzner, and Skretas [1, 2] introduced the **Temporal Network Creation Game (tNCG)** as a game-theoretic model for decentralized construction of temporal spanners on a complete host graph $H = (V, E, \lambda)$.

In the $k$-terminal tNCG, $n = |V|$ selfish agents each buy a set $S_u$ of time-edges from $H$:
- in the **local** model, every edge bought by $u$ must be incident to $u$;
- in the **global** model, $u$ may buy any time-edge of $H$.

The created temporal graph is $G(\mathbf{s}) = \bigcup_{v \in V} S_v$. Each agent $u$ seeks to reach every vertex in a common nonempty terminal set $T \subseteq V$ via non-decreasing temporal walks in $G(\mathbf{s})$ while minimizing $|S_u|$ (equivalently minimizing $|S_u| + C \cdot |T \setminus R_{G(\mathbf{s})}(u)|$ for large penalty $C$).

Even though verifying whether a given strategy profile is a Pure NE is NP-hard already for $\lambda^{\max} = 2$ (global) and $\lambda^{\max} = 3$ (local) [1, 2], Pure NE existence was previously known only for:
1. **Lifetime $\lambda^{\max} \le 2$** (any $T$, local and global) [1, Thm. 5; 2, Cor. 2.5];
2. **$k = |T| \le 2$ terminals** (arbitrary lifetime, local and global) [2, Thm. 2.6].

Existence for $\lambda^{\max} \ge 3$ and $|T| \ge 3$ remained open.

### Our Contributions

1. **3-Layer Multi-Label Trichotomy of $K_n$ (Theorem 1):** We classify all 3-layer multi-label coverings of $K_n$ into three mutually exhaustive structural classes (Section 3).
2. **Simultaneous Local & Global Pure NE Existence for $\lambda^{\max} \le 3$ (Theorem 2):** Using the trichotomy, we explicitly construct for every instance a local, pairwise-disjoint strategy profile $\mathbf{s}$ that is simultaneously a Pure NE in both the local and global models, with social cost at most $\min(n + |T| - 2, 2n - 3)$ for $n \ge 3$ and $n - 1$ for $n \le 2$ (Section 4).
3. **Universal Price of Stability Bound $< 2$ (Theorems 3–4):** Combining Theorem 2 with the $|E| \ge n - 1$ terminal spanner lower bound establishes $\mathrm{PoS} < 2$ unconditionally for all $n \ge 2$ and all nonempty $T$ in both models.
4. **Sharp Spanning-Tree Characterization (Theorem 5):** For $T = V$ and $\lambda^{\max} \le 3$, a spanning-tree temporal spanner (size $n - 1$) exists if and only if some single time-layer $H_c$ is connected on $V$ (Section 5.1). Thus, outside Case 1, no spanning-tree NE can exist when $T = V$.
5. **Minimum-Edge Non-Terminal Elimination Lemma (Theorem 6):** For **arbitrary** lifetime $\lambda^{\max}$, if $H$ has a unique strict minimum-label edge $\{v, w\}$ with $v \notin T$, any local Pure NE of $H - v$ extends to a local Pure NE of $H$ via $S_v = \{(\{v, w\}, t^*)\}$ (Section 5.2).
6. **Complete Machine-Checked Formalization (Section 6):** All eight formalized theorems (including the exact numerical agent-cost equivalence bridge, Theorems 7–8) are verified without `sorry` in Lean 4.35.0 and accepted by six independent kernels (`lake comparator --paranoid`).

---

## 2. Model and Preliminaries

Let $V$ be a finite vertex set with $n = |V| \ge 1$. A **complete multi-label temporal host graph** is a map $\lambda : \binom{V}{2} \to 2^{\mathbb{N}_{\ge 1}} \setminus \{\emptyset\}$ assigning each unordered pair $e = \{u, v\}$ ($u \ne v$) a nonempty finite set of positive integer timestamps. The **lifetime** is $\lambda^{\max} = \max_{e} \max \lambda(e)$. For each $c \in \mathbb{N}$, the **layer-$c$ graph** $H_c = (V, E_c)$ has edge $\{u, v\} \in E_c$ iff $c \in \lambda(\{u, v\})$.

A **time-edge** is a pair $(e, t)$ with $e = \{u, v\} \in \binom{V}{2}$ and $t \in \lambda(e)$. A **strategy profile** $\mathbf{s} = (S_u)_{u \in V}$ assigns each agent $u$ a finite set of valid time-edges (with $u \in e$ for all $(e, t) \in S_u$ in the local model). Let $G(\mathbf{s}) = \bigcup_{u \in V} S_u$ and $\mathrm{SC}(\mathbf{s}) = \sum_{u \in V} |S_u|$.

A vertex $u$ **reaches** $v$ from time $t_0$ in a time-edge set $E$ (written $u \leadsto_{E, t_0} v$) if there is a sequence of edges $(\{v_0, v_1\}, t_1), \dots, (\{v_{m-1}, v_m\}, t_m) \in E$ with $v_0 = u$, $v_m = v$, and $t_0 \le t_1 \le \dots \le t_m$ (with $m = 0$ allowed when $u = v$). Reachability $u \leadsto_E v$ is $u \leadsto_{E, 0} v$. Given nonempty $T \subseteq V$, $E$ is a **$T$-terminal spanner** if $u \leadsto_E t$ for all $u \in V$ and $t \in T$.

A profile $\mathbf{s}$ is a **global (resp. local) Pure Nash Equilibrium** if every $S_u$ is a valid global (resp. local) strategy, $G(\mathbf{s})$ is a $T$-terminal spanner, and for every $u \in V$ and every valid global (resp. local) deviation $S'$ such that $u$ reaches all of $T$ in $G(\mathbf{s}_{-u}, S')$, we have $|S_u| \le |S'|$.

**Proposition 2.1 (Numerical Cost Equivalence — Theorems 7–8).** *If $\mathbf{s}$ is a local (resp. global) Pure NE and $C > |S_u|$, then $S_u$ minimizes $|S_u| + C \cdot |T \setminus R_{G(\mathbf{s})}(u)|$ over all local (resp. global) strategies $S'$.*

*Proof.* Under $\mathbf{s}$, $|T \setminus R_{G(\mathbf{s})}(u)| = 0$, so $u$'s cost is $|S_u|$. For any deviation $S'$, if $u$ still reaches all of $T$ then its cost is $|S'| \ge |S_u|$; otherwise $|T \setminus R(u)| \ge 1$, so its cost is at least $C > |S_u|$. $\square$

### Connected-Component Lower Bound for Global Deviations

For an undirected edge set $F \subseteq \binom{V}{2}$, let $c(F)$ denote the number of connected components of $(V, F)$. Adding one edge decreases $c(F)$ by at most $1$, so $c(F_0) \le c(F_0 \cup F_1) + |F_1|$.

**Lemma 2.2 (Component-Merging Lower Bound).** *Let $F_0, F_1 \subseteq \binom{V}{2}$, $b \in V$, and $W \subseteq V$. Suppose the vertices of $W$ lie in pairwise distinct $F_0$-components, all distinct from $b$'s $F_0$-component, yet every $x \in W$ is connected to $b$ in $F_0 \cup F_1$. Then $|W| \le |F_1|$.*

*Proof.* Every $(F_0 \cup F_1)$-component is the image of at least one $F_0$-component outside $\{C_{F_0}(x) : x \in W\}$ (since each $C_{F_0}(x)$ merges into $C_{F_0 \cup F_1}(b)$). Hence $c(F_0 \cup F_1) \le c(F_0) - |W|$, and $c(F_0) \le c(F_0 \cup F_1) + |F_1|$ yields $|W| \le |F_1|$. $\square$

Applying Lemma 2.2 with $F_0 = \emptyset$, $F_1 = \{e : (e, t) \in E\}$, $b = t_0 \in T$, and $W = V \setminus \{t_0\}$ immediately proves **Theorem 3**: every terminal spanner $E$ for nonempty $T$ has $|E| \ge n - 1$.

**Lemma 2.3 (Unified Global Hub Deviation Bound).** *Suppose $u \in U \subseteq B \subseteq V$, $W \subseteq T$ is disjoint from $B$, every host edge crossing the cut $(U, V \setminus U)$ has all timestamps $\ge 2$, and every edge of $G(\mathbf{s}_{-u})$ with timestamp $\ge 2$ has both endpoints in $B$. Then any global deviation $S'$ letting $u$ reach all of $T$ in $E' = G(\mathbf{s}_{-u}, S')$ satisfies*
$$|W| \le |\{(e, t) \in S' : t \ge 2\}| \le |S'|.$$

*Proof.* For each $x \in W \subseteq V \setminus U$, any temporal walk in $E'$ from $(u, 0)$ to $x$ must first exit $U$ at some edge crossing $(U, V \setminus U)$, which necessarily has timestamp $\ge 2$. Thereafter, every edge on the suffix has timestamp $\ge 2$. Let $F_0 = \{\{u, z\} : z \in B\}$ and $F_1 = \{e : (e, t) \in S',\, t \ge 2\}$. Every edge of $E'$ with timestamp $\ge 2$ either lies in $F_1$ or has both endpoints in $B$ (already connected via $u$ in $F_0$). Thus $u$ is connected to every $x \in W$ in $F_0 \cup F_1$, while every $x \in W \subseteq V \setminus B$ is isolated in $F_0$. Lemma 2.2 yields $|W| \le |F_1| \le |\{(e, t) \in S' : t \ge 2\}|$. $\square$

---

## 3. The 3-Layer Multi-Label Trichotomy of $K_n$

**Theorem 1 (3-Layer Multi-Label Trichotomy).** *Let $H$ be a valid complete multi-label host graph on a nonempty finite set $V$ with lifetime $\lambda^{\max} \le 3$. Then at least one of the following holds:*
1. *(Case 1 — Connected Layer)* *Some single time-layer $H_c$ ($c \in \{1, 2, 3\}$) is connected on $V$.*
2. *(Case 2 — 4-Quadrant Blow-Up of $K_4$)* *$V$ partitions into four nonempty sets $Q_{11}, Q_{12}, Q_{21}, Q_{22}$ whose cross-edge label sets are uniquely:*
   $$\lambda(Q_{11}, Q_{12}) = \lambda(Q_{21}, Q_{22}) = \{1\}, \quad \lambda(Q_{11}, Q_{22}) = \lambda(Q_{12}, Q_{21}) = \{2\}, \quad \lambda(Q_{11}, Q_{21}) = \lambda(Q_{12}, Q_{22}) = \{3\}.$$
3. *(Case 3 — 3-Partite Plus Layer-2 Connected Complement)* *$V$ partitions into nonempty $X$ and $C_{\mathrm{big}}$ containing nonempty disjoint subsets $Q_{12}, Q_{21} \subseteq C_{\mathrm{big}}$ such that $H_2[C_{\mathrm{big}}]$ is connected, $1 \notin \lambda(u, v)$ for all $u \in Q_{21}, v \notin Q_{21}$, and:*
   $$\lambda(X, Q_{12}) = \{1\}, \qquad \lambda(Q_{12}, Q_{21}) = \{2\}, \qquad \lambda(X, Q_{21}) = \{3\}.$$

*Proof.* Assume $H_1, H_2, H_3$ are all disconnected. Since $H_1$ is disconnected, $V$ partitions into nonempty $A_1 \sqcup A_2$ with $1 \notin \lambda(A_1, A_2)$. Since $H_3$ is disconnected, $V$ partitions into nonempty $B_1 \sqcup B_2$ with $3 \notin \lambda(B_1, B_2)$. Consider the four intersections $Q_{ij} = A_i \cap B_j$ ($i, j \in \{1, 2\}$).

Every edge between $Q_{11}$ and $Q_{22}$ crosses both the $A$-cut (forbidding $1$) and the $B$-cut (forbidding $3$); since $\lambda(e) \subseteq \{1, 2, 3\}$ is nonempty, $\lambda(Q_{11}, Q_{22}) = \{2\}$, and similarly $\lambda(Q_{12}, Q_{21}) = \{2\}$.

- **If all four $Q_{ij}$ are nonempty:** Because $H_2$ is disconnected, no vertex $x \in Q_{11}$ can have a label-$2$ edge to $Q_{12}$ (else $H_2$ would connect the two complete bipartite layer-$2$ graphs $K_{Q_{11}, Q_{22}}$ and $K_{Q_{12}, Q_{21}}$, making $H_2$ connected on $V$). Similarly no label-$2$ edge crosses $(Q_{21}, Q_{22})$, $(Q_{11}, Q_{21})$, or $(Q_{12}, Q_{22})$. Combined with the $A$-cut (no $1$ between $A_1, A_2$) and $B$-cut (no $3$ between $B_1, B_2$), every cross-quadrant edge has a unique label: $\{1\}$ on $(Q_{11}, Q_{12})$ and $(Q_{21}, Q_{22})$; $\{3\}$ on $(Q_{11}, Q_{21})$ and $(Q_{12}, Q_{22})$. This is **Case 2**.
- **If at least one $Q_{ij}$ is empty:** Since $A_1, A_2, B_1, B_2$ are all nonempty, at most two $Q_{ij}$ can be empty, and if two are empty they must be opposite diagonals (e.g., $Q_{11} = Q_{22} = \emptyset$), which would make $H_2$ contain the complete bipartite graph $K_{Q_{12}, Q_{21}}$ spanning $V$, contradicting $H_2$ disconnected. Hence **exactly one** quadrant is empty. By the symmetries swapping $A_1 \leftrightarrow A_2$ and $B_1 \leftrightarrow B_2$, WLOG $Q_{22} = \emptyset$ and $Q_{11}, Q_{12}, Q_{21}$ are all nonempty.
  Then $Q_{12} \cup Q_{21}$ lies in a single connected component $C_{\mathrm{big}}$ of $H_2$ (via the complete bipartite layer-$2$ edges between $Q_{12}$ and $Q_{21}$). Since $H_2$ is disconnected, $X := V \setminus C_{\mathrm{big}} \subseteq Q_{11}$ is nonempty. No edge between $X$ and $C_{\mathrm{big}}$ can carry label $2$; since $X \subseteq A_1 \cap B_1$, $Q_{12} = A_1 \cap B_2$, and $Q_{21} = A_2 \cap B_1$, we obtain $\lambda(X, Q_{12}) = \{1\}$ (no $2$, and $B$-cut forbids $3$) and $\lambda(X, Q_{21}) = \{3\}$ (no $2$, and $A$-cut forbids $1$). Finally, $Q_{21} = A_2$ (as $Q_{22} = \emptyset$), so the $A$-cut forbids label $1$ between $Q_{21}$ and $V \setminus Q_{21} = A_1$. This is **Case 3**. $\square$

---

## 4. Simultaneous Local and Global Pure NE Existence for $\lambda^{\max} \le 3$

**Theorem 2.** *For every valid complete multi-label host graph $H$ on $n \ge 1$ vertices with $\lambda^{\max} \le 3$ and every nonempty terminal set $T \subseteq V$, there exists a local, pairwise-disjoint strategy profile $\mathbf{s}$ that is simultaneously a local and global Pure NE, with $\mathrm{SC}(\mathbf{s}) \le \min(n + |T| - 2, 2n - 3)$ for $n \ge 3$ and $\mathrm{SC}(\mathbf{s}) = n - 1$ for $n \le 2$.*

*Proof Overview.*
- **Base case $|T| = 1$ ($T = \{t_0\}$):** Set $S_{t_0} = \emptyset$ and $S_u = \{(\{u, t_0\}, c_u)\}$ for $u \ne t_0$ with any $c_u \in \lambda(\{u, t_0\})$. Cost is $n - 1$; dropping $S_u$ isolates $u$ from $t_0$.
- **Assume $|T| \ge 2$ and apply Theorem 1:**
  - **Case 1 (Layer $H_c$ connected):** Pick $r \in T$ and a BFS spanning tree of $H_c$ rooted at $r$. Set $S_r = \emptyset$ and $S_u = \{(\{u, p(u)\}, c)\}$ for $u \ne r$. Cost is $n - 1$; dropping $S_u$ disconnects $u$'s subtree from $r \in T$.
  - **Case 2 (4 quadrants $Q_{11}, Q_{12}, Q_{21}, Q_{22}$, $n \ge 4$):** Note the Klein-4 symmetries swapping rows $(Q_{11}, Q_{12}) \leftrightarrow (Q_{21}, Q_{22})$ and columns $(Q_{11}, Q_{21}) \leftrightarrow (Q_{12}, Q_{22})$, both preserving all six cross-quadrant label equations. Up to Klein-4 symmetry, every nonempty $T$ with $|T| \ge 2$ falls into one of five subcases:

| Subcase | Condition on $T$ | Construction (hubs + 1-edge agents) | Social Cost | Global Hub Bound |
|---|---|---|---|---|
| **2(a-i)** | $T \cap Q_{11} \ne \emptyset$, $T \cap Q_{21} \ne \emptyset$ | Label-1 double star on $A_1 = Q_{11} \cup Q_{12}$ (centers $q_{11}, q_{12}$) and $A_2 = Q_{21} \cup Q_{22}$ (centers $q_{21}, q_{22}$); $q_{12}$ buys direct edges to $(T \cap A_2) \setminus \{q_{22}\}$ (label 2 to $Q_{21}$, label 3 to $Q_{22}$); $q_{22}$ symmetrically buys to $(T \cap A_1) \setminus \{q_{12}\}$. | $n - 2 + |(T \cap A_2) \setminus \{q_{22}\}| + |(T \cap A_1) \setminus \{q_{12}\}| \le \min(n + |T| - 2, 2n - 4)$ | Lemma 2.3 on $(A_1, A_1 \cup \{q_{22}\})$ and $(A_2, A_2 \cup \{q_{12}\})$ |
| **2(a-ii)** | $T \subseteq Q_{11} \cup Q_{22}$, both nonempty | Spanning tree rooted at $q_{22} \in T \cap Q_{22}$: $Q_{11} \xrightarrow{2} q_{22}$, $Q_{22} \setminus \{q_{22}\} \xrightarrow{2} q_{11}$, $Q_{12} \xrightarrow{1} q_{11}$, $Q_{21} \xrightarrow{1} q_{22}$. | $n - 1$ | Tree (1-edge drops) |
| **2(b-i)** | $T \subseteq Q_{11}$, $|T| \ge 2$ | Spanning tree rooted at $q_{22}$: $Q_{11} \xrightarrow{2} q_{22}$, $Q_{12} \xrightarrow{1} t_0$, $Q_{21} \xrightarrow{1} q_{22}$, $Q_{22} \setminus \{q_{22}\} \xrightarrow{1} q_{21}$. | $n - 1$ | Tree (1-edge drops) |
| **2(b-ii-1)** | $T \subseteq A_1$, $T \cap Q_{11} = \{q_{11}\}$, $T \cap Q_{12} \ne \emptyset$ | $S_{q_{11}} = \emptyset$, label-1 double stars on $A_1, A_2$; $q_{22}$ buys $(\{q_{22}, q_{11}\}, 2)$ and $(\{q_{22}, y\}, 3)$ for $y \in T \cap Q_{12}$. | $n + |T| - 2 \le 2n - 4$ | Lemma 2.3 on $(A_2, A_2, T)$ |
| **2(b-ii-2)** | $T \subseteq A_1$, $|T \cap Q_{11}| \ge 2$, $T \cap Q_{12} \ne \emptyset$ | $Q_{11} \xrightarrow{2} q_{22}$, $Q_{12} \xrightarrow{1} q_{11}$, label-1 star on $A_2$; $q_{22}$ buys $(\{q_{22}, y\}, 3)$ for $y \in T \cap Q_{12}$. | $n - 1 + |T \cap Q_{12}| \le \min(n + |T| - 3, 2n - 5)$ | Lemma 2.3 on $(A_2, A_2 \cup Q_{11}, T \cap Q_{12})$ |

  - **Case 3 ($X, C_{\mathrm{big}}, Q_{12}, Q_{21}$, $n \ge 3$):** Pick $a^* \in Q_{12}$, and pick $b^* \in T \cap Q_{21}$ if nonempty (else arbitrary $b^* \in Q_{21}$).
    - **Subcase 3(a) ($T \cap X = \emptyset$):** Root a layer-2 spanning tree of $C_{\mathrm{big}}$ at $r \in T \cap C_{\mathrm{big}}$; each $x \in X$ buys $(\{x, a^*\}, 1)$. Spanning tree of cost $n - 1$.
    - **Subcase 3(b) ($T \cap X \ne \emptyset$ and $T \cap C_{\mathrm{big}} \subseteq \{b^*\}$):** Root a layer-2 spanning tree of $C_{\mathrm{big}}$ at $b^*$; each $x \in X$ buys $(\{x, b^*\}, 3)$. Spanning tree of cost $n - 1$.
    - **Subcase 3(c) ($T \cap X \ne \emptyset$ and $(T \cap C_{\mathrm{big}}) \setminus \{b^*\} \ne \emptyset$):** Pick $t_c \in (T \cap C_{\mathrm{big}}) \setminus \{b^*\}$, root a layer-2 spanning tree $T_2$ of $C_{\mathrm{big}}$ at $t_c$, assign $S_{t_c} = \emptyset$, $S_x = \{(\{x, a^*\}, 1)\}$ for $x \in X$, $S_u = \{(\{u, p(u)\}, 2)\}$ for $u \in C_{\mathrm{big}} \setminus \{t_c, b^*\}$, and
      $$S_{b^*} = \{(\{b^*, p(b^*)\}, 2)\} \cup \{(\{b^*, x\}, 3) : x \in T \cap X\}.$$
      Its social cost is $n - 1 + |T \cap X| \le \min(n + |T| - 2, 2n - 3)$ (since $t_c \in T \setminus X$ and $|C_{\mathrm{big}}| \ge 2$). For any global deviation $S'$ of $b^*$, split $S' = S'_1 \sqcup S'_{\ge 2}$ into edges of timestamp $< 2$ versus $\ge 2$:
      - If $S'_1 \ne \emptyset$, then $|S'_1| \ge 1$ and Lemma 2.3 applied with $U = Q_{21}$ (which has no incident label-1 crossing edges), $B = C_{\mathrm{big}}$, and $W = T \cap X$ gives $|S'_{\ge 2}| \ge |T \cap X|$, hence $|S'| \ge |T \cap X| + 1 = |S_{b^*}|$.
      - If $S'_1 = \emptyset$, then $b^*$ has **no** incident edge of timestamp $< 2$ in $G(\mathbf{s}_{-b^*}, S')$, so every terminal in $\{t_c\} \cup (T \cap X)$ must be reached from $b^*$ using only edges of timestamp $\ge 2$. In the timestamp-$\ge 2$ edges of $G(\mathbf{s}_{-b^*})$ (namely $T_2 - \{b^*, p(b^*)\}$), every $x \in T \cap X$ is isolated and $t_c$ is disconnected from $b^*$. Lemma 2.2 yields $|S'| = |S'_{\ge 2}| \ge |\{t_c\} \cup (T \cap X)| = |T \cap X| + 1 = |S_{b^*}|$. $\square$

**Corollary 4.1 (Price of Stability $< 2$ — Theorem 4).** *For all $n \ge 2$, $\lambda^{\max} \le 3$, and nonempty $T \subseteq V$, both the local and global Price of Stability are strictly less than $2$, and every terminal spanner $E$ satisfies $\mathrm{SC}(\mathbf{s}) < 2|E|$ and $\mathrm{SC}(\mathbf{s}) \le |E| + |T| - 1$.*

---

## 5. Complementary Structural Results

### 5.1 Sharp Spanning-Tree Characterization for $T = V$

**Theorem 5.** *For $T = V$ and $\lambda^{\max} \le 3$, there exists a valid temporal spanner $E$ with $|E| \le n - 1$ if and only if some single time-layer $H_c$ ($c \in \{1, 2, 3\}$) is connected on $V$.*

*Proof.* ($\Leftarrow$) A spanning tree of a connected layer $H_c$ gives a size-$(n-1)$ temporal spanner.  
($\Rightarrow$) Let $E$ be an all-pairs temporal spanner with $|E| \le n - 1$, and let $F = \{e : (e, t) \in E\}$. Since $(V, F)$ is connected, $n - 1 \le |F| \le |E| \le n - 1$, so $|F| = |E| = n - 1$: every edge $e \in F$ carries a unique timestamp in $E$ and is a **bridge** of $(V, F)$. For any two adjacent edges $(\{u, v\}, t_1), (\{v, w\}, t_2) \in E$ ($u \ne w$), deleting $\{u, v\}$ separates $u$ from $\{v, w\}$ and deleting $\{v, w\}$ separates $\{u, v\}$ from $w$. Thus any temporal walk from $u$ to $w$ must traverse $\{u, v\}$ (at time $t_1$) before traversing $\{v, w\}$ (at time $t_2$), forcing $t_1 \le t_2$. By symmetry, $t_2 \le t_1$, hence $t_1 = t_2$. Since $(V, F)$ is connected, all edges of $E$ share a single timestamp $c \in \{1, 2, 3\}$, so $H_c$ is connected on $V$. $\square$

### 5.2 Minimum-Edge Non-Terminal Elimination (Arbitrary Lifetime)

**Theorem 6.** *For arbitrary lifetime $\lambda^{\max}$, let $H$ be a simple complete host graph with a unique strict minimum-label edge $e^* = \{v, w\}$ (timestamp $t^*$) such that $v \notin T$. Then any local Pure NE $\mathbf{s}'$ on $H - v$ lifts to a local Pure NE $\mathbf{s}$ on $H$ by setting $S_v = \{(\{v, w\}, t^*)\}$ and keeping $S_u = S'_u$ for $u \ne v$.*

*Proof.* Every edge of $H - v$ has timestamp $> t^*$, so $v$ reaches all of $T$ via $v \xrightarrow{t^*} w$ followed by $w$'s paths in $G(\mathbf{s}')$, and dropping $S_v$ isolates $v$. For any $u \ne v$ and any local deviation $S'$ of $u$, consider $E_{\mathrm{dev}} = G(\mathbf{s}_{-u}, S')$ and $E_{-v} = \{(e, t) \in E_{\mathrm{dev}} : v \notin e\}$. Every edge in $E_{-v}$ has timestamp $> t^*$. By induction along any temporal walk in $E_{\mathrm{dev}}$ starting at $(u, 0)$, every reachable pair $(x, \tau)$ satisfies: (i) if $x \ne v$, there is a walk in $E_{-v}$ from $(u, 0)$ to $(x, \tau')$ with $\tau' \le \tau$; and (ii) if $x = v$, then $u = w$ or $t^* < \tau$. Indeed, entering $v$ via $\{v, w\}$ when $u \ne w$ requires first reaching $w \ne u$ in $E_{-v}$, forcing time $> t^*$; leaving $v$ via $S'$ returns directly to $u$ (by locality), and leaving $v$ via $(\{v, w\}, t^*)$ is possible only when $u = w$, again returning to $u$. Hence dropping all edges incident to $v$ from $S'$ preserves $u$'s reachability to $T \subseteq V \setminus \{v\}$, so $|S_u| = |S'_u| \le |S' \cap E_{-v}| \le |S'|$. $\square$

---

## 6. Machine-Checked Formalization and Computational Verification

- **Lean 4 Formalization:** All definitions and Theorems 1–8 are formalized in Lean `v4.35.0` + Mathlib (`Challenge.lean`, `Solution.lean`, and `TemporalNCG/*.lean`) with zero `sorry`, zero `native_decide`, and axioms strictly `[propext, Quot.sound, Classical.choice]`. The formalization passes Lean 4.35's built-in `lake comparator --paranoid`, independently accepted by six proof-checking kernels (Lean default, Lean paranoid, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
- **Computational Cross-Check:** Independently of the Lean proof, all constructions in Theorem 2 were verified in Python with **0 failures** across all **10,935** simple lifetime-3 instances on $n = 4$ vertices (all $3^6 = 729$ labelings $\times$ all $15$ nonempty $T$, exact local and global deviation checks) and **2,550** forced multi-label Case 2 and Case 3 instances on $n \in \{5, 6, 7\}$.

---

## References

[1] D. Bilò, S. Cohen, T. Friedrich, H. Gawendowicz, N. Klodt, P. Lenzner, and G. Skretas. *Temporal Network Creation Games.* Proceedings of the 32nd International Joint Conference on Artificial Intelligence (IJCAI 2023), pp. 2536–2544, 2023. DOI: `10.24963/ijcai.2023/282`.

[2] D. Bilò, S. Cohen, T. Friedrich, H. Gawendowicz, N. Klodt, P. Lenzner, and G. Skretas. *Temporal Network Creation Games.* Autonomous Agents and Multi-Agent Systems (AAMAS 2026), arXiv:2411.03973.
