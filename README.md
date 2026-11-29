# Pure Nash Equilibrium Existence and Price of Stability for Lifetime-3 Temporal Network Creation Games

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving the unconditional existence of **Pure Nash Equilibria (NE)** and a universal **Price of Stability bound strictly below 2** for all finite complete (simple or multi-label) **$k$-terminal Temporal Network Creation Games (tNCG)** with lifetime $\lambda^{\max} \le 3$ and arbitrary nonempty terminal sets $T \subseteq V$, simultaneously in **both the local and global** edge-buying models.

## Background & Mathematical Significance

In the **Temporal Network Creation Game (tNCG)** introduced by Bilò, Cohen, Friedrich, Gawendowicz, Klodt, Lenzner, and Skretas (IJCAI 2023; *Autonomous Agents and Multi-Agent Systems* 2026, [arXiv:2411.03973](https://arxiv.org/abs/2411.03973)), $n$ selfish agents correspond to vertices of a complete undirected temporal host graph $H = (V, E, \lambda)$, where each edge $e$ carries a nonempty finite set of positive integer timestamps $\lambda(e) \subseteq \{1, \dots, \lambda^{\max}\}$. Each agent $u \in V$ purchases a set $S_u$ of time-edges—restricted to edges incident to $u$ in the **local** model, or arbitrary edges of $H$ in the **global** model—to minimize $|S_u|$ while ensuring that $u$ can reach every terminal in a fixed nonempty set $T \subseteq V$ via non-decreasing temporal walks in the union graph $G(\mathbf{s}) = \bigcup_{v \in V} S_v$.

Prior literature established Pure NE existence only for:
- **Lifetime $\lambda^{\max} \le 2$** (IJCAI 2023, Theorem 5; AAMAS 2026, Corollary 2.5), and
- **$k = |T| \le 2$ terminals** (AAMAS 2026, Theorem 2.6).

Existence for $\lambda^{\max} \ge 3$ with $k \ge 3$ terminals was open. This work completely resolves the $\lambda^{\max} \le 3$ regime for **all** finite $n \ge 1$, **all** nonempty terminal sets $T \subseteq V$, and **all** simple or multi-label complete host graphs, simultaneously for both local and global deviations.

## Formalized Theorems (`Challenge.lean` / `Solution.lean`)

All eight statements in [`Challenge.lean`](Challenge.lean) are proved without `sorry` in [`Solution.lean`](Solution.lean) using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`):

| # | Declaration (`namespace TemporalNCG`) | Informal Statement |
|---|---|---|
| 1 | `three_layer_trichotomy` | **3-Layer Multi-Label Trichotomy of $K_n$:** Every valid complete multi-label host graph with $\lambda^{\max} \le 3$ on a nonempty finite set $V$ satisfies at least one of: **(Case 1)** some single time-layer $H_c$ ($c \in \{1, 2, 3\}$) is connected on $V$; **(Case 2)** $V$ partitions into four nonempty quadrants $Q_{11}, Q_{12}, Q_{21}, Q_{22}$ whose cross-edge label sets are uniquely $\{1\}$ on $(Q_{11}, Q_{12})$ and $(Q_{21}, Q_{22})$, $\{2\}$ on $(Q_{11}, Q_{22})$ and $(Q_{12}, Q_{21})$, and $\{3\}$ on $(Q_{11}, Q_{21})$ and $(Q_{12}, Q_{22})$ (a blow-up of $K_4$'s 1-factorization); or **(Case 3)** $V$ partitions into nonempty $X$ and $C_{\mathrm{big}} \supseteq Q_{12} \sqcup Q_{21}$ (with $Q_{12}, Q_{21}$ nonempty disjoint) such that $H_2[C_{\mathrm{big}}]$ is connected, no label-1 edge leaves $Q_{21}$, and cross-labels are $\{1\}$ on $(X, Q_{12})$, $\{2\}$ on $(Q_{12}, Q_{21})$, and $\{3\}$ on $(X, Q_{21})$. |
| 2 | `exists_ne_lifetime_three` | **Simultaneous Local & Global Pure NE Existence ($\lambda^{\max} \le 3$):** For every valid complete multi-label host graph with lifetime $\le 3$ and every nonempty $T \subseteq V$, there exists a **local** strategy profile $\mathbf{s}$ with pairwise-disjoint strategies that is simultaneously a Pure NE in both the local (`IsLocalNE`) and global (`IsGlobalNE`) models, with social cost $\mathrm{SC}(\mathbf{s}) \le \min(n + |T| - 2, 2n - 3)$ for $n \ge 3$ (and $n - 1$ for $n \le 2$). |
| 3 | `terminalSpanner_card_ge` | **Terminal Spanner Lower Bound:** For arbitrary lifetime, every terminal spanner $E$ for a nonempty terminal set $T$ satisfies $|E| \ge |V| - 1$. |
| 4 | `pos_bound_lifetime_three` | **Universal Price of Stability Bound $< 2$:** For every lifetime-3 instance with $|V| \ge 2$ and nonempty $T$, there exists a simultaneous local and global Pure NE $\mathbf{s}$ satisfying $\mathrm{SC}(\mathbf{s}) < 2 |E|$ and $\mathrm{SC}(\mathbf{s}) \le |E| + |T| - 1$ for every terminal spanner $E$. |
| 5 | `spanning_tree_iff_layer_connected` | **Sharp All-Pairs Spanning-Tree Characterization:** For $T = V$ and $\lambda^{\max} \le 3$, a spanning-tree temporal spanner ($|E| \le |V| - 1$) exists if and only if some single time-layer $H_c$ ($c \in \{1, 2, 3\}$) is connected on $V$. |
| 6 | `min_edge_nonterminal_elimination` | **Minimum-Edge Non-Terminal Elimination (Arbitrary Lifetime):** For arbitrary lifetime $\lambda^{\max}$, if $\{v, w\}$ is a unique strict minimum-label edge with $v \notin T$, any local Pure NE on $V \setminus \{v\}$ lifts to a local Pure NE on $V$ by assigning $S_v = \{(\{v, w\}, t^*)\}$. |
| 7 | `isLocalNE_minimizes_agentCost` | **Local Numerical Cost Equivalence:** If $\mathbf{s}$ satisfies `IsLocalNE` and $C > |S_u|$, then $\mathbf{s}$ minimizes $|S_u| + C \cdot |T \setminus R_{G(\mathbf{s})}(u)|$ over all local deviations $S'$ (including deviations that leave terminals unreachable). |
| 8 | `isGlobalNE_minimizes_agentCost` | **Global Numerical Cost Equivalence:** Same exact minimization property for `IsGlobalNE` over all global deviations $S'$. |

## Proof Architecture & Repository Layout

- [`Challenge.lean`](Challenge.lean) (286 lines, Mathlib-only imports): Auditable definitions and the eight theorem statements (with `sorry` placeholders for Comparator).
- [`Solution.lean`](Solution.lean) (128 lines): Exports all eight proved theorems matching `Challenge.lean` declaration-for-declaration.
- [`TemporalNCG/Defs.lean`](TemporalNCG/Defs.lean): Exact mirror of definitions from `Challenge.lean` (no custom `structure`/`inductive` types).
- [`TemporalNCG/Basic.lean`](TemporalNCG/Basic.lean): Temporal reachability monotonicity/barrier lemmas, numerical agent-cost equivalence proofs, undirected connected-component counting (`card_ge_of_merging_to_base`), terminal spanner lower bound, and rooted BFS spanning-tree construction (`exists_rooted_parent`).
- [`TemporalNCG/Trichotomy.lean`](TemporalNCG/Trichotomy.lean): Complete proof of the 3-layer multi-label trichotomy via disconnected-layer bipartitions and the 4-quadrant refinement.
- [`TemporalNCG/Case1.lean`](TemporalNCG/Case1.lean): Cut-crossing reachability lemma, unified global hub deviation lower bound (`global_hub_card_le_ge2`), singleton-terminal base case $|T| = 1$, and Case 1 (connected single layer).
- [`TemporalNCG/Case2.lean`](TemporalNCG/Case2.lean): Klein-4 symmetries and all five Case 2 constructions (Subcases 2a-i, 2a-ii, 2b-i, 2b-ii-1, 2b-ii-2).
- [`TemporalNCG/Case3.lean`](TemporalNCG/Case3.lean): All three Case 3 constructions (Subcases 3a, 3b, 3c, including the split-timestamp component-counting global bound for $b^*$) and assembly of `exists_ne_lifetime_three_proof`.
- [`TemporalNCG/Extra.lean`](TemporalNCG/Extra.lean): Proofs of the Price of Stability bound (Theorem 4), the monochromatic spanning-tree bridge argument (Theorem 5), and the inductive walk-invariant proof of non-terminal elimination (Theorem 6).
- [`PAPER.md`](PAPER.md): Self-contained mathematical write-up suitable for arXiv.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml): Palomar Registry verification and provenance metadata.

## Modeling Choices, Scope & Open Questions

- **Multi-label completeness:** Host graphs are modeled via `labels : Sym2 V -> Finset Nat` with nonempty positive timestamp sets, strictly generalizing simple complete temporal graphs.
- **Infinite-penalty vs. finite-penalty cost:** `IsLocalNE` and `IsGlobalNE` capture the standard infinite-unreachability penalty regime; Theorems 7–8 explicitly establish equivalence to the finite numerical penalty cost $|S_u| + C \cdot |T \setminus R_{G(\mathbf{s})}(u)|$ whenever $C > |S_u|$.
- **Exact arithmetic for Price of Stability:** Theorem 4 states $\mathrm{SC}(\mathbf{s}) < 2|E|$ and $\mathrm{SC}(\mathbf{s}) \le |E| + |T| - 1$ over `Nat` to avoid coercion overhead while preserving exactness.
- **What remains open:** Existence of Pure NE for lifetime $\lambda^{\max} \ge 4$ with $|T| \ge 3$ terminals remains open.

## Verification

Build the full project with Lean `v4.35.0`:

```bash
lake exe cache get
lake build
```

Verify all eight theorems against `Challenge.lean` using Lean 4.35's built-in Comparator across all six independent kernels (Lean default, Lean paranoid, `lean4lean`, `nanoda`, `con-leche`, `con-ron`):

```bash
lake comparator --config comparator.json --paranoid
```

Prior to Lean formalization, all Case 1/2/3 constructions were also independently cross-checked in Python with zero failures across all **10,935** simple lifetime-3 instances on $n = 4$ vertices (all $3^6 = 729$ labelings $\times$ all $15$ nonempty terminal sets $T$, local and global) and **2,550** forced multi-label Case 2/3 instances on $n \in \{5, 6, 7\}$.

## Authorship, AI Disclosure & License

- **Author & Maintainer:** Saurabh Kumar (`sorukumar`).
- **AI Assistance:** Problem exploration, Python validation scripts, proof structuring, and Lean 4 formalization were carried out with assistance from Antigravity (Google DeepMind's agentic coding assistant) under human direction, with complete machine-checked verification across six independent Lean kernels.
- **License:** [Apache-2.0](LICENSE).
