/-
Copyright 2026 Saurabh Kumar.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation

/-!
# Pure Nash Equilibrium Existence for Lifetime-3 Temporal Network Creation Games

States eight theorems on the $k$-terminal Temporal Network Creation Game (tNCG) in
both the local and global edge-buying models (Bilò et al., IJCAI 2023; AAMAS 2026,
arXiv:2411.03973), extending Pure NE existence from $\lambda^{\max} \le 2$ to
$\lambda^{\max} \le 3$ for all finite complete multi-label host graphs and all
nonempty terminal sets $T \subseteq V$:
1. `three_layer_trichotomy` — 3-layer multi-label structural trichotomy of $K_n$.
2. `exists_ne_lifetime_three` — simultaneous local & global Pure NE with tight cost bounds.
3. `terminalSpanner_card_ge` & `pos_bound_lifetime_three` — universal Price of Stability $< 2$.
4. `spanning_tree_iff_layer_connected` — sharp all-pairs spanning-tree characterization.
5. `min_edge_nonterminal_elimination` — non-terminal elimination for arbitrary lifetime.
6. `isLocalNE_minimizes_agentCost` & `isGlobalNE_minimizes_agentCost` — numerical cost bridge.
-/

@[expose] public section

namespace TemporalNCG

/-- An undirected time-edge: a pair of an unordered vertex pair and a timestamp. -/
abbrev TimeEdge (V : Type*) := Sym2 V × ℕ

/-- A strategy profile assigning each agent a finite set of purchased time-edges. -/
abbrev StrategyProfile (V : Type*) := V → Finset (TimeEdge V)

/-- A valid complete multi-label temporal host graph assigns every non-loop edge
a nonempty finite set of positive (`≥ 1`) timestamps. -/
def IsValidHost {V : Type*} (labels : Sym2 V → Finset ℕ) : Prop :=
  (∀ e : Sym2 V, ¬ e.IsDiag → (labels e).Nonempty) ∧
  (∀ e : Sym2 V, ∀ t ∈ labels e, 1 ≤ t)

/-- Every non-loop edge timestamp in the host graph is at most `L`. -/
def LifetimeLe {V : Type*} (labels : Sym2 V → Finset ℕ) (L : ℕ) : Prop :=
  ∀ e : Sym2 V, ¬ e.IsDiag → ∀ t ∈ labels e, t ≤ L

/-- A simple temporal host graph assigns exactly one timestamp to each non-loop edge. -/
def IsSimpleHost {V : Type*} (labels : Sym2 V → Finset ℕ) : Prop :=
  ∀ e : Sym2 V, ¬ e.IsDiag → (labels e).card = 1

/-- A time-edge `(e, t)` belongs to the host graph if `e` is non-loop and `t ∈ labels e`. -/
def IsTimeEdge {V : Type*} (labels : Sym2 V → Finset ℕ) (te : TimeEdge V) : Prop :=
  ¬ te.1.IsDiag ∧ te.2 ∈ labels te.1

/-- Valid strategy in the global edge-buying model. -/
def IsGlobalStrategy {V : Type*} (labels : Sym2 V → Finset ℕ)
    (S : Finset (TimeEdge V)) : Prop :=
  ∀ te ∈ S, IsTimeEdge labels te

/-- Valid strategy in the local edge-buying model: every purchased time-edge is incident to `u`. -/
def IsLocalStrategy {V : Type*} (labels : Sym2 V → Finset ℕ) (u : V)
    (S : Finset (TimeEdge V)) : Prop :=
  IsGlobalStrategy labels S ∧ ∀ te ∈ S, u ∈ te.1

/-- The set of all time-edges present in the created temporal graph `G(s)`. -/
def createdEdges {V : Type*} [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) : Finset (TimeEdge V) :=
  Finset.univ.biUnion s

/-- Total number of purchased time-edges across all agents. -/
def socialCost {V : Type*} [Fintype V] (s : StrategyProfile V) : ℕ :=
  ∑ u : V, (s u).card

/-- Strategies are pairwise disjoint across distinct agents. -/
def PairwiseDisjointStrategies {V : Type*} [DecidableEq V] (s : StrategyProfile V) : Prop :=
  ∀ u v : V, u ≠ v → Disjoint (s u) (s v)

/-- One step of a non-decreasing temporal walk in time-edge set `E`. -/
def TemporalStep {V : Type*} (E : Finset (TimeEdge V)) (p q : V × ℕ) : Prop :=
  p.2 ≤ q.2 ∧ (s(p.1, q.1), q.2) ∈ E

/-- `ReachesFrom E t₀ u v` holds iff `u` can reach `v` via a non-decreasing
temporal walk in `E` starting at time `≥ t₀`. -/
def ReachesFrom {V : Type*} (E : Finset (TimeEdge V)) (t₀ : ℕ) (u v : V) : Prop :=
  ∃ t₁ : ℕ, Relation.ReflTransGen (TemporalStep E) (u, t₀) (v, t₁)

/-- `Reaches E u v` holds iff `u` can reach `v` via a temporal path in `E`. -/
def Reaches {V : Type*} (E : Finset (TimeEdge V)) (u v : V) : Prop :=
  ReachesFrom E 0 u v

/-- Agent `u` reaches every terminal in `T` under time-edge set `E`. -/
def ReachesAllTerminals {V : Type*} (T : Finset V) (E : Finset (TimeEdge V)) (u : V) : Prop :=
  ∀ t ∈ T, Reaches E u t

/-- `E` is a terminal spanner for terminal set `T`. -/
def IsTerminalSpanner {V : Type*} (T : Finset V) (E : Finset (TimeEdge V)) : Prop :=
  ∀ u : V, ReachesAllTerminals T E u

/-- Pure Nash Equilibrium in the global edge-buying `k`-terminal tNCG. -/
def IsGlobalNE {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) : Prop :=
  (∀ u, IsGlobalStrategy labels (s u)) ∧
  IsTerminalSpanner T (createdEdges s) ∧
  ∀ (u : V) (S' : Finset (TimeEdge V)),
    IsGlobalStrategy labels S' →
    ReachesAllTerminals T (createdEdges (Function.update s u S')) u →
    (s u).card ≤ S'.card

/-- Pure Nash Equilibrium in the local edge-buying `k`-terminal tNCG. -/
def IsLocalNE {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) : Prop :=
  (∀ u, IsLocalStrategy labels u (s u)) ∧
  IsTerminalSpanner T (createdEdges s) ∧
  ∀ (u : V) (S' : Finset (TimeEdge V)),
    IsLocalStrategy labels u S' →
    ReachesAllTerminals T (createdEdges (Function.update s u S')) u →
    (s u).card ≤ S'.card

/-- Explicit numerical agent cost `|S_u| + C · |T \ R_{G(s)}(u)|`. -/
noncomputable def agentCost {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) (C : ℕ) (s : StrategyProfile V) (u : V) : ℕ :=
  letI := Classical.decPred (fun t : V => ¬ Reaches (createdEdges s) u t)
  (s u).card + C * (T.filter (fun t => ¬ Reaches (createdEdges s) u t)).card

/-- The undirected subgraph formed by edges available at timestamp `c`. -/
def layerGraph {V : Type*} (labels : Sym2 V → Finset ℕ) (c : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c ∈ labels s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Restriction of a host labeling to the subtype `{x : V // x ≠ v}`. -/
def restrictLabels {V : Type*} (labels : Sym2 V → Finset ℕ) (v : V) :
    Sym2 {x : V // x ≠ v} → Finset ℕ :=
  fun e => labels (e.map Subtype.val)

/-- Restriction of a terminal set to `{x : V // x ≠ v}`. -/
def restrictTerminals {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (v : V) :
    Finset {x : V // x ≠ v} :=
  Finset.univ.filter (fun x => x.val ∈ T)

/-- Lift a strategy profile on `{x : V // x ≠ v}` to `V`, assigning `v` the single
time-edge `(s(v, w), t)`. -/
def liftStrategy {V : Type*} [DecidableEq V] (v w : V) (t : ℕ)
    (s' : StrategyProfile {x : V // x ≠ v}) : StrategyProfile V :=
  fun u =>
    if h : u = v then {(s(v, w), t)}
    else (s' ⟨u, h⟩).image (fun te => (te.1.map Subtype.val, te.2))

/-- **Theorem 1 (3-Layer Trichotomy of $K_n$):**
For every valid complete multi-label host graph with lifetime $\le 3$ on a nonempty
finite vertex set `V`, either some single layer `c ∈ {1, 2, 3}` is connected, or
`V` admits a 4-quadrant blow-up of $K_4$'s 1-factorization, or `V` admits a
3-partite $(X, Q_{12}, Q_{21})$ plus $Y$ decomposition whose complement $V \setminus X$
is connected in layer $2$. -/
theorem three_layer_trichotomy {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (labels : Sym2 V → Finset ℕ) (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3) :
    ((layerGraph labels 1).Connected ∨
     (layerGraph labels 2).Connected ∨
     (layerGraph labels 3).Connected) ∨
    (∃ Q11 Q12 Q21 Q22 : Finset V,
      Q11.Nonempty ∧ Q12.Nonempty ∧ Q21.Nonempty ∧ Q22.Nonempty ∧
      (∀ v : V, (v ∈ Q11 ∧ v ∉ Q12 ∧ v ∉ Q21 ∧ v ∉ Q22) ∨
                (v ∉ Q11 ∧ v ∈ Q12 ∧ v ∉ Q21 ∧ v ∉ Q22) ∨
                (v ∉ Q11 ∧ v ∉ Q12 ∧ v ∈ Q21 ∧ v ∉ Q22) ∨
                (v ∉ Q11 ∧ v ∉ Q12 ∧ v ∉ Q21 ∧ v ∈ Q22)) ∧
      (∀ u ∈ Q11, ∀ v ∈ Q12, labels s(u, v) = {1}) ∧
      (∀ u ∈ Q21, ∀ v ∈ Q22, labels s(u, v) = {1}) ∧
      (∀ u ∈ Q11, ∀ v ∈ Q22, labels s(u, v) = {2}) ∧
      (∀ u ∈ Q12, ∀ v ∈ Q21, labels s(u, v) = {2}) ∧
      (∀ u ∈ Q11, ∀ v ∈ Q21, labels s(u, v) = {3}) ∧
      (∀ u ∈ Q12, ∀ v ∈ Q22, labels s(u, v) = {3})) ∨
    (∃ X Cbig Q12 Q21 : Finset V,
      X.Nonempty ∧ Q12.Nonempty ∧ Q21.Nonempty ∧
      Disjoint X Cbig ∧ X ∪ Cbig = Finset.univ ∧
      Q12 ⊆ Cbig ∧ Q21 ⊆ Cbig ∧ Disjoint Q12 Q21 ∧
      ((layerGraph labels 2).induce (Cbig : Set V)).Connected ∧
      (∀ u ∈ Q21, ∀ v ∉ Q21, 1 ∉ labels s(u, v)) ∧
      (∀ u ∈ X, ∀ v ∈ Q12, labels s(u, v) = {1}) ∧
      (∀ u ∈ Q12, ∀ v ∈ Q21, labels s(u, v) = {2}) ∧
      (∀ u ∈ X, ∀ v ∈ Q21, labels s(u, v) = {3})) := by
  sorry

/-- **Theorem 2 (Simultaneous Local and Global Pure NE Existence for Lifetime $\le 3$):**
Every finite complete multi-label temporal host graph with lifetime $\le 3$ and any
nonempty terminal set `T` admits a local strategy profile `s` that is simultaneously
a Pure NE in both the local and global settings, with pairwise disjoint strategies
and tight social cost bounds. -/
theorem exists_ne_lifetime_three {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V)
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3) (hT : T.Nonempty) :
    ∃ s : StrategyProfile V,
      IsLocalNE labels T s ∧
      IsGlobalNE labels T s ∧
      PairwiseDisjointStrategies s ∧
      (2 ≤ Fintype.card V → socialCost s ≤ Fintype.card V + T.card - 2) ∧
      (3 ≤ Fintype.card V → socialCost s ≤ 2 * Fintype.card V - 3) ∧
      (Fintype.card V ≤ 2 → socialCost s = Fintype.card V - 1) := by
  sorry

/-- **Theorem 3 (Spanner Edge Lower Bound):**
Every terminal spanner for a nonempty terminal set `T` uses at least `|V| - 1` time-edges. -/
theorem terminalSpanner_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) (E : Finset (TimeEdge V))
    (hT : T.Nonempty) (hSpan : IsTerminalSpanner T E) :
    Fintype.card V - 1 ≤ E.card := by
  sorry

/-- **Theorem 4 (Universal Price of Stability Bound $< 2$ for Lifetime $\le 3$):**
For every finite complete multi-label host graph with lifetime $\le 3$, `|V| ≥ 2`,
and nonempty `T`, there exists a simultaneous local and global Pure NE `s` whose
social cost is strictly less than twice the size of every terminal spanner `E`. -/
theorem pos_bound_lifetime_three {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V)
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    (hT : T.Nonempty) (hn : 2 ≤ Fintype.card V) :
    ∃ s : StrategyProfile V,
      IsLocalNE labels T s ∧
      IsGlobalNE labels T s ∧
      ∀ E : Finset (TimeEdge V), IsTerminalSpanner T E →
        socialCost s < 2 * E.card ∧ socialCost s ≤ E.card + T.card - 1 := by
  sorry

/-- **Theorem 5 (Sharp Spanning-Tree Characterization for All-Pairs Lifetime $\le 3$):**
When `T = Finset.univ` and lifetime $\le 3$, a spanning-tree temporal spanner
(size `≤ |V| - 1`) exists if and only if some single time-layer `c ∈ {1, 2, 3}`
is connected on `V`. -/
theorem spanning_tree_iff_layer_connected {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (labels : Sym2 V → Finset ℕ) (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3) :
    (∃ E : Finset (TimeEdge V),
      IsGlobalStrategy labels E ∧
      IsTerminalSpanner Finset.univ E ∧
      E.card ≤ Fintype.card V - 1) ↔
    ((layerGraph labels 1).Connected ∨
     (layerGraph labels 2).Connected ∨
     (layerGraph labels 3).Connected) := by
  sorry

/-- **Theorem 6 (Minimum-Edge Non-Terminal Elimination for Arbitrary Lifetime):**
For arbitrary lifetime, if `H` is a simple host graph with a unique strict
minimum-label edge `(s(v, w), t*)` where `v ∉ T`, then any local Pure NE on
`V \ {v}` lifts to a local Pure NE on `V` via `S_v = {(s(v, w), t*)}`. -/
theorem min_edge_nonterminal_elimination {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (v w : V) (tStar : ℕ)
    (hValid : IsValidHost labels) (hSimple : IsSimpleHost labels)
    (hT : T.Nonempty) (hv : v ∉ T) (hvw : v ≠ w)
    (htMem : tStar ∈ labels s(v, w))
    (htMin : ∀ e : Sym2 V, ¬ e.IsDiag → e ≠ s(v, w) → ∀ t ∈ labels e, tStar < t)
    (s' : StrategyProfile {x : V // x ≠ v})
    (hNE' : IsLocalNE (restrictLabels labels v) (restrictTerminals T v) s') :
    IsLocalNE labels T (liftStrategy v w tStar s') := by
  sorry

/-- **Theorem 7 (Local NE Minimizes Numerical Agent Cost):**
If `s` is a local Pure NE and `C > (s u).card`, then `s` minimizes `agentCost T C`
for agent `u` over all local strategies `S'` (including those that drop terminals). -/
theorem isLocalNE_minimizes_agentCost {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) (C : ℕ)
    (hNE : IsLocalNE labels T s) (u : V) (hC : (s u).card < C)
    (S' : Finset (TimeEdge V)) (hS' : IsLocalStrategy labels u S') :
    agentCost T C s u ≤ agentCost T C (Function.update s u S') u := by
  sorry

/-- **Theorem 8 (Global NE Minimizes Numerical Agent Cost):**
If `s` is a global Pure NE and `C > (s u).card`, then `s` minimizes `agentCost T C`
for agent `u` over all global strategies `S'` (including those that drop terminals). -/
theorem isGlobalNE_minimizes_agentCost {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) (C : ℕ)
    (hNE : IsGlobalNE labels T s) (u : V) (hC : (s u).card < C)
    (S' : Finset (TimeEdge V)) (hS' : IsGlobalStrategy labels S') :
    agentCost T C s u ≤ agentCost T C (Function.update s u S') u := by
  sorry

end TemporalNCG
