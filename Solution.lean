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

public import TemporalNCG.Defs
import TemporalNCG.Basic
import TemporalNCG.Trichotomy
import TemporalNCG.Case3
import TemporalNCG.Extra

/-!
# Complete Machine-Checked Proofs for Lifetime-3 Temporal Network Creation Games

Exports all eight theorems from `Challenge.lean` with complete, sorry-free proofs
relying solely on standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace TemporalNCG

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
      (∀ u ∈ X, ∀ v ∈ Q21, labels s(u, v) = {3})) :=
  three_layer_trichotomy_proof labels hValid hLife

theorem exists_ne_lifetime_three {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V)
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3) (hT : T.Nonempty) :
    ∃ s : StrategyProfile V,
      IsLocalNE labels T s ∧
      IsGlobalNE labels T s ∧
      PairwiseDisjointStrategies s ∧
      (2 ≤ Fintype.card V → socialCost s ≤ Fintype.card V + T.card - 2) ∧
      (3 ≤ Fintype.card V → socialCost s ≤ 2 * Fintype.card V - 3) ∧
      (Fintype.card V ≤ 2 → socialCost s = Fintype.card V - 1) :=
  exists_ne_lifetime_three_proof labels T hValid hLife hT

theorem terminalSpanner_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) (E : Finset (TimeEdge V))
    (hT : T.Nonempty) (hSpan : IsTerminalSpanner T E) :
    Fintype.card V - 1 ≤ E.card :=
  terminalSpanner_card_ge_proof T E hT hSpan

theorem pos_bound_lifetime_three {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V)
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    (hT : T.Nonempty) (hn : 2 ≤ Fintype.card V) :
    ∃ s : StrategyProfile V,
      IsLocalNE labels T s ∧
      IsGlobalNE labels T s ∧
      ∀ E : Finset (TimeEdge V), IsTerminalSpanner T E →
        socialCost s < 2 * E.card ∧ socialCost s ≤ E.card + T.card - 1 :=
  pos_bound_lifetime_three_proof labels T hValid hLife hT hn

theorem spanning_tree_iff_layer_connected {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (labels : Sym2 V → Finset ℕ) (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3) :
    (∃ E : Finset (TimeEdge V),
      IsGlobalStrategy labels E ∧
      IsTerminalSpanner Finset.univ E ∧
      E.card ≤ Fintype.card V - 1) ↔
    ((layerGraph labels 1).Connected ∨
     (layerGraph labels 2).Connected ∨
     (layerGraph labels 3).Connected) :=
  spanning_tree_iff_layer_connected_proof labels hValid hLife

theorem min_edge_nonterminal_elimination {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (v w : V) (tStar : ℕ)
    (hValid : IsValidHost labels) (hSimple : IsSimpleHost labels)
    (hT : T.Nonempty) (hv : v ∉ T) (hvw : v ≠ w)
    (htMem : tStar ∈ labels s(v, w))
    (htMin : ∀ e : Sym2 V, ¬ e.IsDiag → e ≠ s(v, w) → ∀ t ∈ labels e, tStar < t)
    (s' : StrategyProfile {x : V // x ≠ v})
    (hNE' : IsLocalNE (restrictLabels labels v) (restrictTerminals T v) s') :
    IsLocalNE labels T (liftStrategy v w tStar s') :=
  min_edge_nonterminal_elimination_proof labels T v w tStar hValid hSimple hT hv hvw htMem htMin s' hNE'

theorem isLocalNE_minimizes_agentCost {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) (C : ℕ)
    (hNE : IsLocalNE labels T s) (u : V) (hC : (s u).card < C)
    (S' : Finset (TimeEdge V)) (hS' : IsLocalStrategy labels u S') :
    agentCost T C s u ≤ agentCost T C (Function.update s u S') u :=
  isLocalNE_minimizes_agentCost_proof hNE u hC S' hS'

theorem isGlobalNE_minimizes_agentCost {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) (C : ℕ)
    (hNE : IsGlobalNE labels T s) (u : V) (hC : (s u).card < C)
    (S' : Finset (TimeEdge V)) (hS' : IsGlobalStrategy labels S') :
    agentCost T C s u ≤ agentCost T C (Function.update s u S') u :=
  isGlobalNE_minimizes_agentCost_proof hNE u hC S' hS'

end TemporalNCG
