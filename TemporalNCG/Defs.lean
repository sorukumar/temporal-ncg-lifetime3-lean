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
# Core definitions for `TemporalNCG`

These definitions match `Challenge.lean` verbatim so `Solution.lean` can export
all theorems definitionally identically without importing `Challenge.lean`.
-/

@[expose] public section

namespace TemporalNCG

abbrev TimeEdge (V : Type*) := Sym2 V × ℕ

abbrev StrategyProfile (V : Type*) := V → Finset (TimeEdge V)

def IsValidHost {V : Type*} (labels : Sym2 V → Finset ℕ) : Prop :=
  (∀ e : Sym2 V, ¬ e.IsDiag → (labels e).Nonempty) ∧
  (∀ e : Sym2 V, ∀ t ∈ labels e, 1 ≤ t)

def LifetimeLe {V : Type*} (labels : Sym2 V → Finset ℕ) (L : ℕ) : Prop :=
  ∀ e : Sym2 V, ¬ e.IsDiag → ∀ t ∈ labels e, t ≤ L

def IsSimpleHost {V : Type*} (labels : Sym2 V → Finset ℕ) : Prop :=
  ∀ e : Sym2 V, ¬ e.IsDiag → (labels e).card = 1

def IsTimeEdge {V : Type*} (labels : Sym2 V → Finset ℕ) (te : TimeEdge V) : Prop :=
  ¬ te.1.IsDiag ∧ te.2 ∈ labels te.1

def IsGlobalStrategy {V : Type*} (labels : Sym2 V → Finset ℕ)
    (S : Finset (TimeEdge V)) : Prop :=
  ∀ te ∈ S, IsTimeEdge labels te

def IsLocalStrategy {V : Type*} (labels : Sym2 V → Finset ℕ) (u : V)
    (S : Finset (TimeEdge V)) : Prop :=
  IsGlobalStrategy labels S ∧ ∀ te ∈ S, u ∈ te.1

def createdEdges {V : Type*} [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) : Finset (TimeEdge V) :=
  Finset.univ.biUnion s

def socialCost {V : Type*} [Fintype V] (s : StrategyProfile V) : ℕ :=
  ∑ u : V, (s u).card

def PairwiseDisjointStrategies {V : Type*} [DecidableEq V] (s : StrategyProfile V) : Prop :=
  ∀ u v : V, u ≠ v → Disjoint (s u) (s v)

def TemporalStep {V : Type*} (E : Finset (TimeEdge V)) (p q : V × ℕ) : Prop :=
  p.2 ≤ q.2 ∧ (s(p.1, q.1), q.2) ∈ E

def ReachesFrom {V : Type*} (E : Finset (TimeEdge V)) (t₀ : ℕ) (u v : V) : Prop :=
  ∃ t₁ : ℕ, Relation.ReflTransGen (TemporalStep E) (u, t₀) (v, t₁)

def Reaches {V : Type*} (E : Finset (TimeEdge V)) (u v : V) : Prop :=
  ReachesFrom E 0 u v

def ReachesAllTerminals {V : Type*} (T : Finset V) (E : Finset (TimeEdge V)) (u : V) : Prop :=
  ∀ t ∈ T, Reaches E u t

def IsTerminalSpanner {V : Type*} (T : Finset V) (E : Finset (TimeEdge V)) : Prop :=
  ∀ u : V, ReachesAllTerminals T E u

def IsGlobalNE {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) : Prop :=
  (∀ u, IsGlobalStrategy labels (s u)) ∧
  IsTerminalSpanner T (createdEdges s) ∧
  ∀ (u : V) (S' : Finset (TimeEdge V)),
    IsGlobalStrategy labels S' →
    ReachesAllTerminals T (createdEdges (Function.update s u S')) u →
    (s u).card ≤ S'.card

def IsLocalNE {V : Type*} [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) : Prop :=
  (∀ u, IsLocalStrategy labels u (s u)) ∧
  IsTerminalSpanner T (createdEdges s) ∧
  ∀ (u : V) (S' : Finset (TimeEdge V)),
    IsLocalStrategy labels u S' →
    ReachesAllTerminals T (createdEdges (Function.update s u S')) u →
    (s u).card ≤ S'.card

noncomputable def agentCost {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset V) (C : ℕ) (s : StrategyProfile V) (u : V) : ℕ :=
  letI := Classical.decPred (fun t : V => ¬ Reaches (createdEdges s) u t)
  (s u).card + C * (T.filter (fun t => ¬ Reaches (createdEdges s) u t)).card

def layerGraph {V : Type*} (labels : Sym2 V → Finset ℕ) (c : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c ∈ labels s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def restrictLabels {V : Type*} (labels : Sym2 V → Finset ℕ) (v : V) :
    Sym2 {x : V // x ≠ v} → Finset ℕ :=
  fun e => labels (e.map Subtype.val)

def restrictTerminals {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (v : V) :
    Finset {x : V // x ≠ v} :=
  Finset.univ.filter (fun x => x.val ∈ T)

def liftStrategy {V : Type*} [DecidableEq V] (v w : V) (t : ℕ)
    (s' : StrategyProfile {x : V // x ≠ v}) : StrategyProfile V :=
  fun u =>
    if h : u = v then {(s(v, w), t)}
    else (s' ⟨u, h⟩).image (fun te => (te.1.map Subtype.val, te.2))

end TemporalNCG
