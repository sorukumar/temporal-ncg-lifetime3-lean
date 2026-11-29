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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic
public import TemporalNCG.Defs

/-!
# Core Lemmas for Temporal Network Creation Games

Provides:
1. Basic monotonicity, transitivity, and barrier lemmas for temporal reachability.
2. Equivalence bridge between `IsLocalNE` / `IsGlobalNE` and numerical `agentCost`.
3. Undirected connected-component counting (`card_ge_of_merging_to_base`) and the
   terminal spanner edge lower bound (`terminalSpanner_card_ge_proof`).
4. Rooted spanning-tree parent construction (`exists_rooted_parent`) on any
   connected induced subgraph of a single time-layer `layerGraph labels c`.
-/

@[expose] public section

namespace TemporalNCG

variable {V : Type*}

/-! ## 1. Temporal Reachability Basics -/

lemma reachesFrom_refl (E : Finset (TimeEdge V)) (t : ℕ) (u : V) :
    ReachesFrom E t u u :=
  ⟨t, .refl⟩

lemma reaches_refl (E : Finset (TimeEdge V)) (u : V) : Reaches E u u :=
  reachesFrom_refl E 0 u

lemma temporalStep_mono_edges {E₁ E₂ : Finset (TimeEdge V)} (h : E₁ ⊆ E₂)
    {p q : V × ℕ} (hs : TemporalStep E₁ p q) : TemporalStep E₂ p q :=
  ⟨hs.1, h hs.2⟩

lemma rtc_temporalStep_mono_edges {E₁ E₂ : Finset (TimeEdge V)} (h : E₁ ⊆ E₂)
    {p q : V × ℕ} (hp : Relation.ReflTransGen (TemporalStep E₁) p q) :
    Relation.ReflTransGen (TemporalStep E₂) p q :=
  Relation.ReflTransGen.mono (fun _ _ hs => temporalStep_mono_edges h hs) _ _ hp

lemma reachesFrom_mono_edges {E₁ E₂ : Finset (TimeEdge V)} (h : E₁ ⊆ E₂)
    {t : ℕ} {u v : V} (hr : ReachesFrom E₁ t u v) : ReachesFrom E₂ t u v :=
  let ⟨t₁, hp⟩ := hr
  ⟨t₁, rtc_temporalStep_mono_edges h hp⟩

lemma reaches_mono_edges {E₁ E₂ : Finset (TimeEdge V)} (h : E₁ ⊆ E₂)
    {u v : V} (hr : Reaches E₁ u v) : Reaches E₂ u v :=
  reachesFrom_mono_edges h hr

lemma rtc_temporalStep_time_le {E : Finset (TimeEdge V)} {p q : V × ℕ}
    (hp : Relation.ReflTransGen (TemporalStep E) p q) : p.2 ≤ q.2 := by
  induction hp with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans ih hs.1

lemma rtc_temporalStep_mono_start {E : Finset (TimeEdge V)} {u v : V} {t₀ t₀' t₁ : ℕ}
    (hle : t₀' ≤ t₀) (hp : Relation.ReflTransGen (TemporalStep E) (u, t₀) (v, t₁)) :
    ∃ t₁' : ℕ, Relation.ReflTransGen (TemporalStep E) (u, t₀') (v, t₁') := by
  cases hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨t₀', .refl⟩
  | head hs hrest => exact ⟨t₁, .head ⟨le_trans hle hs.1, hs.2⟩ hrest⟩

lemma reachesFrom_mono_time {E : Finset (TimeEdge V)} {u v : V} {t₀ t₀' : ℕ}
    (hle : t₀' ≤ t₀) (hr : ReachesFrom E t₀ u v) : ReachesFrom E t₀' u v :=
  let ⟨_, hp⟩ := hr
  rtc_temporalStep_mono_start hle hp

lemma reaches_of_reachesFrom {E : Finset (TimeEdge V)} {t : ℕ} {u v : V}
    (hr : ReachesFrom E t u v) : Reaches E u v :=
  reachesFrom_mono_time (Nat.zero_le t) hr

lemma reachesFrom_step {E : Finset (TimeEdge V)} {t t' : ℕ} {u v w : V}
    (ht : t ≤ t') (he : (s(u, v), t') ∈ E) (hr : ReachesFrom E t' v w) :
    ReachesFrom E t u w :=
  let ⟨t₁, hp⟩ := hr
  ⟨t₁, .head ⟨ht, he⟩ hp⟩

lemma reachesFrom_edge {E : Finset (TimeEdge V)} {t t' : ℕ} {u v : V}
    (ht : t ≤ t') (he : (s(u, v), t') ∈ E) : ReachesFrom E t u v :=
  reachesFrom_step ht he (reachesFrom_refl E t' v)

lemma reaches_edge {E : Finset (TimeEdge V)} {t : ℕ} {u v : V}
    (he : (s(u, v), t) ∈ E) : Reaches E u v :=
  reachesFrom_edge (Nat.zero_le t) he

lemma reaches_step {E : Finset (TimeEdge V)} {t : ℕ} {u v w : V}
    (he : (s(u, v), t) ∈ E) (hr : ReachesFrom E t v w) : Reaches E u w :=
  reachesFrom_step (Nat.zero_le t) he hr

lemma reachesFrom_same_time_trans {E : Finset (TimeEdge V)} {t : ℕ} {u v w : V}
    (h1 : Relation.ReflTransGen (TemporalStep E) (u, t) (v, t))
    (h2 : ReachesFrom E t v w) : ReachesFrom E t u w :=
  let ⟨t₁, hp2⟩ := h2
  ⟨t₁, h1.trans hp2⟩

lemma reachesFrom_const_time_of_path {E : Finset (TimeEdge V)} {c : ℕ} {u v : V}
    (h : Relation.ReflTransGen (fun a b => (s(a, b), c) ∈ E) u v) :
    Relation.ReflTransGen (TemporalStep E) (u, c) (v, c) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨le_rfl, hstep⟩

lemma reachesFrom_const_time_iff {E : Finset (TimeEdge V)} {c : ℕ} {u v : V}
    (h : Relation.ReflTransGen (fun a b => (s(a, b), c) ∈ E) u v) :
    ReachesFrom E c u v :=
  ⟨c, reachesFrom_const_time_of_path h⟩

lemma not_reaches_of_closed_time {E : Finset (TimeEdge V)} {S : Set (V × ℕ)} {u v : V}
    (hu : (u, 0) ∈ S)
    (hv : ∀ t, (v, t) ∉ S)
    (hclosed : ∀ p q, p ∈ S → TemporalStep E p q → q ∈ S) :
    ¬ Reaches E u v := by
  rintro ⟨t₁, hp⟩
  have hgen : ∀ p q, Relation.ReflTransGen (TemporalStep E) p q → p ∈ S → q ∈ S := by
    intro p q h hpS
    induction h with
    | refl => exact hpS
    | tail _ hs ih => exact hclosed _ _ ih hs
  exact hv t₁ (hgen (u, 0) (v, t₁) hp hu)

lemma not_reaches_of_closed {E : Finset (TimeEdge V)} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∉ S)
    (hclosed : ∀ a b t, a ∈ S → (s(a, b), t) ∈ E → b ∈ S) :
    ¬ Reaches E u v :=
  not_reaches_of_closed_time (S := {p : V × ℕ | p.1 ∈ S}) hu (fun _ => hv)
    (fun _ _ hp hs => hclosed _ _ _ hp hs.2)

/-! ## 2. Created Edges, Strategy Updates, and Cost Bridge -/

lemma mem_createdEdges_iff [Fintype V] [DecidableEq V] {s : StrategyProfile V} {te : TimeEdge V} :
    te ∈ createdEdges s ↔ ∃ u : V, te ∈ s u := by
  simp [createdEdges]

lemma createdEdges_update_eq [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) (u : V) (S' : Finset (TimeEdge V)) :
    createdEdges (Function.update s u S') =
      S' ∪ (Finset.univ.erase u).biUnion s := by
  ext te
  simp only [createdEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro ⟨a, ha⟩
    by_cases hau : a = u
    · subst hau; left; simpa using ha
    · right; exact ⟨a, ⟨hau, trivial⟩, by simpa [Function.update_of_ne hau] using ha⟩
  · rintro (h | ⟨a, ⟨hau, _⟩, ha⟩)
    · exact ⟨u, by simpa using h⟩
    · exact ⟨a, by simpa [Function.update_of_ne hau] using ha⟩

lemma createdEdges_update_empty [Fintype V] [DecidableEq V] (s : StrategyProfile V) (u : V) :
    createdEdges (Function.update s u ∅) = (Finset.univ.erase u).biUnion s := by
  rw [createdEdges_update_eq, Finset.empty_union]

lemma mem_createdEdges_update_empty_iff [Fintype V] [DecidableEq V]
    {s : StrategyProfile V} {u : V} {te : TimeEdge V} :
    te ∈ createdEdges (Function.update s u ∅) ↔ ∃ a : V, a ≠ u ∧ te ∈ s a := by
  rw [createdEdges_update_empty]
  simp

lemma subset_createdEdges [Fintype V] [DecidableEq V] (s : StrategyProfile V) (u : V) :
    s u ⊆ createdEdges s :=
  fun _ hte => mem_createdEdges_iff.mpr ⟨u, hte⟩

lemma isLocalNE_of_isGlobalNE [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T : Finset V} {s : StrategyProfile V}
    (hloc : ∀ u, IsLocalStrategy labels u (s u))
    (hglob : IsGlobalNE labels T s) :
    IsLocalNE labels T s :=
  ⟨hloc, hglob.2.1, fun u S' hS' hreach => hglob.2.2 u S' hS'.1 hreach⟩

/-- If agent `u` buys at most 1 edge and cannot reach all terminals with `S' = ∅`,
then `u` has no strictly cheaper global (or local) deviation. -/
lemma ne_card_le_one [Fintype V] [DecidableEq V]
    {T : Finset V} {s : StrategyProfile V} {u : V}
    (hcard : (s u).card ≤ 1)
    (hno0 : ¬ ReachesAllTerminals T (createdEdges (Function.update s u ∅)) u)
    {S' : Finset (TimeEdge V)}
    (hreach : ReachesAllTerminals T (createdEdges (Function.update s u S')) u) :
    (s u).card ≤ S'.card := by
  by_cases hS' : S' = ∅
  · subst hS'; exact absurd hreach hno0
  · have hpos : 1 ≤ S'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS')
    exact le_trans hcard hpos

lemma isLocalNE_minimizes_agentCost_proof [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T : Finset V} {s : StrategyProfile V} {C : ℕ}
    (hNE : IsLocalNE labels T s) (u : V) (hC : (s u).card < C)
    (S' : Finset (TimeEdge V)) (hS' : IsLocalStrategy labels u S') :
    agentCost T C s u ≤ agentCost T C (Function.update s u S') u := by
  unfold agentCost
  have hzero : (@Finset.filter V (fun t => ¬ Reaches (createdEdges s) u t)
      (Classical.decPred _) T).card = 0 := by
    let _ := Classical.decPred (fun t : V => ¬ Reaches (createdEdges s) u t)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht
    exact not_not.mpr (hNE.2.1 u t ht)
  rw [hzero, mul_zero, add_zero]
  by_cases hreach : ReachesAllTerminals T (createdEdges (Function.update s u S')) u
  · have hle := hNE.2.2 u S' hS' hreach
    have heq : Function.update s u S' u = S' := Function.update_self u S' s
    rw [heq]
    exact le_trans hle (Nat.le_add_right _ _)
  · simp only [ReachesAllTerminals, not_forall] at hreach
    rcases hreach with ⟨t, ht, hnr⟩
    have hpos : 1 ≤ (@Finset.filter V
        (fun x => ¬ Reaches (createdEdges (Function.update s u S')) u x)
        (Classical.decPred _) T).card := by
      let _ := Classical.decPred (fun x : V => ¬ Reaches (createdEdges (Function.update s u S')) u x)
      exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hnr⟩⟩
    calc (s u).card ≤ C := le_of_lt hC
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (@Finset.filter V
          (fun x => ¬ Reaches (createdEdges (Function.update s u S')) u x)
          (Classical.decPred _) T).card :=
          Nat.mul_le_mul_left C hpos
      _ ≤ (Function.update s u S' u).card +
          C * (@Finset.filter V
            (fun x => ¬ Reaches (createdEdges (Function.update s u S')) u x)
            (Classical.decPred _) T).card :=
          Nat.le_add_left _ _

lemma isGlobalNE_minimizes_agentCost_proof [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T : Finset V} {s : StrategyProfile V} {C : ℕ}
    (hNE : IsGlobalNE labels T s) (u : V) (hC : (s u).card < C)
    (S' : Finset (TimeEdge V)) (hS' : IsGlobalStrategy labels S') :
    agentCost T C s u ≤ agentCost T C (Function.update s u S') u := by
  unfold agentCost
  have hzero : (@Finset.filter V (fun t => ¬ Reaches (createdEdges s) u t)
      (Classical.decPred _) T).card = 0 := by
    let _ := Classical.decPred (fun t : V => ¬ Reaches (createdEdges s) u t)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht
    exact not_not.mpr (hNE.2.1 u t ht)
  rw [hzero, mul_zero, add_zero]
  by_cases hreach : ReachesAllTerminals T (createdEdges (Function.update s u S')) u
  · have hle := hNE.2.2 u S' hS' hreach
    have heq : Function.update s u S' u = S' := Function.update_self u S' s
    rw [heq]
    exact le_trans hle (Nat.le_add_right _ _)
  · simp only [ReachesAllTerminals, not_forall] at hreach
    rcases hreach with ⟨t, ht, hnr⟩
    have hpos : 1 ≤ (@Finset.filter V
        (fun x => ¬ Reaches (createdEdges (Function.update s u S')) u x)
        (Classical.decPred _) T).card := by
      let _ := Classical.decPred (fun x : V => ¬ Reaches (createdEdges (Function.update s u S')) u x)
      exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hnr⟩⟩
    calc (s u).card ≤ C := le_of_lt hC
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (@Finset.filter V
          (fun x => ¬ Reaches (createdEdges (Function.update s u S')) u x)
          (Classical.decPred _) T).card :=
          Nat.mul_le_mul_left C hpos
      _ ≤ (Function.update s u S' u).card +
          C * (@Finset.filter V
            (fun x => ¬ Reaches (createdEdges (Function.update s u S')) u x)
            (Classical.decPred _) T).card :=
          Nat.le_add_left _ _

/-! ## 3. Undirected Connected-Component Counting -/

/-- Undirected reachability relation generated by a finite set of `Sym2 V` edges. -/
def UReach (F : Finset (Sym2 V)) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => s(a, b) ∈ F)

lemma uReach_refl (F : Finset (Sym2 V)) (u : V) : UReach F u u := .refl

lemma uReach_trans {F : Finset (Sym2 V)} {u v w : V}
    (h1 : UReach F u v) (h2 : UReach F v w) : UReach F u w := h1.trans h2

lemma uReach_symm {F : Finset (Sym2 V)} {u v : V} (h : UReach F u v) : UReach F v u := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hstep ih =>
    have hstep' : s(c, b) ∈ F := by rwa [Sym2.eq_swap]
    exact Relation.ReflTransGen.head hstep' ih

lemma uReach_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) {u v : V}
    (hr : UReach F₁ u v) : UReach F₂ u v :=
  Relation.ReflTransGen.mono (fun _ _ he => h he) _ _ hr

lemma uReach_of_reaches [DecidableEq V] {E : Finset (TimeEdge V)} {u v : V}
    (hr : Reaches E u v) : UReach (E.image Prod.fst) u v := by
  rcases hr with ⟨t₁, hp⟩
  have hgen : ∀ p q : V × ℕ, Relation.ReflTransGen (TemporalStep E) p q →
      UReach (E.image Prod.fst) p.1 q.1 := by
    intro p q h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (Finset.mem_image.mpr ⟨(_, _), hs.2, rfl⟩)
  exact hgen (u, 0) (v, t₁) hp

lemma uReach_of_reachesFrom_filter [DecidableEq V] {E : Finset (TimeEdge V)} {t₀ : ℕ} {u v : V}
    (hr : ReachesFrom E t₀ u v) :
    UReach ((E.filter (fun te => t₀ ≤ te.2)).image Prod.fst) u v := by
  rcases hr with ⟨t₁, hp⟩
  have hgen : ∀ p q : V × ℕ, Relation.ReflTransGen (TemporalStep E) p q → t₀ ≤ p.2 →
      UReach ((E.filter (fun te => t₀ ≤ te.2)).image Prod.fst) p.1 q.1 := by
    intro p q h hpt
    induction h with
    | refl => exact .refl
    | tail hprev hs ih =>
      have ht : t₀ ≤ _ := le_trans hpt (le_trans (rtc_temporalStep_time_le hprev) hs.1)
      exact ih.tail (Finset.mem_image.mpr ⟨(_, _), Finset.mem_filter.mpr ⟨hs.2, ht⟩, rfl⟩)
  exact hgen (u, t₀) (v, t₁) hp le_rfl

/-- Connected component of `u` in `F`. -/
noncomputable def uComp [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (u : V) : Finset V :=
  letI := Classical.decPred (UReach F u)
  Finset.univ.filter (UReach F u)

lemma mem_uComp [Fintype V] [DecidableEq V] {F : Finset (Sym2 V)} {u v : V} :
    v ∈ uComp F u ↔ UReach F u v := by
  simp [uComp]

lemma uComp_eq_iff [Fintype V] [DecidableEq V] {F : Finset (Sym2 V)} {u v : V} :
    uComp F u = uComp F v ↔ UReach F u v := by
  constructor
  · intro h
    have : v ∈ uComp F u := by rw [h]; exact mem_uComp.mpr (uReach_refl F v)
    exact mem_uComp.mp this
  · intro h
    ext w
    simp only [mem_uComp]
    exact ⟨fun huw => uReach_trans (uReach_symm h) huw, fun hvw => uReach_trans h hvw⟩

/-- Set of connected components of `F`. -/
noncomputable def uComps [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) : Finset (Finset V) :=
  Finset.univ.image (uComp F)

lemma uComp_mem_uComps [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (u : V) :
    uComp F u ∈ uComps F :=
  Finset.mem_image_of_mem _ (Finset.mem_univ u)

/-- Adding one edge `e` to `F` decreases the number of connected components by at most 1. -/
lemma uComps_insert_le [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (e : Sym2 V) :
    (uComps F).card ≤ (uComps (insert e F)).card + 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    let F' := insert s(a, b) F
    have h_ab : ∀ u : V, UReach F' u a → UReach F u a ∨ UReach F u b := by
      intro u hua
      induction hua using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl .refl
      | @head x y hstep _ ih =>
        rcases Finset.mem_insert.mp hstep with heq | hF
        · have hx : x = a ∨ x = b := by
            have : x ∈ s(a, b) := heq ▸ Sym2.mem_mk_left x y
            simpa using this
          rcases hx with rfl | rfl
          · exact Or.inl .refl
          · exact Or.inr .refl
        · rcases ih with hya | hyb
          · exact Or.inl (.head hF hya)
          · exact Or.inr (.head hF hyb)
    have h_eq : ∀ u : V, ¬ UReach F' u a → uComp F' u = uComp F u := by
      intro u hna
      ext w
      simp only [mem_uComp]
      constructor
      · intro huw
        induction huw with
        | refl => exact .refl
        | @tail y z hprev hstep ih =>
          rcases Finset.mem_insert.mp hstep with heq | hF
          · exfalso
            have hy : y = a ∨ y = b := by
              have : y ∈ s(a, b) := heq ▸ Sym2.mem_mk_left y z
              simpa using this
            rcases hy with rfl | rfl
            · exact hna hprev
            · exact hna (hprev.tail (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _))
          · exact ih.tail hF
      · exact uReach_mono (Finset.subset_insert _ _)
    have hsub : ((uComps F).erase (uComp F a)).erase (uComp F b) ⊆
        (uComps F').erase (uComp F' a) := by
      intro C hC
      rw [Finset.mem_erase, Finset.mem_erase] at hC
      rcases hC with ⟨hCb, hCa, hCF⟩
      rcases Finset.mem_image.mp hCF with ⟨u, _, rfl⟩
      have hna : ¬ UReach F' u a := by
        intro hua
        rcases h_ab u hua with h | h
        · exact hCa (uComp_eq_iff.mpr h)
        · exact hCb (uComp_eq_iff.mpr h)
      rw [Finset.mem_erase, ← h_eq u hna]
      refine ⟨?_, uComp_mem_uComps F' u⟩
      intro heq
      exact hna (uComp_eq_iff.mp heq)
    have hle := Finset.card_le_card hsub
    have h1 : (uComps F).card - 2 ≤ (((uComps F).erase (uComp F a)).erase (uComp F b)).card := by
      have ha : (uComps F).card - 1 ≤ ((uComps F).erase (uComp F a)).card :=
        Nat.sub_le_of_le_add (by
          have := Finset.card_erase_add_one (uComp_mem_uComps F a)
          omega)
      have hb := Finset.pred_card_le_card_erase (s := (uComps F).erase (uComp F a)) (a := uComp F b)
      omega
    have h2 : ((uComps F').erase (uComp F' a)).card + 1 = (uComps F').card :=
      Finset.card_erase_add_one (uComp_mem_uComps F' a)
    change (uComps F).card ≤ (uComps F').card + 1
    omega

lemma uComps_union_le [Fintype V] [DecidableEq V] (F₀ F₁ : Finset (Sym2 V)) :
    (uComps F₀).card ≤ (uComps (F₀ ∪ F₁)).card + F₁.card := by
  induction F₁ using Finset.induction with
  | empty => simp
  | @insert e s he ih =>
    have h1 : F₀ ∪ insert e s = insert e (F₀ ∪ s) := by ext x; simp
    rw [h1, Finset.card_insert_of_notMem he]
    have h2 := uComps_insert_le (F₀ ∪ s) e
    omega

/-- **Component-Merging Lower Bound:** If `targets` are pairwise in distinct `F₀`-components
and all distinct from `base`'s `F₀`-component, yet every `x ∈ targets` is connected to `base`
in `F₀ ∪ F₁`, then `targets.card ≤ F₁.card`. -/
lemma card_ge_of_merging_to_base [Fintype V] [DecidableEq V]
    (F₀ F₁ : Finset (Sym2 V)) (base : V) (targets : Finset V)
    (hbase : ∀ x ∈ targets, ¬ UReach F₀ base x)
    (hpair : ∀ x ∈ targets, ∀ y ∈ targets, x ≠ y → ¬ UReach F₀ x y)
    (hconn : ∀ x ∈ targets, UReach (F₀ ∪ F₁) base x) :
    targets.card ≤ F₁.card := by
  classical
  let Tcomps := targets.image (uComp F₀)
  have hTsub : Tcomps ⊆ uComps F₀ := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    exact uComp_mem_uComps F₀ x
  have hTcard : Tcomps.card = targets.card := by
    rw [Finset.card_image_iff]
    intro x hx y hy heq
    by_contra hne
    exact hpair x hx y hy hne (uComp_eq_iff.mp heq)
  have hbase_notMem : uComp F₀ base ∉ Tcomps := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
    exact hbase x hx (uReach_symm (uComp_eq_iff.mp heq))
  -- Define map g from remaining F₀-components onto ALL (F₀ ∪ F₁)-components!
  let rem := uComps F₀ \ Tcomps
  let g : Finset V → Finset V := fun C =>
    if h : C.Nonempty then uComp (F₀ ∪ F₁) h.choose else ∅
  have hg_val : ∀ u : V, g (uComp F₀ u) = uComp (F₀ ∪ F₁) u := by
    intro u
    have hne : (uComp F₀ u).Nonempty := ⟨u, mem_uComp.mpr (uReach_refl F₀ u)⟩
    have hmem : hne.choose ∈ uComp F₀ u := hne.choose_spec
    simp only [g, hne, ↓reduceDIte]
    exact uComp_eq_iff.mpr (uReach_symm (uReach_mono Finset.subset_union_left (mem_uComp.mp hmem)))
  have hsurj : uComps (F₀ ∪ F₁) ⊆ rem.image g := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨w, _, rfl⟩
    by_cases hbw : UReach (F₀ ∪ F₁) base w
    · refine Finset.mem_image.mpr ⟨uComp F₀ base,
        Finset.mem_sdiff.mpr ⟨uComp_mem_uComps F₀ base, hbase_notMem⟩, ?_⟩
      rw [hg_val base, uComp_eq_iff.mpr hbw]
    · have hw_notMem : uComp F₀ w ∉ Tcomps := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
        have hxw : UReach (F₀ ∪ F₁) x w :=
          uReach_mono Finset.subset_union_left (uComp_eq_iff.mp heq)
        exact hbw (uReach_trans (hconn x hx) hxw)
      refine Finset.mem_image.mpr ⟨uComp F₀ w,
        Finset.mem_sdiff.mpr ⟨uComp_mem_uComps F₀ w, hw_notMem⟩, hg_val w⟩
  have hcard1 : (uComps (F₀ ∪ F₁)).card ≤ rem.card :=
    le_trans (Finset.card_le_card hsurj) Finset.card_image_le
  have hcard2 : rem.card = (uComps F₀).card - targets.card := by
    rw [Finset.card_sdiff_of_subset hTsub, hTcard]
  have hcard3 : (uComps F₀).card ≤ (uComps (F₀ ∪ F₁)).card + F₁.card :=
    uComps_union_le F₀ F₁
  have hleT : targets.card ≤ (uComps F₀).card := by
    rw [← hTcard]; exact Finset.card_le_card hTsub
  omega

/-- Every terminal spanner for a nonempty terminal set `T` uses at least `|V| - 1` time-edges. -/
lemma terminalSpanner_card_ge_proof [Fintype V] [DecidableEq V]
    (T : Finset V) (E : Finset (TimeEdge V))
    (hT : T.Nonempty) (hSpan : IsTerminalSpanner T E) :
    Fintype.card V - 1 ≤ E.card := by
  rcases hT with ⟨t₀, ht₀⟩
  let F₁ := E.image Prod.fst
  have h1 : (Finset.univ.erase t₀).card ≤ F₁.card := by
    refine card_ge_of_merging_to_base ∅ F₁ t₀ (Finset.univ.erase t₀) ?_ ?_ ?_
    · intro x hx hr
      have hne : x ≠ t₀ := (Finset.mem_erase.mp hx).1
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact hne rfl
      | head hs _ => simp at hs
    · intro x _ y _ hxy hr
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact hxy rfl
      | head hs _ => simp at hs
    · intro x _
      rw [Finset.empty_union]
      exact uReach_symm (uReach_of_reaches (hSpan x t₀ ht₀))
  have h2 : (Finset.univ.erase t₀).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ]
  have h3 : F₁.card ≤ E.card := Finset.card_image_le
  omega

/-! ## 4. Rooted Spanning-Tree Parent Construction on Connected Time-Layers -/

/-- Given a connected induced subgraph of `layerGraph labels c` on `U` with `root ∈ U`,
there exist a BFS distance function `dist : V → ℕ` and parent map `parent : V → V`
such that every `u ∈ U \ {root}` has an adjacent parent `parent u ∈ U` with strictly
smaller distance. -/
lemma exists_rooted_parent [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (c : ℕ) (U : Finset V) (root : V)
    (hroot : root ∈ U)
    (hconn : ((layerGraph labels c).induce (U : Set V)).Connected) :
    ∃ (dist : V → ℕ) (parent : V → V),
      dist root = 0 ∧
      (∀ u ∈ U, u ≠ root →
        parent u ∈ U ∧ (layerGraph labels c).Adj u (parent u) ∧ dist (parent u) + 1 = dist u) := by
  classical
  let G := (layerGraph labels c).induce (U : Set V)
  let rSub : ↥(U : Set V) := ⟨root, hroot⟩
  have hex : ∀ x : ↥(U : Set V), ∃ n : ℕ, ∃ p : G.Walk x rSub, p.length = n := by
    intro x
    rcases hconn x rSub with ⟨p⟩
    exact ⟨p.length, p, rfl⟩
  let d : ↥(U : Set V) → ℕ := fun x => Nat.find (hex x)
  have hd_spec : ∀ x : ↥(U : Set V), ∃ p : G.Walk x rSub, p.length = d x :=
    fun x => Nat.find_spec (hex x)
  have hd_min : ∀ (x : ↥(U : Set V)) (p : G.Walk x rSub), d x ≤ p.length :=
    fun x p => Nat.find_min' (hex x) ⟨p, rfl⟩
  have hd_root : d rSub = 0 :=
    Nat.eq_zero_of_le_zero (hd_min rSub .nil)
  have hstep_walk : ∀ (x y : ↥(U : Set V)) (p : G.Walk x y),
      x ≠ y → ∃ z : ↥(U : Set V), G.Adj x z ∧ ∃ rest : G.Walk z y, p.length = rest.length + 1 := by
    intro x y p hne
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ z _ hadj rest => exact ⟨z, hadj, rest, rfl⟩
  have hpar : ∀ u : V, ∀ hu : u ∈ U, u ≠ root →
      ∃ w : V, ∃ hw : w ∈ U, (layerGraph labels c).Adj u w ∧
        d ⟨w, hw⟩ + 1 = d ⟨u, hu⟩ := by
    intro u hu hne
    rcases hd_spec ⟨u, hu⟩ with ⟨p, hplen⟩
    have hne' : (⟨u, hu⟩ : ↥(U : Set V)) ≠ rSub := fun h => hne (congrArg Subtype.val h)
    rcases hstep_walk ⟨u, hu⟩ rSub p hne' with ⟨y, hadj, rest, hlen⟩
    refine ⟨y.val, y.property, hadj, ?_⟩
    have h1 : d y ≤ rest.length := hd_min y rest
    have h3 : rest.length + 1 = d ⟨u, hu⟩ := hlen.symm.trans hplen
    rcases hd_spec y with ⟨py, hpy⟩
    have h4 : d ⟨u, hu⟩ ≤ d y + 1 := by
      have := hd_min ⟨u, hu⟩ (.cons hadj py)
      simp [SimpleGraph.Walk.length_cons, hpy] at this
      exact this
    change d y + 1 = d ⟨u, hu⟩
    omega
  let dist : V → ℕ := fun u => if hu : u ∈ U then d ⟨u, hu⟩ else 0
  let parent : V → V := fun u =>
    if h : u ∈ U ∧ u ≠ root then (hpar u h.1 h.2).choose else root
  refine ⟨dist, parent, ?_, ?_⟩
  · simp [dist, hroot, rSub, hd_root]
  · intro u hu hne
    have hspec := (hpar u hu hne).choose_spec
    have hpw : parent u = (hpar u hu hne).choose := by simp [parent, hu, hne]
    rw [hpw]
    rcases hspec with ⟨hw, hadj, hdeq⟩
    refine ⟨hw, hadj, ?_⟩
    simp only [dist, hw, hu, ↓reduceDIte]
    exact hdeq

/-- Subtree relation induced by a rooted parent map `parent` on `U` with root `root`. -/
def InSubtree (U : Finset V) (root : V) (parent : V → V) (u w : V) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ U ∧ b ≠ root ∧ a = parent b) u w

lemma inSubtree_refl (U : Finset V) (root : V) (parent : V → V) (u : V) :
    InSubtree U root parent u u := .refl

lemma inSubtree_dist_le {U : Finset V} {root : V} {dist : V → ℕ} {parent : V → V}
    (hstep : ∀ x ∈ U, x ≠ root → dist (parent x) + 1 = dist x)
    {u w : V} (h : InSubtree U root parent u w) : dist u ≤ dist w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    have := hstep _ hs.1 hs.2.1
    rw [← hs.2.2] at this
    omega

lemma not_inSubtree_root {U : Finset V} {root : V} {dist : V → ℕ} {parent : V → V}
    (hroot : dist root = 0)
    (hstep : ∀ x ∈ U, x ≠ root → dist (parent x) + 1 = dist x)
    {u : V} (hu : u ∈ U) (hne : u ≠ root) :
    ¬ InSubtree U root parent u root := by
  intro hsub
  have h1 := inSubtree_dist_le hstep hsub
  have h2 := hstep u hu hne
  omega

lemma inSubtree_mem_U {U : Finset V} {root : V} {parent : V → V}
    {u w : V} (hu : u ∈ U) (h : InSubtree U root parent u w) : w ∈ U := by
  induction h with
  | refl => exact hu
  | tail _ hs _ => exact hs.1

/-- For any tree edge `{v, parent v}` with `v ≠ u`, `v` is in `u`'s subtree iff `parent v` is. -/
lemma inSubtree_parent_iff {U : Finset V} {root : V} {parent : V → V}
    {u v : V} (hvU : v ∈ U) (hvr : v ≠ root) (hvu : v ≠ u) :
    InSubtree U root parent u v ↔ InSubtree U root parent u (parent v) := by
  constructor
  · intro h
    cases h with
    | refl => exact absurd rfl hvu
    | tail hprev hs =>
      rw [← hs.2.2]
      exact hprev
  · intro h
    exact h.tail ⟨hvU, hvr, rfl⟩

/-- Every `u ∈ U` reaches `root` (and `root` reaches `u`) along the parent edges at timestamp `c`. -/
lemma reaches_tree_to_root {U : Finset V} {root : V} {c : ℕ}
    {dist : V → ℕ} {parent : V → V} {E : Finset (TimeEdge V)}
    (hpar : ∀ x ∈ U, x ≠ root →
      parent x ∈ U ∧ (s(x, parent x), c) ∈ E ∧ dist (parent x) + 1 = dist x)
    {u : V} (hu : u ∈ U) :
    Relation.ReflTransGen (fun a b => (s(a, b), c) ∈ E) u root ∧
    Relation.ReflTransGen (fun a b => (s(a, b), c) ∈ E) root u := by
  suffices ∀ n : ℕ, ∀ x ∈ U, dist x = n →
      Relation.ReflTransGen (fun a b => (s(a, b), c) ∈ E) x root ∧
      Relation.ReflTransGen (fun a b => (s(a, b), c) ∈ E) root x from
    this (dist u) u hu rfl
  intro n
  induction n with
  | zero =>
    intro x hx hdx
    by_cases hxr : x = root
    · subst hxr; exact ⟨.refl, .refl⟩
    · exfalso
      have := (hpar x hx hxr).2.2
      omega
  | succ k ih =>
    intro x hx hdx
    by_cases hxr : x = root
    · subst hxr; exact ⟨.refl, .refl⟩
    · rcases hpar x hx hxr with ⟨hpU, hpe, hpd⟩
      have hpk : dist (parent x) = k := by omega
      rcases ih (parent x) hpU hpk with ⟨h1, h2⟩
      refine ⟨.head hpe h1, h2.tail (by rwa [Sym2.eq_swap])⟩

/-- Every pair `u, v ∈ U` is connected at constant timestamp `c` along parent edges. -/
lemma reaches_tree_between {U : Finset V} {root : V} {c : ℕ}
    {dist : V → ℕ} {parent : V → V} {E : Finset (TimeEdge V)}
    (hpar : ∀ x ∈ U, x ≠ root →
      parent x ∈ U ∧ (s(x, parent x), c) ∈ E ∧ dist (parent x) + 1 = dist x)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) :
    Relation.ReflTransGen (fun a b => (s(a, b), c) ∈ E) u v :=
  (reaches_tree_to_root hpar hu).1.trans (reaches_tree_to_root hpar hv).2

/-- Distinct vertices in `U \ {root}` buy distinct parent edges (since `dist` strictly decreases). -/
lemma parent_edge_ne {U : Finset V} {root : V} {dist : V → ℕ} {parent : V → V}
    (hstep : ∀ x ∈ U, x ≠ root → dist (parent x) + 1 = dist x)
    {u v : V} (hu : u ∈ U) (hur : u ≠ root) (hv : v ∈ U) (hvr : v ≠ root) (huv : u ≠ v) :
    s(u, parent u) ≠ s(v, parent v) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
  · exact huv rfl
  · have d1 := hstep u hu hur
    have d2 := hstep v hv hvr
    rw [h2] at d1
    rw [← h1] at d2
    omega

end TemporalNCG
