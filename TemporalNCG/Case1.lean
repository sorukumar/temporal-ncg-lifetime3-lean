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

public import TemporalNCG.Basic

/-!
# Reusable NE Helpers, Base Case `|T| = 1`, and Connected-Layer Case (Case 1)

Provides:
1. `SatisfiesMainBounds` and spanning-tree/hub `socialCost` helpers.
2. `exists_cut_crossing_reachesFrom` and the unified global hub deviation lower bound
   `global_hub_card_le`.
3. `exists_ne_k1`: Pure NE for singleton terminal sets `|T| = 1`.
4. `exists_ne_case1`: Spanning-tree Pure NE when some single layer `c` is connected.
-/

@[expose] public section

namespace TemporalNCG

variable {V : Type*}

/-! ## 1. Reusable Packaging, Social Cost, Cut-Crossing, and Global Hub Lemmas -/

/-- Convenience predicate bundling all assertions of `exists_ne_lifetime_three`. -/
def SatisfiesMainBounds [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (s : StrategyProfile V) : Prop :=
  IsLocalNE labels T s ∧
  IsGlobalNE labels T s ∧
  PairwiseDisjointStrategies s ∧
  (2 ≤ Fintype.card V → socialCost s ≤ Fintype.card V + T.card - 2) ∧
  (3 ≤ Fintype.card V → socialCost s ≤ 2 * Fintype.card V - 3) ∧
  (Fintype.card V ≤ 2 → socialCost s = Fintype.card V - 1)

/-- Any spanning-tree simultaneous NE (cost `|V| - 1`) satisfies all main bounds. -/
lemma satisfiesMainBounds_of_tree [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T : Finset V} {s : StrategyProfile V}
    (hT : T.Nonempty)
    (hloc : ∀ u, IsLocalStrategy labels u (s u))
    (hglob : IsGlobalNE labels T s)
    (hdisj : PairwiseDisjointStrategies s)
    (hcost : socialCost s = Fintype.card V - 1) :
    SatisfiesMainBounds labels T s := by
  have hk : 1 ≤ T.card := Finset.card_pos.mpr hT
  refine ⟨isLocalNE_of_isGlobalNE hloc hglob, hglob, hdisj, ?_, ?_, ?_⟩
  · intro hn; omega
  · intro hn; omega
  · intro _; exact hcost

/-- Evaluating `socialCost` when every vertex except `r` buys 1 edge. -/
lemma socialCost_hub_one [Fintype V] [DecidableEq V] (s : StrategyProfile V) (r : V)
    (hother : ∀ u, u ≠ r → (s u).card = 1) :
    socialCost s = Fintype.card V - 1 + (s r).card := by
  unfold socialCost
  rw [← Finset.add_sum_erase Finset.univ (fun u => (s u).card) (Finset.mem_univ r)]
  have hsum : ∑ x ∈ Finset.univ.erase r, (s x).card = ∑ _x ∈ Finset.univ.erase r, 1 :=
    Finset.sum_congr rfl fun x hx => hother x (Finset.mem_erase.mp hx).1
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  omega

/-- Evaluating `socialCost` when every vertex except `r` buys 1 edge and `r` buys 0. -/
lemma socialCost_erase_one [Fintype V] [DecidableEq V] (s : StrategyProfile V) (r : V)
    (hr : (s r).card = 0) (hother : ∀ u, u ≠ r → (s u).card = 1) :
    socialCost s = Fintype.card V - 1 := by
  rw [socialCost_hub_one s r hother, hr, add_zero]

/-- Evaluating `socialCost` when every vertex except distinct `r₁, r₂` buys 1 edge. -/
lemma socialCost_erase_two [Fintype V] [DecidableEq V] (s : StrategyProfile V)
    {r₁ r₂ : V} (hne : r₁ ≠ r₂)
    (hother : ∀ u, u ≠ r₁ → u ≠ r₂ → (s u).card = 1) :
    socialCost s = Fintype.card V - 2 + (s r₁).card + (s r₂).card := by
  unfold socialCost
  rw [← Finset.add_sum_erase Finset.univ (fun u => (s u).card) (Finset.mem_univ r₁)]
  have hr₂ : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase r₁) (fun u => (s u).card) hr₂]
  have hsum : ∑ x ∈ (Finset.univ.erase r₁).erase r₂, (s x).card =
      ∑ _x ∈ (Finset.univ.erase r₁).erase r₂, 1 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h1 := Finset.mem_erase.mp hx
    have h2 := Finset.mem_erase.mp h1.2
    exact hother x h2.1 h1.1
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem hr₂, Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ]
  omega

/-- Star image `(s(u, w), f w)` on `S` with `u ∉ S` has cardinality `S.card`. -/
lemma card_image_edge [DecidableEq V] {u : V} {S : Finset V} {f : V → ℕ}
    (hu : u ∉ S) :
    (S.image (fun w => (s(u, w), f w))).card = S.card := by
  rw [Finset.card_image_iff]
  intro a _ b hb heq
  have h1 : s(u, a) = s(u, b) := congrArg Prod.fst heq
  rw [Sym2.eq_iff] at h1
  rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hb hu

lemma not_adj_of_ne {a b x y : V} (h : s(a, b) = s(x, y)) (h1 : a ≠ x) (h2 : a ≠ y) : False := by
  have hmem : a ∈ s(x, y) := h ▸ Sym2.mem_mk_left a b
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

lemma mem_pair_right {a b x y : V} (h : s(a, b) = s(x, y)) : b = x ∨ b = y :=
  Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right a b)

lemma eq_of_pair_eq_left {a b x y : V} (h : s(a, b) = s(x, y)) (ha : a = x) : b = y := by
  subst ha
  rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma eq_of_pair_eq_right {a b x y : V} (h : s(a, b) = s(x, y)) (ha : a = y) : b = x := by
  rw [Sym2.eq_swap (a := x) (b := y)] at h
  exact eq_of_pair_eq_left h ha

lemma pairwiseDisjoint_of_unique_owner [DecidableEq V] {s : StrategyProfile V}
    (h : ∀ u v te, te ∈ s u → te ∈ s v → u = v) :
    PairwiseDisjointStrategies s :=
  fun u v huv => Finset.disjoint_left.mpr fun te hu hv => huv (h u v te hu hv)

/-- **Cut-Crossing Lemma:** If `base ∈ U`, `t ∉ U`, every edge in `E` crossing from `U`
to `V \ U` has timestamp `≥ t₀`, and `Reaches E base t`, then there exists `a ∈ U`
such that `ReachesFrom E t₀ a t`. -/
lemma exists_cut_crossing_reachesFrom {E : Finset (TimeEdge V)} {U : Finset V} {t₀ : ℕ}
    {base t : V} (hbase : base ∈ U) (ht : t ∉ U)
    (hcut : ∀ a ∈ U, ∀ b ∉ U, ∀ τ, (s(a, b), τ) ∈ E → t₀ ≤ τ)
    (hr : Reaches E base t) :
    ∃ a ∈ U, ReachesFrom E t₀ a t := by
  rcases hr with ⟨t₁, hp⟩
  have hgen : ∀ p q : V × ℕ, Relation.ReflTransGen (TemporalStep E) p q →
      p.1 ∈ U → q.1 ∉ U → ∃ a ∈ U, ReachesFrom E t₀ a q.1 := by
    intro p q h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro hpU hqU; exact absurd hpU hqU
    | @head x y hstep hrest ih =>
      intro hxU hqU
      by_cases hyU : y.1 ∈ U
      · exact ih hyU hqU
      · have hle : t₀ ≤ y.2 := hcut x.1 hxU y.1 hyU y.2 hstep.2
        exact ⟨x.1, hxU, reachesFrom_step hle hstep.2 ⟨q.2, hrest⟩⟩
  exact hgen (base, 0) (t, t₁) hp hbase ht

/-- **Unified Global Hub Deviation Lower Bound (timestamp `≥ 2` slice):**
Suppose `u ∈ U ⊆ B`, `targets ⊆ T` is disjoint from `B`, every host edge crossing `U`
has timestamp `≥ 2`, every agent's strategy in `s` is valid, and every edge of `s a`
(`a ≠ u`) with timestamp `≥ 2` has both endpoints in `B`. Then any global strategy `S'`
allowing `u` to reach `T` must have at least `targets.card` edges of timestamp `≥ 2`. -/
lemma global_hub_card_le_ge2 [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T : Finset V} {s : StrategyProfile V}
    {u : V} {U B targets : Finset V}
    (hs_valid : ∀ a, IsGlobalStrategy labels (s a))
    (hu : u ∈ U) (hUsub : U ⊆ B)
    (htargT : targets ⊆ T) (hdisj : Disjoint targets B)
    (hHcut : ∀ a ∈ U, ∀ b ∉ U, ∀ τ ∈ labels s(a, b), 2 ≤ τ)
    (hother : ∀ a : V, a ≠ u → ∀ te ∈ s a, 2 ≤ te.2 → ∀ x ∈ te.1, x ∈ B)
    {S' : Finset (TimeEdge V)} (hS' : IsGlobalStrategy labels S')
    (hreach : ReachesAllTerminals T (createdEdges (Function.update s u S')) u) :
    targets.card ≤ (S'.filter (fun te => 2 ≤ te.2)).card := by
  let E' := createdEdges (Function.update s u S')
  let F₀ : Finset (Sym2 V) := B.image (fun x => s(u, x))
  let F₁ : Finset (Sym2 V) := (S'.filter (fun te => 2 ≤ te.2)).image Prod.fst
  have huB : u ∈ B := hUsub hu
  have hisol : ∀ x ∉ B, ∀ y : V, UReach F₀ x y → x = y := by
    intro x hxB y hr
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨b, hstep, _⟩
    · rfl
    · rcases Finset.mem_image.mp hstep with ⟨z, hzB, heq⟩
      have hmem : x ∈ s(u, z) := heq ▸ Sym2.mem_mk_left x b
      simp only [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · exact absurd huB hxB
      · exact absurd hzB hxB
  have hE'cut : ∀ a ∈ U, ∀ b ∉ U, ∀ τ, (s(a, b), τ) ∈ E' → 2 ≤ τ := by
    intro a ha b hb τ hmem
    rcases mem_createdEdges_iff.mp hmem with ⟨v, hv⟩
    by_cases hvu : v = u
    · subst hvu
      have hvS' : (s(a, b), τ) ∈ S' := by simpa using hv
      exact hHcut a ha b hb τ (hS' _ hvS').2
    · have hvsv : (s(a, b), τ) ∈ s v := by simpa [Function.update_of_ne hvu] using hv
      exact hHcut a ha b hb τ (hs_valid v _ hvsv).2
  have hge2_to_UReach : ∀ a b : V,
      UReach ((E'.filter (fun te => 2 ≤ te.2)).image Prod.fst) a b →
      UReach (F₀ ∪ F₁) a b := by
    intro a b hr
    induction hr with
    | refl => exact .refl
    | @tail x y _ hstep ih =>
      rcases Finset.mem_image.mp hstep with ⟨⟨e, τ⟩, hmem, heq⟩
      simp only at heq
      rcases Finset.mem_filter.mp hmem with ⟨hE'm, hτ2⟩
      rw [heq] at hE'm
      rcases mem_createdEdges_iff.mp hE'm with ⟨v, hv⟩
      by_cases hvu : v = u
      · subst hvu
        have hvS' : (s(x, y), τ) ∈ S' := by simpa using hv
        have hF1 : s(x, y) ∈ F₁ :=
          Finset.mem_image.mpr ⟨(s(x, y), τ), Finset.mem_filter.mpr ⟨hvS', hτ2⟩, rfl⟩
        exact ih.tail (Finset.mem_union_right F₀ hF1)
      · have hvsv : (s(x, y), τ) ∈ s v := by simpa [Function.update_of_ne hvu] using hv
        have hxB : x ∈ B := hother v hvu (s(x, y), τ) hvsv hτ2 x (Sym2.mem_mk_left x y)
        have hyB : y ∈ B := hother v hvu (s(x, y), τ) hvsv hτ2 y (Sym2.mem_mk_right x y)
        have hxu : s(x, u) ∈ F₀ ∪ F₁ := Finset.mem_union_left F₁
          (by rw [Sym2.eq_swap]; exact Finset.mem_image_of_mem _ hxB)
        have huy : s(u, y) ∈ F₀ ∪ F₁ := Finset.mem_union_left F₁
          (Finset.mem_image_of_mem _ hyB)
        exact (ih.tail hxu).tail huy
  have hcard : targets.card ≤ F₁.card := by
    refine card_ge_of_merging_to_base F₀ F₁ u targets ?_ ?_ ?_
    · intro x hx hr
      have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hx
      have hxu := hisol x hxB u (uReach_symm hr)
      exact hxB (hxu ▸ huB)
    · intro x hx y _ hne hr
      have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hx
      exact hne (hisol x hxB y hr)
    · intro x hx
      have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hx
      have hxU : x ∉ U := fun h => hxB (hUsub h)
      rcases exists_cut_crossing_reachesFrom hu hxU hE'cut (hreach x (htargT hx)) with ⟨a, haU, hrf⟩
      have hua : UReach (F₀ ∪ F₁) u a :=
        Relation.ReflTransGen.single (Finset.mem_union_left F₁
          (Finset.mem_image_of_mem _ (hUsub haU)))
      exact hua.trans (hge2_to_UReach a x (uReach_of_reachesFrom_filter hrf))
  exact le_trans hcard Finset.card_image_le

/-- **Unified Global Hub Deviation Lower Bound:** total cardinality corollary. -/
lemma global_hub_card_le [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T : Finset V} {s : StrategyProfile V}
    {u : V} {U B targets : Finset V}
    (hs_valid : ∀ a, IsGlobalStrategy labels (s a))
    (hu : u ∈ U) (hUsub : U ⊆ B)
    (htargT : targets ⊆ T) (hdisj : Disjoint targets B)
    (hHcut : ∀ a ∈ U, ∀ b ∉ U, ∀ τ ∈ labels s(a, b), 2 ≤ τ)
    (hother : ∀ a : V, a ≠ u → ∀ te ∈ s a, 2 ≤ te.2 → ∀ x ∈ te.1, x ∈ B)
    {S' : Finset (TimeEdge V)} (hS' : IsGlobalStrategy labels S')
    (hreach : ReachesAllTerminals T (createdEdges (Function.update s u S')) u) :
    targets.card ≤ S'.card :=
  le_trans (global_hub_card_le_ge2 hs_valid hu hUsub htargT hdisj hHcut hother hS' hreach)
    (Finset.card_filter_le _ _)

/-! ## 2. Base Case `|T| = 1` -/

/-- Pure NE construction when `T` is a singleton `{t₀}` (for arbitrary lifetime). -/
lemma exists_ne_k1 [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V)
    (hValid : IsValidHost labels) (hT : T.Nonempty) (hT1 : T.card = 1) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  rcases Finset.card_eq_one.mp hT1 with ⟨t₀, rfl⟩
  let pickT : ∀ u : V, u ≠ t₀ → ℕ := fun u hne =>
    (hValid.1 s(u, t₀) (by simp [Sym2.mk_isDiag_iff, hne])).choose
  have hpick_mem : ∀ (u : V) (hne : u ≠ t₀), pickT u hne ∈ labels s(u, t₀) := fun u hne =>
    (hValid.1 s(u, t₀) (by simp [Sym2.mk_isDiag_iff, hne])).choose_spec
  let s : StrategyProfile V := fun u =>
    if h : u = t₀ then ∅ else {(s(u, t₀), pickT u h)}
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    by_cases h : u = t₀
    · simp [s, h, IsLocalStrategy, IsGlobalStrategy]
    · simp only [s, h, ↓reduceDIte, IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton,
        forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, h], hpick_mem u h⟩, Sym2.mem_mk_left u t₀⟩
  have hdisj : PairwiseDisjointStrategies s := by
    intro u v huv
    by_cases hu : u = t₀
    · simp [s, hu]
    · by_cases hv : v = t₀
      · simp [s, hv]
      · simp only [s, hu, hv, ↓reduceDIte, Finset.disjoint_singleton]
        intro heq
        have h1 : s(u, t₀) = s(v, t₀) := congrArg Prod.fst heq
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact huv rfl
        · exact hu rfl
  have hspan : IsTerminalSpanner {t₀} (createdEdges s) := by
    intro u t ht
    rw [Finset.mem_singleton.mp ht]
    by_cases h : u = t₀
    · subst h; exact reaches_refl _ _
    · have hmem : (s(u, t₀), pickT u h) ∈ createdEdges s :=
        mem_createdEdges_iff.mpr ⟨u, by simp [s, h]⟩
      exact reaches_edge hmem
  have hglob : IsGlobalNE labels {t₀} s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' _ hreach => ?_⟩
    by_cases hu : u = t₀
    · simp [s, hu]
    · refine ne_card_le_one (by simp [s, hu]) ?_ hreach
      intro hall
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u t₀ := by
        refine not_reaches_of_closed (S := {u}) rfl (fun h => hu h.symm) ?_
        intro a b τ ha he
        simp only [Set.mem_singleton_iff] at ha
        subst ha
        rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
        by_cases hvt : v = t₀
        · simp [s, hvt] at hv
        · simp only [s, hvt, ↓reduceDIte, Finset.mem_singleton, Prod.mk.injEq] at hv
          have h1 : a ∈ s(v, t₀) := hv.1 ▸ Sym2.mem_mk_left a b
          simp only [Sym2.mem_iff] at h1
          rcases h1 with rfl | rfl
          · exact absurd rfl hvu
          · exact absurd rfl hu
      exact hnr (hall t₀ (Finset.mem_singleton_self t₀))
  have hcost : socialCost s = Fintype.card V - 1 :=
    socialCost_erase_one s t₀ (by simp [s]) (fun u hu => by simp [s, hu])
  exact ⟨s, satisfiesMainBounds_of_tree hT hloc hglob hdisj hcost⟩

/-! ## 3. Case 1: Connected Single Time-Layer -/

/-- Spanning-tree Pure NE when `(layerGraph labels c).Connected`. -/
lemma exists_ne_case1 [Fintype V] [DecidableEq V] [Nonempty V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (c : ℕ)
    (hT : T.Nonempty) (hconn : (layerGraph labels c).Connected) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  rcases hT with ⟨r, hr⟩
  have hconn_univ : ((layerGraph labels c).induce ((Finset.univ : Finset V) : Set V)).Connected := by
    have : Nonempty ↥((Finset.univ : Finset V) : Set V) := ⟨⟨r, Finset.mem_univ r⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    rcases hconn u.val v.val with ⟨p⟩
    have hlift : ∀ {x y : V} (q : (layerGraph labels c).Walk x y),
        ((layerGraph labels c).induce ((Finset.univ : Finset V) : Set V)).Reachable
          ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ := by
      intro x y q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b _ hadj _ ih =>
        exact (SimpleGraph.Adj.reachable
          (show ((layerGraph labels c).induce ((Finset.univ : Finset V) : Set V)).Adj
            ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ from hadj)).trans ih
    exact hlift p
  rcases exists_rooted_parent labels c Finset.univ r (Finset.mem_univ r) hconn_univ with
    ⟨dist, parent, hdist_r, hpar⟩
  let s : StrategyProfile V := fun u =>
    if u = r then ∅ else {(s(u, parent u), c)}
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    by_cases hu : u = r
    · simp [s, hu, IsLocalStrategy, IsGlobalStrategy]
    · rcases hpar u (Finset.mem_univ u) hu with ⟨_, hadj, _⟩
      simp only [s, hu, ↓reduceIte, IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton,
        forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hadj.1], hadj.2⟩, Sym2.mem_mk_left u (parent u)⟩
  have hdisj : PairwiseDisjointStrategies s := by
    intro u v huv
    by_cases hu : u = r
    · simp [s, hu]
    · by_cases hv : v = r
      · simp [s, hv]
      · simp only [s, hu, hv, ↓reduceIte, Finset.disjoint_singleton]
        intro heq
        exact parent_edge_ne (fun x hx hxr => (hpar x hx hxr).2.2)
          (Finset.mem_univ u) hu (Finset.mem_univ v) hv huv (congrArg Prod.fst heq)
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t _
    refine reaches_of_reachesFrom (t := c) (reachesFrom_const_time_iff ?_)
    refine reaches_tree_between (U := Finset.univ) (root := r) (dist := dist) (parent := parent)
      ?_ (Finset.mem_univ u) (Finset.mem_univ t)
    intro x hx hxr
    rcases hpar x hx hxr with ⟨hpU, _, hpd⟩
    exact ⟨hpU, mem_createdEdges_iff.mpr ⟨x, by simp [s, hxr]⟩, hpd⟩
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' _ hreach => ?_⟩
    by_cases hu : u = r
    · simp [s, hu]
    · refine ne_card_le_one (by simp [s, hu]) ?_ hreach
      intro hall
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u r := by
        refine not_reaches_of_closed (S := {w : V | InSubtree Finset.univ r parent u w})
          (inSubtree_refl _ _ _ u)
          (not_inSubtree_root hdist_r (fun x hx hxr => (hpar x hx hxr).2.2) (Finset.mem_univ u) hu)
          ?_
        intro a b τ ha he
        rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
        by_cases hvr : v = r
        · simp [s, hvr] at hv
        · simp only [s, hvr, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hv
          have hpair : s(a, b) = s(v, parent v) := hv.1
          rw [Sym2.eq_iff] at hpair
          have hiff := inSubtree_parent_iff (U := Finset.univ) (root := r) (parent := parent)
            (Finset.mem_univ v) hvr hvu
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hiff.mp ha
          · exact hiff.mpr ha
      exact hnr (hall r hr)
  have hcost : socialCost s = Fintype.card V - 1 :=
    socialCost_erase_one s r (by simp [s]) (fun u hu => by simp [s, hu])
  exact ⟨s, satisfiesMainBounds_of_tree ⟨r, hr⟩ hloc hglob hdisj hcost⟩

end TemporalNCG
