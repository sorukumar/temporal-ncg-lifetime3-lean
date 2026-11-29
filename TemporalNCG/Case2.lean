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

public import TemporalNCG.Case1

/-!
# Case 2: Pure Nash Equilibria for the 4-Quadrant Blow-Up of $K_4$

Proves `exists_ne_case2`: whenever a lifetime-3 complete multi-label host graph admits a
4-quadrant decomposition `IsQuadDecomp labels Q11 Q12 Q21 Q22` and `2 ≤ T.card`, there
exists a simultaneous local and global Pure NE with pairwise disjoint strategies satisfying
all main social cost bounds.
-/

@[expose] public section

namespace TemporalNCG

variable {V : Type*}

/-! ## 1. 4-Quadrant Decomposition and Klein-4 Symmetries -/

/-- The 4-quadrant blow-up of $K_4$'s 1-factorization from `three_layer_trichotomy`. -/
def IsQuadDecomp (labels : Sym2 V → Finset ℕ) (Q11 Q12 Q21 Q22 : Finset V) : Prop :=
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
  (∀ u ∈ Q12, ∀ v ∈ Q22, labels s(u, v) = {3})

private lemma isQuadDecomp_swapCols {labels : Sym2 V → Finset ℕ} {Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) :
    IsQuadDecomp labels Q12 Q11 Q22 Q21 := by
  rcases hQ with ⟨h11, h12, h21, h22, hpart, l1, l2, l3, l4, l5, l6⟩
  refine ⟨h12, h11, h22, h21, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases hpart v with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inr (Or.inl ⟨b, a, d, c⟩)
    · exact Or.inl ⟨b, a, d, c⟩
    · exact Or.inr (Or.inr (Or.inr ⟨b, a, d, c⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨b, a, d, c⟩))
  · intro u hu v hv; rw [Sym2.eq_swap]; exact l1 v hv u hu
  · intro u hu v hv; rw [Sym2.eq_swap]; exact l2 v hv u hu
  · exact l4
  · exact l3
  · exact l6
  · exact l5

private lemma isQuadDecomp_swapRows {labels : Sym2 V → Finset ℕ} {Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) :
    IsQuadDecomp labels Q21 Q22 Q11 Q12 := by
  rcases hQ with ⟨h11, h12, h21, h22, hpart, l1, l2, l3, l4, l5, l6⟩
  refine ⟨h21, h22, h11, h12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases hpart v with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inr (Or.inr (Or.inl ⟨c, d, a, b⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c, d, a, b⟩))
    · exact Or.inl ⟨c, d, a, b⟩
    · exact Or.inr (Or.inl ⟨c, d, a, b⟩)
  · exact l2
  · exact l1
  · intro u hu v hv; rw [Sym2.eq_swap]; exact l4 v hv u hu
  · intro u hu v hv; rw [Sym2.eq_swap]; exact l3 v hv u hu
  · intro u hu v hv; rw [Sym2.eq_swap]; exact l5 v hv u hu
  · intro u hu v hv; rw [Sym2.eq_swap]; exact l6 v hv u hu

private lemma quad_card_sum [Fintype V] [DecidableEq V] {labels : Sym2 V → Finset ℕ}
    {Q11 Q12 Q21 Q22 : Finset V} (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) :
    Q11.card + Q12.card + Q21.card + Q22.card = Fintype.card V := by
  rcases hQ with ⟨_, _, _, _, hpart, _⟩
  have hd12 : Disjoint Q11 Q12 := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases hpart x with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> tauto
  have hd34 : Disjoint Q21 Q22 := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases hpart x with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> tauto
  have hdA : Disjoint (Q11 ∪ Q12) (Q21 ∪ Q22) := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_union.mp h2 with g | g <;>
      rcases hpart x with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> tauto
  have huniv : (Q11 ∪ Q12) ∪ (Q21 ∪ Q22) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hpart x with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> tauto
  calc Q11.card + Q12.card + Q21.card + Q22.card
      = (Q11 ∪ Q12).card + (Q21 ∪ Q22).card := by
        rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd34]; omega
    _ = ((Q11 ∪ Q12) ∪ (Q21 ∪ Q22)).card := (Finset.card_union_of_disjoint hdA).symm
    _ = Fintype.card V := by rw [huniv, Finset.card_univ]

private lemma quad_cut_A1 [DecidableEq V] {labels : Sym2 V → Finset ℕ}
    {Q11 Q12 Q21 Q22 : Finset V} (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) :
    ∀ a ∈ Q11 ∪ Q12, ∀ b ∉ Q11 ∪ Q12, ∀ τ ∈ labels s(a, b), 2 ≤ τ := by
  rcases hQ with ⟨_, _, _, _, hpart, _, _, l3, l4, l5, l6⟩
  intro a ha b hb τ hτ
  have hbA2 : b ∈ Q21 ∨ b ∈ Q22 := by
    rcases hpart b with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
    · exact absurd (Finset.mem_union_left _ h) hb
    · exact absurd (Finset.mem_union_right _ h) hb
    · exact Or.inl h
    · exact Or.inr h
  rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases hbA2 with hb1 | hb2
  · rw [l5 a ha1 b hb1, Finset.mem_singleton] at hτ; omega
  · rw [l3 a ha1 b hb2, Finset.mem_singleton] at hτ; omega
  · rw [l4 a ha2 b hb1, Finset.mem_singleton] at hτ; omega
  · rw [l6 a ha2 b hb2, Finset.mem_singleton] at hτ; omega

private lemma quad_cut_A2 [DecidableEq V] {labels : Sym2 V → Finset ℕ}
    {Q11 Q12 Q21 Q22 : Finset V} (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) :
    ∀ a ∈ Q21 ∪ Q22, ∀ b ∉ Q21 ∪ Q22, ∀ τ ∈ labels s(a, b), 2 ≤ τ :=
  quad_cut_A1 (isQuadDecomp_swapRows hQ)

private lemma quad_ne {labels : Sym2 V → Finset ℕ} {Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) :
    (∀ {u v}, u ∈ Q11 → v ∈ Q12 → u ≠ v) ∧
    (∀ {u v}, u ∈ Q11 → v ∈ Q21 → u ≠ v) ∧
    (∀ {u v}, u ∈ Q11 → v ∈ Q22 → u ≠ v) ∧
    (∀ {u v}, u ∈ Q12 → v ∈ Q21 → u ≠ v) ∧
    (∀ {u v}, u ∈ Q12 → v ∈ Q22 → u ≠ v) ∧
    (∀ {u v}, u ∈ Q21 → v ∈ Q22 → u ≠ v) := by
  rcases hQ with ⟨_, _, _, _, hpart, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro u v hu hv rfl <;>
    rcases hpart u with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> tauto

private lemma quad_notMem {labels : Sym2 V → Finset ℕ} {Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) :
    (∀ {u}, u ∈ Q12 → u ∉ Q11) ∧
    (∀ {u}, u ∈ Q21 → u ∉ Q11) ∧ (∀ {u}, u ∈ Q21 → u ∉ Q12) ∧
    (∀ {u}, u ∈ Q22 → u ∉ Q11) ∧ (∀ {u}, u ∈ Q22 → u ∉ Q12) ∧ (∀ {u}, u ∈ Q22 → u ∉ Q21) := by
  rcases quad_ne hQ with ⟨n1, n2, n3, n4, n5, n6⟩
  exact ⟨fun hu h => n1 h hu rfl, fun hu h => n2 h hu rfl, fun hu h => n4 h hu rfl,
    fun hu h => n3 h hu rfl, fun hu h => n5 h hu rfl, fun hu h => n6 h hu rfl⟩

/-! ## 2. Subcase 2(a-i): `T ∩ Q11 ≠ ∅` and `T ∩ Q21 ≠ ∅` -/

private lemma case2_ai [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22)
    (hTQ11 : (T ∩ Q11).Nonempty) (hTQ21 : (T ∩ Q21).Nonempty) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  have hQ' := hQ
  rcases quad_ne hQ with ⟨n11_12, n11_21, n11_22, n12_21, n12_22, n21_22⟩
  rcases quad_notMem hQ with ⟨m12_11, m21_11, m21_12, m22_11, m22_12, m22_21⟩
  rcases hQ with ⟨h11, h12, h21, h22, hpart, l1, l2, l3, l4, l5, l6⟩
  rcases hTQ11 with ⟨q11, hq11⟩
  rcases Finset.mem_inter.mp hq11 with ⟨hq11T, hq11Q⟩
  rcases hTQ21 with ⟨q21, hq21⟩
  rcases Finset.mem_inter.mp hq21 with ⟨hq21T, hq21Q⟩
  rcases h12 with ⟨q12, hq12Q⟩
  rcases h22 with ⟨q22, hq22Q⟩
  let A1 := Q11 ∪ Q12
  let A2 := Q21 ∪ Q22
  have hA1A2_disj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_union.mp h2 with g | g
    · exact n11_21 h g rfl
    · exact n11_22 h g rfl
    · exact n12_21 h g rfl
    · exact n12_22 h g rfl
  have hne_12_22 : q12 ≠ q22 := n12_22 hq12Q hq22Q
  let hub12 : Finset (TimeEdge V) :=
    ((T ∩ A2).erase q22).image (fun w => (s(q12, w), if w ∈ Q21 then 2 else 3))
  let hub22 : Finset (TimeEdge V) :=
    ((T ∩ A1).erase q12).image (fun w => (s(q22, w), if w ∈ Q11 then 2 else 3))
  let s : StrategyProfile V := fun u =>
    if u ∈ Q11 then {(s(u, q12), 1)}
    else if u = q12 then hub12
    else if u ∈ Q12 then {(s(u, q11), 1)}
    else if u ∈ Q21 then {(s(u, q22), 1)}
    else if u = q22 then hub22
    else {(s(u, q21), 1)}
  have hs_Q11 : ∀ u ∈ Q11, s u = {(s(u, q12), 1)} := fun u hu => by simp [s, hu]
  have hs_q12 : s q12 = hub12 := by simp [s, m12_11 hq12Q]
  have hs_Q12 : ∀ u ∈ Q12, u ≠ q12 → s u = {(s(u, q11), 1)} := fun u hu hne => by
    simp [s, m12_11 hu, hne, hu]
  have hs_Q21 : ∀ u ∈ Q21, s u = {(s(u, q22), 1)} := fun u hu => by
    simp [s, m21_11 hu, m21_12 hu,
      (n12_21 hq12Q hu).symm, hu]
  have hs_q22 : s q22 = hub22 := by
    simp [s, m22_11 hq22Q, m22_12 hq22Q,
      m22_21 hq22Q, hne_12_22.symm]
  have hs_Q22 : ∀ u ∈ Q22, u ≠ q22 → s u = {(s(u, q21), 1)} := fun u hu hne => by
    simp [s, m22_11 hu, m22_12 hu,
      m22_21 hu, (n12_22 hq12Q hu).symm, hne]
  -- 1. Local validity
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n11_12 hu hq12Q], by rw [l1 u hu q12 hq12Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · by_cases h : u = q12
      · subst u; rw [hs_q12]
        refine ⟨fun te hte => ?_, fun te hte => ?_⟩
        · rcases Finset.mem_image.mp hte with ⟨w, hw, rfl⟩
          have hwA2 : w ∈ A2 := (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2
          rcases Finset.mem_union.mp hwA2 with hw21 | hw22
          · refine ⟨by simp [Sym2.mk_isDiag_iff, n12_21 hq12Q hw21], ?_⟩
            simp [hw21, l4 q12 hq12Q w hw21]
          · have hnw21 : w ∉ Q21 := fun h => n21_22 h hw22 rfl
            refine ⟨by simp [Sym2.mk_isDiag_iff, n12_22 hq12Q hw22], ?_⟩
            simp [hnw21, l6 q12 hq12Q w hw22]
        · rcases Finset.mem_image.mp hte with ⟨w, _, rfl⟩; exact Sym2.mem_mk_left _ _
      · rw [hs_Q12 u hu h]
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n11_12 hq11Q hu).symm],
          by rw [Sym2.eq_swap, l1 q11 hq11Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
    · rw [hs_Q21 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n21_22 hu hq22Q], by rw [l2 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · by_cases h : u = q22
      · subst u; rw [hs_q22]
        refine ⟨fun te hte => ?_, fun te hte => ?_⟩
        · rcases Finset.mem_image.mp hte with ⟨w, hw, rfl⟩
          have hwA1 : w ∈ A1 := (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2
          rcases Finset.mem_union.mp hwA1 with hw11 | hw12
          · refine ⟨by simp [Sym2.mk_isDiag_iff, (n11_22 hw11 hq22Q).symm], ?_⟩
            simp only [hw11, ↓reduceIte]; rw [Sym2.eq_swap, l3 w hw11 q22 hq22Q]; simp
          · have hnw11 : w ∉ Q11 := fun h => n11_12 h hw12 rfl
            refine ⟨by simp [Sym2.mk_isDiag_iff, (n12_22 hw12 hq22Q).symm], ?_⟩
            simp only [hnw11, ↓reduceIte]; rw [Sym2.eq_swap, l6 w hw12 q22 hq22Q]; simp
        · rcases Finset.mem_image.mp hte with ⟨w, _, rfl⟩; exact Sym2.mem_mk_left _ _
      · rw [hs_Q22 u hu h]
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n21_22 hq21Q hu).symm],
          by rw [Sym2.eq_swap, l2 q21 hq21Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
  -- 2. Edge ownership classification and disjointness via 6-way tag
  have howner : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q12), 1)) ∨
      (u = q12 ∧ te.2 ≥ 2 ∧ ∃ w ∈ A2, w ≠ q22 ∧ te.1 = s(q12, w)) ∨
      (u ∈ Q12 ∧ u ≠ q12 ∧ te = (s(u, q11), 1)) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1)) ∨
      (u = q22 ∧ te.2 ≥ 2 ∧ ∃ w ∈ A1, w ≠ q12 ∧ te.1 = s(q22, w)) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1)) := by
    intro u te hte
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu, Finset.mem_singleton] at hte; exact Or.inl ⟨hu, hte⟩
    · by_cases h : u = q12
      · subst u; rw [hs_q12] at hte
        rcases Finset.mem_image.mp hte with ⟨w, hw, rfl⟩
        have hwe := Finset.mem_erase.mp hw
        refine Or.inr (Or.inl ⟨rfl, ?_, w, (Finset.mem_inter.mp hwe.2).2, hwe.1, rfl⟩)
        split_ifs <;> omega
      · rw [hs_Q12 u hu h, Finset.mem_singleton] at hte
        exact Or.inr (Or.inr (Or.inl ⟨hu, h, hte⟩))
    · rw [hs_Q21 u hu, Finset.mem_singleton] at hte
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hte⟩)))
    · by_cases h : u = q22
      · subst u; rw [hs_q22] at hte
        rcases Finset.mem_image.mp hte with ⟨w, hw, rfl⟩
        have hwe := Finset.mem_erase.mp hw
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_, w,
          (Finset.mem_inter.mp hwe.2).2, hwe.1, rfl⟩))))
        split_ifs <;> omega
      · rw [hs_Q22 u hu h, Finset.mem_singleton] at hte
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, h, hte⟩))))
  let tag : TimeEdge V → ℕ := fun te =>
    if 2 ≤ te.2 then (if q12 ∈ te.1 then 1 else 4)
    else if q12 ∈ te.1 then 0
    else if q11 ∈ te.1 then 2
    else if q22 ∈ te.1 then 3
    else 5
  have htag : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q12), 1) ∧ tag te = 0) ∨
      (u = q12 ∧ tag te = 1) ∨
      (u ∈ Q12 ∧ u ≠ q12 ∧ te = (s(u, q11), 1) ∧ tag te = 2) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1) ∧ tag te = 3) ∨
      (u = q22 ∧ tag te = 4) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1) ∧ tag te = 5) := by
    intro u te hte
    rcases howner u te hte with
      ⟨hu, rfl⟩ | ⟨rfl, ht2, w, _, _, he1⟩ | ⟨hu, hune, rfl⟩ |
      ⟨hu, rfl⟩ | ⟨rfl, ht2, w, _, hwne, he1⟩ | ⟨hu, hune, rfl⟩
    · exact Or.inl ⟨hu, rfl, by simp [tag]⟩
    · exact Or.inr (Or.inl ⟨rfl, by simp [tag, ht2, he1]⟩)
    · have hnq12 : q12 ∉ s(u, q11) := by
        simp [Sym2.mem_iff, hune.symm, (n11_12 hq11Q hq12Q).symm]
      exact Or.inr (Or.inr (Or.inl ⟨hu, hune, rfl, by simp [tag, hnq12]⟩))
    · have hnq12 : q12 ∉ s(u, q22) := by
        simp [Sym2.mem_iff, n12_21 hq12Q hu, hne_12_22]
      have hnq11 : q11 ∉ s(u, q22) := by
        simp [Sym2.mem_iff, n11_21 hq11Q hu, n11_22 hq11Q hq22Q]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl, by simp [tag, hnq12, hnq11]⟩)))
    · have hnq12 : q12 ∉ te.1 := by rw [he1]; simp [Sym2.mem_iff, hne_12_22, hwne.symm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [tag, ht2, hnq12]⟩))))
    · have hnq12 : q12 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, n12_22 hq12Q hu, n12_21 hq12Q hq21Q]
      have hnq11 : q11 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, n11_22 hq11Q hu, n11_21 hq11Q hq21Q]
      have hnq22 : q22 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, hune.symm, (n21_22 hq21Q hq22Q).symm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hu, hune, rfl, by simp [tag, hnq12, hnq11, hnq22]⟩))))
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases htag u te htu with
      ⟨hu, rfl, t1⟩ | ⟨rfl, t1⟩ | ⟨hu, _, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨rfl, t1⟩ | ⟨hu, _, rfl, t1⟩ <;>
    rcases htag v _ htv with
      ⟨hv, heq, t2⟩ | ⟨rfl, t2⟩ | ⟨hv, _, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨rfl, t2⟩ | ⟨hv, _, heq, t2⟩
    all_goals try omega
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_12 hu hq12Q)
    · rfl
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_12 hq11Q hu).symm
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hu hq22Q)
    · rfl
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hq21Q hu).symm
  -- 3. Terminal Spanner
  have hE_Q11 : ∀ x ∈ Q11, (s(x, q12), 1) ∈ createdEdges s := fun x hx =>
    mem_createdEdges_iff.mpr ⟨x, by rw [hs_Q11 x hx]; simp⟩
  have hE_Q12 : ∀ w ∈ Q12, w ≠ q12 → (s(w, q11), 1) ∈ createdEdges s := fun w hw hne =>
    mem_createdEdges_iff.mpr ⟨w, by rw [hs_Q12 w hw hne]; simp⟩
  have hE_Q21 : ∀ y ∈ Q21, (s(y, q22), 1) ∈ createdEdges s := fun y hy =>
    mem_createdEdges_iff.mpr ⟨y, by rw [hs_Q21 y hy]; simp⟩
  have hE_Q22 : ∀ z ∈ Q22, z ≠ q22 → (s(z, q21), 1) ∈ createdEdges s := fun z hz hne =>
    mem_createdEdges_iff.mpr ⟨z, by rw [hs_Q22 z hz hne]; simp⟩
  have hE_hub12 : ∀ w ∈ T ∩ A2, w ≠ q22 →
      (s(q12, w), if w ∈ Q21 then 2 else 3) ∈ createdEdges s := fun w hw hne =>
    mem_createdEdges_iff.mpr ⟨q12, by
      rw [hs_q12]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hw⟩)⟩
  have hE_hub22 : ∀ w ∈ T ∩ A1, w ≠ q12 →
      (s(q22, w), if w ∈ Q11 then 2 else 3) ∈ createdEdges s := fun w hw hne =>
    mem_createdEdges_iff.mpr ⟨q22, by
      rw [hs_q22]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hw⟩)⟩
  have hreach_from_q12 : ∀ t ∈ T, ReachesFrom (createdEdges s) 1 q12 t := by
    intro t ht
    rcases hpart t with ⟨htQ, _, _, _⟩ | ⟨_, htQ, _, _⟩ | ⟨_, _, htQ, _⟩ | ⟨_, _, _, htQ⟩
    · exact reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE_Q11 t htQ)
    · by_cases h : t = q12
      · subst h; exact reachesFrom_refl _ _ _
      · exact reachesFrom_step le_rfl (by rw [Sym2.eq_swap]; exact hE_Q11 q11 hq11Q)
          (reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE_Q12 t htQ h))
    · have he := hE_hub12 t (Finset.mem_inter.mpr ⟨ht, Finset.mem_union_left _ htQ⟩)
        (n21_22 htQ hq22Q)
      simp only [htQ, ↓reduceIte] at he
      exact reachesFrom_edge (t' := 2) (by omega) he
    · by_cases h : t = q22
      · subst h
        have he := hE_hub22 q11 (Finset.mem_inter.mpr ⟨hq11T, Finset.mem_union_left _ hq11Q⟩)
          (n11_12 hq11Q hq12Q)
        simp only [hq11Q, ↓reduceIte] at he
        exact reachesFrom_step le_rfl (by rw [Sym2.eq_swap]; exact hE_Q11 q11 hq11Q)
          (reachesFrom_edge (t' := 2) (by omega) (by rw [Sym2.eq_swap]; exact he))
      · have he := hE_hub12 t (Finset.mem_inter.mpr ⟨ht, Finset.mem_union_right _ htQ⟩) h
        have hnt21 : t ∉ Q21 := fun hx => n21_22 hx htQ rfl
        simp only [hnt21, ↓reduceIte] at he
        exact reachesFrom_edge (t' := 3) (by omega) he
  have hreach_from_q22 : ∀ t ∈ T, ReachesFrom (createdEdges s) 1 q22 t := by
    intro t ht
    rcases hpart t with ⟨htQ, _, _, _⟩ | ⟨_, htQ, _, _⟩ | ⟨_, _, htQ, _⟩ | ⟨_, _, _, htQ⟩
    · have he := hE_hub22 t (Finset.mem_inter.mpr ⟨ht, Finset.mem_union_left _ htQ⟩)
        (n11_12 htQ hq12Q)
      simp only [htQ, ↓reduceIte] at he
      exact reachesFrom_edge (t' := 2) (by omega) he
    · by_cases h : t = q12
      · subst h
        have he := hE_hub12 q21 (Finset.mem_inter.mpr ⟨hq21T, Finset.mem_union_left _ hq21Q⟩)
          (n21_22 hq21Q hq22Q)
        simp only [hq21Q, ↓reduceIte] at he
        exact reachesFrom_step le_rfl (by rw [Sym2.eq_swap]; exact hE_Q21 q21 hq21Q)
          (reachesFrom_edge (t' := 2) (by omega) (by rw [Sym2.eq_swap]; exact he))
      · have he := hE_hub22 t (Finset.mem_inter.mpr ⟨ht, Finset.mem_union_right _ htQ⟩) h
        have hnt11 : t ∉ Q11 := fun hx => n11_12 hx htQ rfl
        simp only [hnt11, ↓reduceIte] at he
        exact reachesFrom_edge (t' := 3) (by omega) he
    · exact reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE_Q21 t htQ)
    · by_cases h : t = q22
      · subst h; exact reachesFrom_refl _ _ _
      · exact reachesFrom_step le_rfl (by rw [Sym2.eq_swap]; exact hE_Q21 q21 hq21Q)
          (reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE_Q22 t htQ h))
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · exact reaches_step (hE_Q11 u hu) (hreach_from_q12 t ht)
    · by_cases h : u = q12
      · subst h; exact reaches_of_reachesFrom (hreach_from_q12 t ht)
      · exact reaches_step (hE_Q12 u hu h) (reachesFrom_step le_rfl (hE_Q11 q11 hq11Q)
          (hreach_from_q12 t ht))
    · exact reaches_step (hE_Q21 u hu) (hreach_from_q22 t ht)
    · by_cases h : u = q22
      · subst h; exact reaches_of_reachesFrom (hreach_from_q22 t ht)
      · exact reaches_step (hE_Q22 u hu h) (reachesFrom_step le_rfl (hE_Q21 q21 hq21Q)
          (hreach_from_q22 t ht))
  -- 4. Global NE
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' hS' hreach => ?_⟩
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · -- u ∈ Q11: buys 1 edge; in G(s_{-u}) cannot reach q21 ∈ T
      refine ne_card_le_one (by rw [hs_Q11 u hu]; simp) ?_ hreach
      intro hall
      let Bad : Set (V × ℕ) := {p |
        (p.2 ≤ 1 ∧ (p.1 = u ∨ (u = q11 ∧ p.1 ∈ Q12 ∧ p.1 ≠ q12))) ∨
        (p.2 = 2 ∧ (p.1 ∈ Q11 ∨ p.1 = q22)) ∨
        (p.2 = 3 ∧ (p.1 = q22 ∨ (p.1 ∈ Q12 ∧ p.1 ≠ q12)))}
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q21 := by
        refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨by omega, Or.inl rfl⟩) ?_ ?_
        · intro τ hmem
          rcases hmem with ⟨_, h | ⟨_, h, _⟩⟩ | ⟨_, h | h⟩ | ⟨_, h | ⟨h, _⟩⟩
          · exact n11_21 hu hq21Q h.symm
          · exact n12_21 h hq21Q rfl
          · exact n11_21 h hq21Q rfl
          · exact n21_22 hq21Q hq22Q h
          · exact n21_22 hq21Q hq22Q h
          · exact n12_21 h hq21Q rfl
        · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨hvQ, heq⟩ | ⟨rfl, _, w, hwA2, hwne, he1⟩ | ⟨hvQ, hvne, heq⟩ |
            ⟨hvQ, heq⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨hvQ, _, heq⟩
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha12, hane⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ n11_12 hu hq12Q)) id
            · exact absurd (not_adj_of_ne hp (n11_12 hvQ ha12).symm hane) id
            · omega
            · omega
          · have hA1_not_w : ∀ x ∈ A1, x ≠ w := fun x hx heqw =>
              Finset.disjoint_left.mp hA1A2_disj hx (heqw ▸ hwA2)
            rcases hpa with ⟨_, ha_u | ⟨_, ha12, hane⟩⟩ | ⟨_, ha11 | ha22⟩ | ⟨_, ha22 | ⟨ha12, hane⟩⟩
            · exact absurd (not_adj_of_ne he1 (ha_u ▸ n11_12 hu hq12Q)
                (ha_u ▸ hA1_not_w u (Finset.mem_union_left Q12 hu))) id
            · exact absurd (not_adj_of_ne he1 hane
                (hA1_not_w a (Finset.mem_union_right Q11 ha12))) id
            · exact absurd (not_adj_of_ne he1 (n11_12 ha11 hq12Q)
                (hA1_not_w a (Finset.mem_union_left Q12 ha11))) id
            · exact absurd (not_adj_of_ne he1 (ha22 ▸ hne_12_22.symm) (ha22 ▸ hwne.symm)) id
            · exact absurd (not_adj_of_ne he1 (ha22 ▸ hne_12_22.symm) (ha22 ▸ hwne.symm)) id
            · exact absurd (not_adj_of_ne he1 hane
                (hA1_not_w a (Finset.mem_union_right Q11 ha12))) id
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨huq, ha12, _⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · have ha_q11 : a = q11 := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact absurd (ha_u.symm.trans h) (n11_12 hu hvQ)
                · exact h
              have hb_v : b = v := eq_of_pair_eq_right hp ha_q11
              exact Or.inl ⟨le_rfl, Or.inr ⟨ha_u.symm.trans ha_q11, hb_v ▸ hvQ, hb_v ▸ hvne⟩⟩
            · have ha_v : a = v := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact h
                · exact absurd h (n11_12 hq11Q ha12).symm
              have hb_q11 : b = q11 := eq_of_pair_eq_left hp ha_v
              exact Or.inl ⟨le_rfl, Or.inl (hb_q11.trans huq.symm)⟩
            · omega
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha12, _⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ n11_21 hu hvQ) (ha_u ▸ n11_22 hu hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n12_21 ha12 hvQ) (n12_22 ha12 hq22Q)) id
            · omega
            · omega
          · rw [hs_q22] at hv
            rcases Finset.mem_image.mp hv with ⟨w', hw', heq'⟩
            rcases Prod.mk.inj heq' with ⟨hp, rfl⟩
            have hwe' := Finset.mem_erase.mp hw'
            have hw'A1 := (Finset.mem_inter.mp hwe'.2).2
            by_cases hw11 : w' ∈ Q11
            · simp only [hw11, ↓reduceIte]
              rcases mem_pair_right hp.symm with hb | hb
              · exact Or.inr (Or.inl ⟨rfl, Or.inr hb⟩)
              · exact Or.inr (Or.inl ⟨rfl, Or.inl (hb ▸ hw11)⟩)
            · simp only [hw11, ↓reduceIte]
              have hw12 : w' ∈ Q12 := (Finset.mem_union.mp hw'A1).resolve_left hw11
              rcases mem_pair_right hp.symm with hb | hb
              · exact Or.inr (Or.inr ⟨rfl, Or.inl hb⟩)
              · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hb ▸ hw12, hb ▸ hwe'.1⟩⟩)
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha12, _⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ n11_22 hu hvQ) (ha_u ▸ n11_21 hu hq21Q)) id
            · exact absurd (not_adj_of_ne hp (n12_22 ha12 hvQ) (n12_21 ha12 hq21Q)) id
            · omega
            · omega
      exact hnr (hall q21 hq21T)
    · -- u ∈ Q12: hub q12 or u ∈ Q12 \ {q12}
      by_cases hu12 : u = q12
      · subst hu12
        rw [hs_q12, card_image_edge (fun h =>
          Finset.disjoint_left.mp hA1A2_disj (Finset.mem_union_right Q11 hq12Q)
            (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2)]
        refine global_hub_card_le (fun a => (hloc a).1)
          (U := A1) (B := insert q22 A1) (targets := (T ∩ A2).erase q22)
          (Finset.mem_union_right Q11 hq12Q) (Finset.subset_insert q22 A1)
          (fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1)
          (Finset.disjoint_left.mpr fun x hx hB => by
            have hxe := Finset.mem_erase.mp hx
            rcases Finset.mem_insert.mp hB with rfl | hA1
            · exact hxe.1 rfl
            · exact Finset.disjoint_left.mp hA1A2_disj hA1 (Finset.mem_inter.mp hxe.2).2)
          (quad_cut_A1 hQ') ?_ hS' hreach
        intro a ha te hte hτ2 x hx
        rcases howner a te hte with
          ⟨_, rfl⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨_, _, rfl⟩ |
          ⟨_, rfl⟩ | ⟨rfl, _, w, hwA1, _, he1⟩ | ⟨_, _, rfl⟩
        · simp at hτ2
        · exact absurd rfl ha
        · simp at hτ2
        · simp at hτ2
        · rw [he1] at hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hwA1
        · simp at hτ2
      · refine ne_card_le_one (by rw [hs_Q12 u hu hu12]; simp) ?_ hreach
        intro hall
        let Bad : Set (V × ℕ) := {p |
          (p.2 = 0 ∧ p.1 = u) ∨
          (p.2 = 3 ∧ (p.1 = q22 ∨ (p.1 ∈ Q12 ∧ p.1 ≠ q12)))}
        have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q21 := by
          refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨rfl, rfl⟩) ?_ ?_
          · intro τ hmem
            rcases hmem with ⟨_, h⟩ | ⟨_, h | ⟨h, _⟩⟩
            · exact n12_21 hu hq21Q h.symm
            · exact n21_22 hq21Q hq22Q h
            · exact n12_21 h hq21Q rfl
          · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
            rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
            rcases howner v _ hv with
              ⟨hvQ, heq⟩ | ⟨rfl, _, w, hwA2, hwne, he1⟩ | ⟨hvQ, _, heq⟩ |
              ⟨hvQ, heq⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨hvQ, _, heq⟩
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ (n11_12 hvQ hu).symm) (ha_u ▸ hu12)) id
              · omega
            · have hA1_not_w : ∀ x ∈ A1, x ≠ w := fun x hx heqw =>
                Finset.disjoint_left.mp hA1A2_disj hx (heqw ▸ hwA2)
              rcases hpa with ⟨_, ha_u⟩ | ⟨_, ha22 | ⟨ha12, hane⟩⟩
              · exact absurd (not_adj_of_ne he1 (ha_u ▸ hu12)
                  (ha_u ▸ hA1_not_w u (Finset.mem_union_right Q11 hu))) id
              · exact absurd (not_adj_of_ne he1 (ha22 ▸ hne_12_22.symm) (ha22 ▸ hwne.symm)) id
              · exact absurd (not_adj_of_ne he1 hane
                  (hA1_not_w a (Finset.mem_union_right Q11 ha12))) id
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ (n11_12 hq11Q hu).symm)) id
              · omega
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ n12_21 hu hvQ) (ha_u ▸ n12_22 hu hq22Q)) id
              · omega
            · rw [hs_q22] at hv
              rcases Finset.mem_image.mp hv with ⟨w', hw', heq'⟩
              rcases Prod.mk.inj heq' with ⟨hp, rfl⟩
              have hwe' := Finset.mem_erase.mp hw'
              have hw'A1 := (Finset.mem_inter.mp hwe'.2).2
              by_cases hw11 : w' ∈ Q11
              · simp only [hw11, ↓reduceIte] at hle ⊢
                rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
                · exact absurd (not_adj_of_ne hp.symm (ha_u ▸ n12_22 hu hq22Q)
                    (ha_u ▸ (n11_12 hw11 hu).symm)) id
                · omega
              · simp only [hw11, ↓reduceIte]
                have hw12 : w' ∈ Q12 := (Finset.mem_union.mp hw'A1).resolve_left hw11
                rcases mem_pair_right hp.symm with hb | hb
                · exact Or.inr ⟨rfl, Or.inl hb⟩
                · exact Or.inr ⟨rfl, Or.inr ⟨hb ▸ hw12, hb ▸ hwe'.1⟩⟩
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ n12_22 hu hvQ) (ha_u ▸ n12_21 hu hq21Q)) id
              · omega
        exact hnr (hall q21 hq21T)
    · -- u ∈ Q21: buys 1 edge; symmetric to Q11, cannot reach q11 ∈ T
      refine ne_card_le_one (by rw [hs_Q21 u hu]; simp) ?_ hreach
      intro hall
      let Bad : Set (V × ℕ) := {p |
        (p.2 ≤ 1 ∧ (p.1 = u ∨ (u = q21 ∧ p.1 ∈ Q22 ∧ p.1 ≠ q22))) ∨
        (p.2 = 2 ∧ (p.1 ∈ Q21 ∨ p.1 = q12)) ∨
        (p.2 = 3 ∧ (p.1 = q12 ∨ (p.1 ∈ Q22 ∧ p.1 ≠ q22)))}
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
        refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨by omega, Or.inl rfl⟩) ?_ ?_
        · intro τ hmem
          rcases hmem with ⟨_, h | ⟨_, h, _⟩⟩ | ⟨_, h | h⟩ | ⟨_, h | ⟨h, _⟩⟩
          · exact n11_21 hq11Q hu h
          · exact n11_22 hq11Q h rfl
          · exact n11_21 hq11Q h rfl
          · exact n11_12 hq11Q hq12Q h
          · exact n11_12 hq11Q hq12Q h
          · exact n11_22 hq11Q h rfl
        · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨hvQ, heq⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨hvQ, _, heq⟩ |
            ⟨hvQ, heq⟩ | ⟨rfl, _, w, hwA1, hwne, he1⟩ | ⟨hvQ, hvne, heq⟩
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha22, _⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ (n11_21 hvQ hu).symm)
                (ha_u ▸ (n12_21 hq12Q hu).symm)) id
            · exact absurd (not_adj_of_ne hp (n11_22 hvQ ha22).symm (n12_22 hq12Q ha22).symm) id
            · omega
            · omega
          · rw [hs_q12] at hv
            rcases Finset.mem_image.mp hv with ⟨w', hw', heq'⟩
            rcases Prod.mk.inj heq' with ⟨hp, rfl⟩
            have hwe' := Finset.mem_erase.mp hw'
            have hw'A2 := (Finset.mem_inter.mp hwe'.2).2
            by_cases hw21 : w' ∈ Q21
            · simp only [hw21, ↓reduceIte]
              rcases mem_pair_right hp.symm with hb | hb
              · exact Or.inr (Or.inl ⟨rfl, Or.inr hb⟩)
              · exact Or.inr (Or.inl ⟨rfl, Or.inl (hb ▸ hw21)⟩)
            · simp only [hw21, ↓reduceIte]
              have hw22 : w' ∈ Q22 := (Finset.mem_union.mp hw'A2).resolve_left hw21
              rcases mem_pair_right hp.symm with hb | hb
              · exact Or.inr (Or.inr ⟨rfl, Or.inl hb⟩)
              · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hb ▸ hw22, hb ▸ hwe'.1⟩⟩)
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha22, _⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ (n12_21 hvQ hu).symm)
                (ha_u ▸ (n11_21 hq11Q hu).symm)) id
            · exact absurd (not_adj_of_ne hp (n12_22 hvQ ha22).symm (n11_22 hq11Q ha22).symm) id
            · omega
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha22, hane⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ n21_22 hu hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n21_22 hvQ ha22).symm hane) id
            · omega
            · omega
          · have hA2_not_w : ∀ x ∈ A2, x ≠ w := fun x hx heqw =>
              Finset.disjoint_right.mp hA1A2_disj hx (heqw ▸ hwA1)
            rcases hpa with ⟨_, ha_u | ⟨_, ha22, hane⟩⟩ | ⟨_, ha21 | ha12⟩ | ⟨_, ha12 | ⟨ha22, hane⟩⟩
            · exact absurd (not_adj_of_ne he1 (ha_u ▸ n21_22 hu hq22Q)
                (ha_u ▸ hA2_not_w u (Finset.mem_union_left Q22 hu))) id
            · exact absurd (not_adj_of_ne he1 hane
                (hA2_not_w a (Finset.mem_union_right Q21 ha22))) id
            · exact absurd (not_adj_of_ne he1 (n21_22 ha21 hq22Q)
                (hA2_not_w a (Finset.mem_union_left Q22 ha21))) id
            · exact absurd (not_adj_of_ne he1 (ha12 ▸ hne_12_22) (ha12 ▸ hwne.symm)) id
            · exact absurd (not_adj_of_ne he1 (ha12 ▸ hne_12_22) (ha12 ▸ hwne.symm)) id
            · exact absurd (not_adj_of_ne he1 hane
                (hA2_not_w a (Finset.mem_union_right Q21 ha22))) id
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨huq, ha22, _⟩⟩ | ⟨hτ2, _⟩ | ⟨hτ3, _⟩
            · have ha_q21 : a = q21 := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact absurd (ha_u.symm.trans h) (n21_22 hu hvQ)
                · exact h
              have hb_v : b = v := eq_of_pair_eq_right hp ha_q21
              exact Or.inl ⟨le_rfl, Or.inr ⟨ha_u.symm.trans ha_q21, hb_v ▸ hvQ, hb_v ▸ hvne⟩⟩
            · have ha_v : a = v := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact h
                · exact absurd h (n21_22 hq21Q ha22).symm
              have hb_q21 : b = q21 := eq_of_pair_eq_left hp ha_v
              exact Or.inl ⟨le_rfl, Or.inl (hb_q21.trans huq.symm)⟩
            · omega
            · omega
      exact hnr (hall q11 hq11T)
    · -- u ∈ Q22: hub q22 or u ∈ Q22 \ {q22}
      by_cases hu22 : u = q22
      · subst hu22
        rw [hs_q22, card_image_edge (fun h =>
          Finset.disjoint_right.mp hA1A2_disj (Finset.mem_union_right Q21 hq22Q)
            (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2)]
        refine global_hub_card_le (fun a => (hloc a).1)
          (U := A2) (B := insert q12 A2) (targets := (T ∩ A1).erase q12)
          (Finset.mem_union_right Q21 hq22Q) (Finset.subset_insert q12 A2)
          (fun x hx => (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1)
          (Finset.disjoint_left.mpr fun x hx hB => by
            have hxe := Finset.mem_erase.mp hx
            rcases Finset.mem_insert.mp hB with rfl | hA2
            · exact hxe.1 rfl
            · exact Finset.disjoint_right.mp hA1A2_disj hA2 (Finset.mem_inter.mp hxe.2).2)
          (quad_cut_A2 hQ') ?_ hS' hreach
        intro a ha te hte hτ2 x hx
        rcases howner a te hte with
          ⟨_, rfl⟩ | ⟨rfl, _, w, hwA2, _, he1⟩ | ⟨_, _, rfl⟩ |
          ⟨_, rfl⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨_, _, rfl⟩
        · simp at hτ2
        · rw [he1] at hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hwA2
        · simp at hτ2
        · simp at hτ2
        · exact absurd rfl ha
        · simp at hτ2
      · refine ne_card_le_one (by rw [hs_Q22 u hu hu22]; simp) ?_ hreach
        intro hall
        let Bad : Set (V × ℕ) := {p |
          (p.2 = 0 ∧ p.1 = u) ∨
          (p.2 = 3 ∧ (p.1 = q12 ∨ (p.1 ∈ Q22 ∧ p.1 ≠ q22)))}
        have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
          refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨rfl, rfl⟩) ?_ ?_
          · intro τ hmem
            rcases hmem with ⟨_, h⟩ | ⟨_, h | ⟨h, _⟩⟩
            · exact n11_22 hq11Q hu h
            · exact n11_12 hq11Q hq12Q h
            · exact n11_22 hq11Q h rfl
          · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
            rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
            rcases howner v _ hv with
              ⟨hvQ, heq⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨hvQ, _, heq⟩ |
              ⟨hvQ, heq⟩ | ⟨rfl, _, w, hwA1, hwne, he1⟩ | ⟨hvQ, _, heq⟩
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ (n11_22 hvQ hu).symm)
                  (ha_u ▸ (n12_22 hq12Q hu).symm)) id
              · omega
            · rw [hs_q12] at hv
              rcases Finset.mem_image.mp hv with ⟨w', hw', heq'⟩
              rcases Prod.mk.inj heq' with ⟨hp, rfl⟩
              have hwe' := Finset.mem_erase.mp hw'
              have hw'A2 := (Finset.mem_inter.mp hwe'.2).2
              by_cases hw21 : w' ∈ Q21
              · simp only [hw21, ↓reduceIte] at hle ⊢
                rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
                · exact absurd (not_adj_of_ne hp.symm (ha_u ▸ (n12_22 hq12Q hu).symm)
                    (ha_u ▸ (n21_22 hw21 hu).symm)) id
                · omega
              · simp only [hw21, ↓reduceIte]
                have hw22 : w' ∈ Q22 := (Finset.mem_union.mp hw'A2).resolve_left hw21
                rcases mem_pair_right hp.symm with hb | hb
                · exact Or.inr ⟨rfl, Or.inl hb⟩
                · exact Or.inr ⟨rfl, Or.inr ⟨hb ▸ hw22, hb ▸ hwe'.1⟩⟩
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ (n12_22 hvQ hu).symm)
                  (ha_u ▸ (n11_22 hq11Q hu).symm)) id
              · omega
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ (n21_22 hvQ hu).symm) (ha_u ▸ hu22)) id
              · omega
            · have hA2_not_w : ∀ x ∈ A2, x ≠ w := fun x hx heqw =>
                Finset.disjoint_right.mp hA1A2_disj hx (heqw ▸ hwA1)
              rcases hpa with ⟨_, ha_u⟩ | ⟨_, ha12 | ⟨ha22, hane⟩⟩
              · exact absurd (not_adj_of_ne he1 (ha_u ▸ hu22)
                  (ha_u ▸ hA2_not_w u (Finset.mem_union_right Q21 hu))) id
              · exact absurd (not_adj_of_ne he1 (ha12 ▸ hne_12_22) (ha12 ▸ hwne.symm)) id
              · exact absurd (not_adj_of_ne he1 hane
                  (hA2_not_w a (Finset.mem_union_right Q21 ha22))) id
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm)
                  (ha_u ▸ (n21_22 hq21Q hu).symm)) id
              · omega
        exact hnr (hall q11 hq11T)
  -- 5. Social cost bounds
  have hcost : socialCost s = Fintype.card V - 2 +
      ((T ∩ A2).erase q22).card + ((T ∩ A1).erase q12).card := by
    rw [socialCost_erase_two s hne_12_22]
    · rw [hs_q12, hs_q22,
        card_image_edge (fun h => Finset.disjoint_left.mp hA1A2_disj
          (Finset.mem_union_right Q11 hq12Q) (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2),
        card_image_edge (fun h => Finset.disjoint_right.mp hA1A2_disj
          (Finset.mem_union_right Q21 hq22Q) (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2)]
    · intro u hu12 hu22
      rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
      · rw [hs_Q11 u hu]; simp
      · rw [hs_Q12 u hu hu12]; simp
      · rw [hs_Q21 u hu]; simp
      · rw [hs_Q22 u hu hu22]; simp
  have hn4 : 4 ≤ Fintype.card V := by
    have hsum := quad_card_sum hQ'
    have c1 := Finset.card_pos.mpr h11; have c2 := Finset.card_pos.mpr ⟨q12, hq12Q⟩
    have c3 := Finset.card_pos.mpr ⟨q21, hq21Q⟩; have c4 := Finset.card_pos.mpr ⟨q22, hq22Q⟩
    omega
  have hsumT : ((T ∩ A2).erase q22).card + ((T ∩ A1).erase q12).card ≤ T.card := by
    have hdisjT : Disjoint ((T ∩ A2).erase q22) ((T ∩ A1).erase q12) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_right.mp hA1A2_disj (Finset.mem_inter.mp (Finset.mem_erase.mp h1).2).2
          (Finset.mem_inter.mp (Finset.mem_erase.mp h2).2).2
    have hsubT : ((T ∩ A2).erase q22) ∪ ((T ∩ A1).erase q12) ⊆ T := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1
      · exact (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1
    rw [← Finset.card_union_of_disjoint hdisjT]
    exact Finset.card_le_card hsubT
  have hsumV : ((T ∩ A2).erase q22).card + ((T ∩ A1).erase q12).card ≤ Fintype.card V - 2 := by
    have h1 := Finset.card_le_card (Finset.erase_subset_erase q22 (Finset.inter_subset_right (s₁ := T) (s₂ := A2)))
    have h2 := Finset.card_le_card (Finset.erase_subset_erase q12 (Finset.inter_subset_right (s₁ := T) (s₂ := A1)))
    have he1 : (A2.erase q22).card = A2.card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_union_right Q21 hq22Q)
    have he2 : (A1.erase q12).card = A1.card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_union_right Q11 hq12Q)
    have hA12 : A1.card + A2.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hA1A2_disj]
      have huniv : A1 ∪ A2 = Finset.univ := by
        ext x; simp only [A1, A2, Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart x with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> tauto
      rw [huniv, Finset.card_univ]
    have hA1pos : 1 ≤ A1.card := Finset.card_pos.mpr ⟨q12, Finset.mem_union_right Q11 hq12Q⟩
    have hA2pos : 1 ≤ A2.card := Finset.card_pos.mpr ⟨q22, Finset.mem_union_right Q21 hq22Q⟩
    omega
  refine ⟨s, isLocalNE_of_isGlobalNE hloc hglob, hglob, hdisj, ?_, ?_, ?_⟩
  · intro _; omega
  · intro _; omega
  · intro hn; omega

/-! ## 3. Subcase 2(a-ii): `T ⊆ Q11 ∪ Q22`, Both Nonempty -/

private lemma case2_aii [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22)
    (hTsub : T ⊆ Q11 ∪ Q22)
    (hTQ11 : (T ∩ Q11).Nonempty) (hTQ22 : (T ∩ Q22).Nonempty) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  rcases quad_ne hQ with ⟨n11_12, n11_21, n11_22, n12_21, n12_22, n21_22⟩
  rcases quad_notMem hQ with ⟨m12_11, m21_11, m21_12, m22_11, m22_12, m22_21⟩
  rcases hQ with ⟨_, _, _, _, hpart, l1, l2, l3, _, _, _⟩
  rcases hTQ11 with ⟨q11, hq11⟩; rcases Finset.mem_inter.mp hq11 with ⟨hq11T, hq11Q⟩
  rcases hTQ22 with ⟨q22, hq22⟩; rcases Finset.mem_inter.mp hq22 with ⟨hq22T, hq22Q⟩
  let s : StrategyProfile V := fun u =>
    if u ∈ Q11 then {(s(u, q22), 2)}
    else if u ∈ Q12 then {(s(u, q11), 1)}
    else if u ∈ Q21 then {(s(u, q22), 1)}
    else if u = q22 then ∅
    else {(s(u, q11), 2)}
  have hs_Q11 : ∀ u ∈ Q11, s u = {(s(u, q22), 2)} := fun u hu => by simp [s, hu]
  have hs_Q12 : ∀ u ∈ Q12, s u = {(s(u, q11), 1)} := fun u hu => by
    simp [s, m12_11 hu, hu]
  have hs_Q21 : ∀ u ∈ Q21, s u = {(s(u, q22), 1)} := fun u hu => by
    simp [s, m21_11 hu, m21_12 hu, hu]
  have hs_q22 : s q22 = ∅ := by
    simp [s, m22_11 hq22Q, m22_12 hq22Q, m22_21 hq22Q]
  have hs_Q22 : ∀ u ∈ Q22, u ≠ q22 → s u = {(s(u, q11), 2)} := fun u hu hne => by
    simp [s, m22_11 hu, m22_12 hu, m22_21 hu, hne]
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n11_22 hu hq22Q], by rw [l3 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · rw [hs_Q12 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n11_12 hq11Q hu).symm],
        by rw [Sym2.eq_swap, l1 q11 hq11Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
    · rw [hs_Q21 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n21_22 hu hq22Q], by rw [l2 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · by_cases h : u = q22
      · subst u; rw [hs_q22]; simp [IsLocalStrategy, IsGlobalStrategy]
      · rw [hs_Q22 u hu h]
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n11_22 hq11Q hu).symm],
          by rw [Sym2.eq_swap, l3 q11 hq11Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
  have howner : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q22), 2)) ∨
      (u ∈ Q12 ∧ te = (s(u, q11), 1)) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1)) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q11), 2)) := by
    intro u te hte
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu, Finset.mem_singleton] at hte; exact Or.inl ⟨hu, hte⟩
    · rw [hs_Q12 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inl ⟨hu, hte⟩)
    · rw [hs_Q21 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inr (Or.inl ⟨hu, hte⟩))
    · by_cases h : u = q22
      · subst u; rw [hs_q22] at hte; simp at hte
      · rw [hs_Q22 u hu h, Finset.mem_singleton] at hte; exact Or.inr (Or.inr (Or.inr ⟨hu, h, hte⟩))
  let tag : TimeEdge V → ℕ := fun te =>
    if te.2 = 2 then (if q22 ∈ te.1 then 0 else 3) else (if q11 ∈ te.1 then 1 else 2)
  have htag : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q22), 2) ∧ tag te = 0) ∨
      (u ∈ Q12 ∧ te = (s(u, q11), 1) ∧ tag te = 1) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1) ∧ tag te = 2) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q11), 2) ∧ tag te = 3) := by
    intro u te hte
    rcases howner u te hte with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, hune, rfl⟩
    · exact Or.inl ⟨hu, rfl, by simp [tag]⟩
    · exact Or.inr (Or.inl ⟨hu, rfl, by simp [tag]⟩)
    · have hnq11 : q11 ∉ s(u, q22) := by
        simp [Sym2.mem_iff, n11_21 hq11Q hu, n11_22 hq11Q hq22Q]
      exact Or.inr (Or.inr (Or.inl ⟨hu, rfl, by simp [tag, hnq11]⟩))
    · have hnq22 : q22 ∉ s(u, q11) := by
        simp [Sym2.mem_iff, hune.symm, (n11_22 hq11Q hq22Q).symm]
      exact Or.inr (Or.inr (Or.inr ⟨hu, hune, rfl, by simp [tag, hnq22]⟩))
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases htag u te htu with ⟨hu, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨hu, _, rfl, t1⟩ <;>
    rcases htag v _ htv with ⟨hv, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨hv, _, heq, t2⟩
    all_goals try omega
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_22 hu hq22Q)
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_12 hq11Q hu).symm
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hu hq22Q)
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_22 hq11Q hu).symm
  have hE11 : ∀ x ∈ Q11, (s(x, q22), 2) ∈ createdEdges s := fun x hx =>
    mem_createdEdges_iff.mpr ⟨x, by rw [hs_Q11 x hx]; simp⟩
  have hE12 : ∀ w ∈ Q12, (s(w, q11), 1) ∈ createdEdges s := fun w hw =>
    mem_createdEdges_iff.mpr ⟨w, by rw [hs_Q12 w hw]; simp⟩
  have hE21 : ∀ y ∈ Q21, (s(y, q22), 1) ∈ createdEdges s := fun y hy =>
    mem_createdEdges_iff.mpr ⟨y, by rw [hs_Q21 y hy]; simp⟩
  have hE22 : ∀ z ∈ Q22, z ≠ q22 → (s(z, q11), 2) ∈ createdEdges s := fun z hz hne =>
    mem_createdEdges_iff.mpr ⟨z, by rw [hs_Q22 z hz hne]; simp⟩
  have hfrom_q22 : ∀ t ∈ T, ReachesFrom (createdEdges s) 2 q22 t := by
    intro t ht
    rcases Finset.mem_union.mp (hTsub ht) with ht11 | ht22
    · exact reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE11 t ht11)
    · by_cases h : t = q22
      · subst h; exact reachesFrom_refl _ _ _
      · exact reachesFrom_step le_rfl (by rw [Sym2.eq_swap]; exact hE11 q11 hq11Q)
          (reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE22 t ht22 h))
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · exact reaches_step (hE11 u hu) (hfrom_q22 t ht)
    · exact reaches_step (hE12 u hu)
        (reachesFrom_step (t' := 2) (by omega) (hE11 q11 hq11Q) (hfrom_q22 t ht))
    · exact reaches_step (hE21 u hu) (reachesFrom_mono_time (by omega) (hfrom_q22 t ht))
    · by_cases h : u = q22
      · subst h; exact reaches_of_reachesFrom (hfrom_q22 t ht)
      · exact reaches_step (hE22 u hu h)
          (reachesFrom_step le_rfl (hE11 q11 hq11Q) (hfrom_q22 t ht))
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' _ hreach => ?_⟩
    by_cases hu22 : u = q22
    · subst hu22; rw [hs_q22]; simp
    · have hcard1 : (s u).card ≤ 1 := by
        rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
        · rw [hs_Q11 u hu]; simp
        · rw [hs_Q12 u hu]; simp
        · rw [hs_Q21 u hu]; simp
        · rw [hs_Q22 u hu hu22]; simp
      refine ne_card_le_one hcard1 ?_ hreach
      intro hall
      by_cases hu11 : u = q11
      · subst u
        have hnr : ¬ Reaches (createdEdges (Function.update s q11 ∅)) q11 q22 := by
          refine not_reaches_of_closed
            (S := {w | w = q11 ∨ w ∈ Q12 ∨ (w ∈ Q22 ∧ w ≠ q22)}) (Or.inl rfl)
            (by rintro (h | h | ⟨_, h⟩); exact n11_22 hq11Q hq22Q h.symm
                exact n12_22 h hq22Q rfl; exact h rfl) ?_
          intro a b τ ha he
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvne, hv⟩
          rcases howner v _ hv with ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, hv22, heq⟩
          · have hp := congrArg Prod.fst heq
            rcases ha with ha11 | ha12 | ⟨ha22, ha22ne⟩
            · exact absurd (not_adj_of_ne hp (ha11 ▸ hvne.symm) (ha11 ▸ n11_22 hq11Q hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n11_12 hvQ ha12).symm (n12_22 ha12 hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n11_22 hvQ ha22).symm ha22ne) id
          · rcases mem_pair_right (congrArg Prod.fst heq) with hb | hb
            · exact Or.inr (Or.inl (hb ▸ hvQ))
            · exact Or.inl hb
          · have hp := congrArg Prod.fst heq
            rcases ha with ha11 | ha12 | ⟨ha22, ha22ne⟩
            · exact absurd (not_adj_of_ne hp (ha11 ▸ n11_21 hq11Q hvQ) (ha11 ▸ n11_22 hq11Q hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n12_21 ha12 hvQ) (n12_22 ha12 hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n21_22 hvQ ha22).symm ha22ne) id
          · rcases mem_pair_right (congrArg Prod.fst heq) with hb | hb
            · exact Or.inr (Or.inr ⟨hb ▸ hvQ, hb ▸ hv22⟩)
            · exact Or.inl hb
        exact hnr (hall q22 hq22T)
      · have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
          refine not_reaches_of_closed (S := {u}) rfl (fun h => hu11 h.symm) ?_
          intro a b τ ha he
          have ha_u : a = u := ha
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq⟩ <;>
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
              (by first | exact ha_u ▸ hu22 | exact ha_u ▸ hu11)) id
        exact hnr (hall q11 hq11T)
  have hcost : socialCost s = Fintype.card V - 1 := by
    refine socialCost_erase_one s q22 (by rw [hs_q22]; simp) fun u hu => ?_
    rcases hpart u with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
    · rw [hs_Q11 u h]; simp
    · rw [hs_Q12 u h]; simp
    · rw [hs_Q21 u h]; simp
    · rw [hs_Q22 u h hu]; simp
  exact ⟨s, satisfiesMainBounds_of_tree ⟨q11, hq11T⟩ hloc hglob hdisj hcost⟩

/-! ## 4. Subcase 2(b-i): `T ⊆ Q11`, `2 ≤ T.card` -/

private lemma case2_bi [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22)
    (hTsub : T ⊆ Q11) (hT2 : 2 ≤ T.card) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  rcases quad_ne hQ with ⟨n11_12, n11_21, n11_22, n12_21, n12_22, n21_22⟩
  rcases quad_notMem hQ with ⟨m12_11, m21_11, m21_12, m22_11, m22_12, m22_21⟩
  rcases hQ with ⟨_, _, h21, h22, hpart, l1, l2, l3, _, _, _⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < T.card) with ⟨t0, ht0T, t1, ht1T, ht01⟩
  have ht0Q : t0 ∈ Q11 := hTsub ht0T
  have ht1Q : t1 ∈ Q11 := hTsub ht1T
  rcases h21 with ⟨q21, hq21Q⟩
  rcases h22 with ⟨q22, hq22Q⟩
  let s : StrategyProfile V := fun u =>
    if u ∈ Q11 then {(s(u, q22), 2)}
    else if u ∈ Q12 then {(s(u, t0), 1)}
    else if u ∈ Q21 then {(s(u, q22), 1)}
    else if u = q22 then ∅
    else {(s(u, q21), 1)}
  have hs_Q11 : ∀ u ∈ Q11, s u = {(s(u, q22), 2)} := fun u hu => by simp [s, hu]
  have hs_Q12 : ∀ u ∈ Q12, s u = {(s(u, t0), 1)} := fun u hu => by
    simp [s, m12_11 hu, hu]
  have hs_Q21 : ∀ u ∈ Q21, s u = {(s(u, q22), 1)} := fun u hu => by
    simp [s, m21_11 hu, m21_12 hu, hu]
  have hs_q22 : s q22 = ∅ := by
    simp [s, m22_11 hq22Q, m22_12 hq22Q, m22_21 hq22Q]
  have hs_Q22 : ∀ u ∈ Q22, u ≠ q22 → s u = {(s(u, q21), 1)} := fun u hu hne => by
    simp [s, m22_11 hu, m22_12 hu, m22_21 hu, hne]
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n11_22 hu hq22Q], by rw [l3 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · rw [hs_Q12 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n11_12 ht0Q hu).symm],
        by rw [Sym2.eq_swap, l1 t0 ht0Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
    · rw [hs_Q21 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n21_22 hu hq22Q], by rw [l2 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · by_cases h : u = q22
      · subst u; rw [hs_q22]; simp [IsLocalStrategy, IsGlobalStrategy]
      · rw [hs_Q22 u hu h]
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n21_22 hq21Q hu).symm],
          by rw [Sym2.eq_swap, l2 q21 hq21Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
  have howner : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q22), 2)) ∨
      (u ∈ Q12 ∧ te = (s(u, t0), 1)) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1)) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1)) := by
    intro u te hte
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu, Finset.mem_singleton] at hte; exact Or.inl ⟨hu, hte⟩
    · rw [hs_Q12 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inl ⟨hu, hte⟩)
    · rw [hs_Q21 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inr (Or.inl ⟨hu, hte⟩))
    · by_cases h : u = q22
      · subst u; rw [hs_q22] at hte; simp at hte
      · rw [hs_Q22 u hu h, Finset.mem_singleton] at hte; exact Or.inr (Or.inr (Or.inr ⟨hu, h, hte⟩))
  let tag : TimeEdge V → ℕ := fun te =>
    if te.2 = 2 then 0 else if t0 ∈ te.1 then 1 else if q22 ∈ te.1 then 2 else 3
  have htag : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q22), 2) ∧ tag te = 0) ∨
      (u ∈ Q12 ∧ te = (s(u, t0), 1) ∧ tag te = 1) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1) ∧ tag te = 2) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1) ∧ tag te = 3) := by
    intro u te hte
    rcases howner u te hte with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, hune, rfl⟩
    · exact Or.inl ⟨hu, rfl, by simp [tag]⟩
    · exact Or.inr (Or.inl ⟨hu, rfl, by simp [tag]⟩)
    · have hnt0 : t0 ∉ s(u, q22) := by
        simp [Sym2.mem_iff, n11_21 ht0Q hu, n11_22 ht0Q hq22Q]
      exact Or.inr (Or.inr (Or.inl ⟨hu, rfl, by simp [tag, hnt0]⟩))
    · have hnt0 : t0 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, n11_22 ht0Q hu, n11_21 ht0Q hq21Q]
      have hnq22 : q22 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, hune.symm, (n21_22 hq21Q hq22Q).symm]
      exact Or.inr (Or.inr (Or.inr ⟨hu, hune, rfl, by simp [tag, hnt0, hnq22]⟩))
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases htag u te htu with ⟨hu, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨hu, _, rfl, t1⟩ <;>
    rcases htag v _ htv with ⟨hv, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨hv, _, heq, t2⟩
    all_goals try omega
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_22 hu hq22Q)
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_12 ht0Q hu).symm
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hu hq22Q)
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hq21Q hu).symm
  have hE11 : ∀ x ∈ Q11, (s(x, q22), 2) ∈ createdEdges s := fun x hx =>
    mem_createdEdges_iff.mpr ⟨x, by rw [hs_Q11 x hx]; simp⟩
  have hE12 : ∀ w ∈ Q12, (s(w, t0), 1) ∈ createdEdges s := fun w hw =>
    mem_createdEdges_iff.mpr ⟨w, by rw [hs_Q12 w hw]; simp⟩
  have hE21 : ∀ y ∈ Q21, (s(y, q22), 1) ∈ createdEdges s := fun y hy =>
    mem_createdEdges_iff.mpr ⟨y, by rw [hs_Q21 y hy]; simp⟩
  have hE22 : ∀ z ∈ Q22, z ≠ q22 → (s(z, q21), 1) ∈ createdEdges s := fun z hz hne =>
    mem_createdEdges_iff.mpr ⟨z, by rw [hs_Q22 z hz hne]; simp⟩
  have hfrom_q22 : ∀ t ∈ T, ReachesFrom (createdEdges s) 2 q22 t := fun t ht =>
    reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE11 t (hTsub ht))
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · exact reaches_step (hE11 u hu) (hfrom_q22 t ht)
    · exact reaches_step (hE12 u hu)
        (reachesFrom_step (t' := 2) (by omega) (hE11 t0 ht0Q) (hfrom_q22 t ht))
    · exact reaches_step (hE21 u hu) (reachesFrom_mono_time (by omega) (hfrom_q22 t ht))
    · by_cases h : u = q22
      · subst h; exact reaches_of_reachesFrom (hfrom_q22 t ht)
      · exact reaches_step (hE22 u hu h)
          (reachesFrom_step le_rfl (hE21 q21 hq21Q) (reachesFrom_mono_time (by omega) (hfrom_q22 t ht)))
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' _ hreach => ?_⟩
    by_cases hu22 : u = q22
    · subst hu22; rw [hs_q22]; simp
    · have hcard1 : (s u).card ≤ 1 := by
        rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
        · rw [hs_Q11 u hu]; simp
        · rw [hs_Q12 u hu]; simp
        · rw [hs_Q21 u hu]; simp
        · rw [hs_Q22 u hu hu22]; simp
      refine ne_card_le_one hcard1 ?_ hreach
      intro hall
      by_cases hut0 : u = t0
      · subst u
        have hnr : ¬ Reaches (createdEdges (Function.update s t0 ∅)) t0 t1 := by
          refine not_reaches_of_closed (S := {w | w = t0 ∨ w ∈ Q12}) (Or.inl rfl)
            (by rintro (h | h); exact ht01 h.symm; exact n11_12 ht1Q h rfl) ?_
          intro a b τ ha he
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvne, hv⟩
          rcases howner v _ hv with ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, _, heq⟩
          · have hp := congrArg Prod.fst heq
            rcases ha with hat0 | ha12
            · exact absurd (not_adj_of_ne hp (hat0 ▸ hvne.symm) (hat0 ▸ n11_22 ht0Q hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n11_12 hvQ ha12).symm (n12_22 ha12 hq22Q)) id
          · rcases mem_pair_right (congrArg Prod.fst heq) with hb | hb
            · exact Or.inr (hb ▸ hvQ)
            · exact Or.inl hb
          · have hp := congrArg Prod.fst heq
            rcases ha with hat0 | ha12
            · exact absurd (not_adj_of_ne hp (hat0 ▸ n11_21 ht0Q hvQ) (hat0 ▸ n11_22 ht0Q hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n12_21 ha12 hvQ) (n12_22 ha12 hq22Q)) id
          · have hp := congrArg Prod.fst heq
            rcases ha with hat0 | ha12
            · exact absurd (not_adj_of_ne hp (hat0 ▸ n11_22 ht0Q hvQ) (hat0 ▸ n11_21 ht0Q hq21Q)) id
            · exact absurd (not_adj_of_ne hp (n12_22 ha12 hvQ) (n12_21 ha12 hq21Q)) id
        exact hnr (hall t1 ht1T)
      · by_cases hu21 : u = q21
        · subst u
          have hnr : ¬ Reaches (createdEdges (Function.update s q21 ∅)) q21 t0 := by
            refine not_reaches_of_closed (S := {w | w = q21 ∨ (w ∈ Q22 ∧ w ≠ q22)}) (Or.inl rfl)
              (by rintro (h | ⟨h, _⟩); exact n11_21 ht0Q hq21Q h; exact n11_22 ht0Q h rfl) ?_
            intro a b τ ha he
            rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvne, hv⟩
            rcases howner v _ hv with ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, hv22, heq⟩
            · have hp := congrArg Prod.fst heq
              rcases ha with ha21 | ⟨ha22, ha22ne⟩
              · exact absurd (not_adj_of_ne hp (ha21 ▸ (n11_21 hvQ hq21Q).symm)
                  (ha21 ▸ n21_22 hq21Q hq22Q)) id
              · exact absurd (not_adj_of_ne hp (n11_22 hvQ ha22).symm ha22ne) id
            · have hp := congrArg Prod.fst heq
              rcases ha with ha21 | ⟨ha22, _⟩
              · exact absurd (not_adj_of_ne hp (ha21 ▸ (n12_21 hvQ hq21Q).symm)
                  (ha21 ▸ (n11_21 ht0Q hq21Q).symm)) id
              · exact absurd (not_adj_of_ne hp (n12_22 hvQ ha22).symm (n11_22 ht0Q ha22).symm) id
            · have hp := congrArg Prod.fst heq
              rcases ha with ha21 | ⟨ha22, ha22ne⟩
              · exact absurd (not_adj_of_ne hp (ha21 ▸ hvne.symm) (ha21 ▸ n21_22 hq21Q hq22Q)) id
              · exact absurd (not_adj_of_ne hp (n21_22 hvQ ha22).symm ha22ne) id
            · rcases mem_pair_right (congrArg Prod.fst heq) with hb | hb
              · exact Or.inr ⟨hb ▸ hvQ, hb ▸ hv22⟩
              · exact Or.inl hb
          exact hnr (hall t0 ht0T)
        · have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u t0 := by
            refine not_reaches_of_closed (S := {u}) rfl (fun h => hut0 h.symm) ?_
            intro a b τ ha he
            have ha_u : a = u := ha
            rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
            rcases howner v _ hv with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq⟩ <;>
            · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
                (by first | exact ha_u ▸ hu22 | exact ha_u ▸ hut0 | exact ha_u ▸ hu21)) id
          exact hnr (hall t0 ht0T)
  have hcost : socialCost s = Fintype.card V - 1 := by
    refine socialCost_erase_one s q22 (by rw [hs_q22]; simp) fun u hu => ?_
    rcases hpart u with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
    · rw [hs_Q11 u h]; simp
    · rw [hs_Q12 u h]; simp
    · rw [hs_Q21 u h]; simp
    · rw [hs_Q22 u h hu]; simp
  exact ⟨s, satisfiesMainBounds_of_tree ⟨t0, ht0T⟩ hloc hglob hdisj hcost⟩

/-! ## 5. Subcase 2(b-ii-1): `T ⊆ Q11 ∪ Q12`, `(T ∩ Q11).card = 1`, `(T ∩ Q12).Nonempty` -/

private lemma case2_bii_1 [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22)
    (hTsub : T ⊆ Q11 ∪ Q12)
    (hTQ11_1 : (T ∩ Q11).card = 1) (hTQ12 : (T ∩ Q12).Nonempty) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  have hQ' := hQ
  rcases quad_ne hQ with ⟨n11_12, n11_21, n11_22, n12_21, n12_22, n21_22⟩
  rcases quad_notMem hQ with ⟨m12_11, m21_11, m21_12, m22_11, m22_12, m22_21⟩
  rcases hQ with ⟨h11, h12, h21, h22, hpart, l1, l2, l3, _, _, l6⟩
  rcases Finset.card_eq_one.mp hTQ11_1 with ⟨q11, hTQ11_eq⟩
  have hq11_inter : q11 ∈ T ∩ Q11 := by rw [hTQ11_eq]; exact Finset.mem_singleton_self q11
  rcases Finset.mem_inter.mp hq11_inter with ⟨hq11T, hq11Q⟩
  rcases hTQ12 with ⟨q12, hq12⟩; rcases Finset.mem_inter.mp hq12 with ⟨_, hq12Q⟩
  rcases h21 with ⟨q21, hq21Q⟩
  rcases h22 with ⟨q22, hq22Q⟩
  have hne_11_22 : q11 ≠ q22 := n11_22 hq11Q hq22Q
  let hub22 : Finset (TimeEdge V) :=
    insert (s(q22, q11), 2) ((T ∩ Q12).image (fun y => (s(q22, y), 3)))
  let s : StrategyProfile V := fun u =>
    if u = q11 then ∅
    else if u ∈ Q11 then {(s(u, q12), 1)}
    else if u ∈ Q12 then {(s(u, q11), 1)}
    else if u ∈ Q21 then {(s(u, q22), 1)}
    else if u = q22 then hub22
    else {(s(u, q21), 1)}
  have hs_q11 : s q11 = ∅ := by simp [s]
  have hs_Q11 : ∀ u ∈ Q11, u ≠ q11 → s u = {(s(u, q12), 1)} := fun u hu hne => by simp [s, hne, hu]
  have hs_Q12 : ∀ u ∈ Q12, s u = {(s(u, q11), 1)} := fun u hu => by
    simp [s, (n11_12 hq11Q hu).symm, m12_11 hu, hu]
  have hs_Q21 : ∀ u ∈ Q21, s u = {(s(u, q22), 1)} := fun u hu => by
    simp [s, (n11_21 hq11Q hu).symm, m21_11 hu, m21_12 hu, hu]
  have hs_q22 : s q22 = hub22 := by
    simp [s, hne_11_22.symm, m22_11 hq22Q,
      m22_12 hq22Q, m22_21 hq22Q]
  have hs_Q22 : ∀ u ∈ Q22, u ≠ q22 → s u = {(s(u, q21), 1)} := fun u hu hne => by
    simp [s, (n11_22 hq11Q hu).symm, m22_11 hu,
      m22_12 hu, m22_21 hu, hne]
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · by_cases h : u = q11
      · subst h; rw [hs_q11]; simp [IsLocalStrategy, IsGlobalStrategy]
      · rw [hs_Q11 u hu h]
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n11_12 hu hq12Q], by rw [l1 u hu q12 hq12Q]; simp⟩,
          Sym2.mem_mk_left _ _⟩
    · rw [hs_Q12 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n11_12 hq11Q hu).symm],
        by rw [Sym2.eq_swap, l1 q11 hq11Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
    · rw [hs_Q21 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n21_22 hu hq22Q], by rw [l2 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · by_cases h : u = q22
      · subst u; rw [hs_q22]
        refine ⟨fun te hte => ?_, fun te hte => ?_⟩
        · rcases Finset.mem_insert.mp hte with rfl | himg
          · refine ⟨by simp [Sym2.mk_isDiag_iff, hne_11_22.symm], ?_⟩
            rw [Sym2.eq_swap, l3 q11 hq11Q q22 hq22Q]; simp
          · rcases Finset.mem_image.mp himg with ⟨y, hy, rfl⟩
            have hyQ : y ∈ Q12 := (Finset.mem_inter.mp hy).2
            refine ⟨by simp [Sym2.mk_isDiag_iff, (n12_22 hyQ hq22Q).symm], ?_⟩
            rw [Sym2.eq_swap, l6 y hyQ q22 hq22Q]; simp
        · rcases Finset.mem_insert.mp hte with rfl | himg
          · exact Sym2.mem_mk_left _ _
          · rcases Finset.mem_image.mp himg with ⟨y, _, rfl⟩; exact Sym2.mem_mk_left _ _
      · rw [hs_Q22 u hu h]
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n21_22 hq21Q hu).symm],
          by rw [Sym2.eq_swap, l2 q21 hq21Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
  have howner : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ u ≠ q11 ∧ te = (s(u, q12), 1)) ∨
      (u ∈ Q12 ∧ te = (s(u, q11), 1)) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1)) ∨
      (u = q22 ∧ (te = (s(q22, q11), 2) ∨ ∃ y ∈ T ∩ Q12, te = (s(q22, y), 3))) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1)) := by
    intro u te hte
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · by_cases h : u = q11
      · subst h; rw [hs_q11] at hte; simp at hte
      · rw [hs_Q11 u hu h, Finset.mem_singleton] at hte; exact Or.inl ⟨hu, h, hte⟩
    · rw [hs_Q12 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inl ⟨hu, hte⟩)
    · rw [hs_Q21 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inr (Or.inl ⟨hu, hte⟩))
    · by_cases h : u = q22
      · subst u; rw [hs_q22] at hte
        rcases Finset.mem_insert.mp hte with rfl | himg
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
        · rcases Finset.mem_image.mp himg with ⟨y, hy, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨y, hy, rfl⟩⟩)))
      · rw [hs_Q22 u hu h, Finset.mem_singleton] at hte
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, h, hte⟩)))
  let tag : TimeEdge V → ℕ := fun te =>
    if 2 ≤ te.2 then 3
    else if q11 ∈ te.1 then 1
    else if q12 ∈ te.1 then 0
    else if q22 ∈ te.1 then 2
    else 4
  have htag : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ u ≠ q11 ∧ te = (s(u, q12), 1) ∧ tag te = 0) ∨
      (u ∈ Q12 ∧ te = (s(u, q11), 1) ∧ tag te = 1) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1) ∧ tag te = 2) ∨
      (u = q22 ∧ tag te = 3) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1) ∧ tag te = 4) := by
    intro u te hte
    rcases howner u te hte with
      ⟨hu, hune, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, rfl | ⟨y, _, rfl⟩⟩ | ⟨hu, hune, rfl⟩
    · have hnq11 : q11 ∉ s(u, q12) := by simp [Sym2.mem_iff, hune.symm, n11_12 hq11Q hq12Q]
      exact Or.inl ⟨hu, hune, rfl, by simp [tag, hnq11]⟩
    · exact Or.inr (Or.inl ⟨hu, rfl, by simp [tag]⟩)
    · have hnq11 : q11 ∉ s(u, q22) := by
        simp [Sym2.mem_iff, n11_21 hq11Q hu, hne_11_22]
      have hnq12 : q12 ∉ s(u, q22) := by
        simp [Sym2.mem_iff, n12_21 hq12Q hu, n12_22 hq12Q hq22Q]
      exact Or.inr (Or.inr (Or.inl ⟨hu, rfl, by simp [tag, hnq11, hnq12]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [tag]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [tag]⟩)))
    · have hnq11 : q11 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, n11_22 hq11Q hu, n11_21 hq11Q hq21Q]
      have hnq12 : q12 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, n12_22 hq12Q hu, n12_21 hq12Q hq21Q]
      have hnq22 : q22 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, hune.symm, (n21_22 hq21Q hq22Q).symm]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hune, rfl, by simp [tag, hnq11, hnq12, hnq22]⟩)))
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases htag u te htu with
      ⟨hu, _, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨rfl, t1⟩ | ⟨hu, _, rfl, t1⟩ <;>
    rcases htag v _ htv with
      ⟨hv, _, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨rfl, t2⟩ | ⟨hv, _, heq, t2⟩
    all_goals try omega
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_12 hu hq12Q)
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_12 hq11Q hu).symm
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hu hq22Q)
    · rfl
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hq21Q hu).symm
  have hT_eq : T = insert q11 (T ∩ Q12) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hTsub hx) with hx11 | hx12
      · left
        have : x ∈ T ∩ Q11 := Finset.mem_inter.mpr ⟨hx, hx11⟩
        rw [hTQ11_eq, Finset.mem_singleton] at this; exact this
      · right; exact ⟨hx, hx12⟩
    · rintro (rfl | ⟨hx, _⟩)
      · exact hq11T
      · exact hx
  have hq11_not_TQ12 : q11 ∉ T ∩ Q12 := fun h => n11_12 hq11Q (Finset.mem_inter.mp h).2 rfl
  have hT_card : T.card = (T ∩ Q12).card + 1 := by
    conv_lhs => rw [hT_eq]
    rw [Finset.card_insert_of_notMem hq11_not_TQ12]
  have hhub22_card : (s q22).card = T.card := by
    rw [hs_q22, Finset.card_insert_of_notMem]
    · rw [card_image_edge (fun h => n12_22 (Finset.mem_inter.mp h).2 hq22Q rfl)]; omega
    · intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩
      have := congrArg Prod.snd heq; omega
  have hE11 : ∀ x ∈ Q11, x ≠ q11 → (s(x, q12), 1) ∈ createdEdges s := fun x hx hne =>
    mem_createdEdges_iff.mpr ⟨x, by rw [hs_Q11 x hx hne]; simp⟩
  have hE12 : ∀ y ∈ Q12, (s(y, q11), 1) ∈ createdEdges s := fun y hy =>
    mem_createdEdges_iff.mpr ⟨y, by rw [hs_Q12 y hy]; simp⟩
  have hE21 : ∀ v ∈ Q21, (s(v, q22), 1) ∈ createdEdges s := fun v hv =>
    mem_createdEdges_iff.mpr ⟨v, by rw [hs_Q21 v hv]; simp⟩
  have hE22 : ∀ z ∈ Q22, z ≠ q22 → (s(z, q21), 1) ∈ createdEdges s := fun z hz hne =>
    mem_createdEdges_iff.mpr ⟨z, by rw [hs_Q22 z hz hne]; simp⟩
  have hEq22_11 : (s(q22, q11), 2) ∈ createdEdges s :=
    mem_createdEdges_iff.mpr ⟨q22, by rw [hs_q22]; exact Finset.mem_insert_self _ _⟩
  have hEq22_12 : ∀ y ∈ T ∩ Q12, (s(q22, y), 3) ∈ createdEdges s := fun y hy =>
    mem_createdEdges_iff.mpr ⟨q22, by
      rw [hs_q22]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)⟩
  have hfrom_q11 : ∀ t ∈ T, ReachesFrom (createdEdges s) 1 q11 t := by
    intro t ht; rw [hT_eq] at ht
    rcases Finset.mem_insert.mp ht with rfl | ht12
    · exact reachesFrom_refl _ _ _
    · exact reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE12 t (Finset.mem_inter.mp ht12).2)
  have hfrom_q22 : ∀ t ∈ T, ReachesFrom (createdEdges s) 1 q22 t := by
    intro t ht; rw [hT_eq] at ht
    rcases Finset.mem_insert.mp ht with rfl | ht12
    · exact reachesFrom_edge (t' := 2) (by omega) hEq22_11
    · exact reachesFrom_edge (t' := 3) (by omega) (hEq22_12 t ht12)
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · by_cases h : u = q11
      · subst h; exact reaches_of_reachesFrom (hfrom_q11 t ht)
      · exact reaches_step (hE11 u hu h) (reachesFrom_step le_rfl (hE12 q12 hq12Q) (hfrom_q11 t ht))
    · exact reaches_step (hE12 u hu) (hfrom_q11 t ht)
    · exact reaches_step (hE21 u hu) (hfrom_q22 t ht)
    · by_cases h : u = q22
      · subst h; exact reaches_of_reachesFrom (hfrom_q22 t ht)
      · exact reaches_step (hE22 u hu h) (reachesFrom_step le_rfl (hE21 q21 hq21Q) (hfrom_q22 t ht))
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' hS' hreach => ?_⟩
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · by_cases h : u = q11
      · subst h; rw [hs_q11]; simp
      · refine ne_card_le_one (by rw [hs_Q11 u hu h]; simp) ?_ hreach
        intro hall
        have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
          refine not_reaches_of_closed (S := {u}) rfl (fun heq => h heq.symm) ?_
          intro a b τ ha he; have ha_u : a = u := ha
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨_, _, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, heq | ⟨y, hy, heq⟩⟩ | ⟨hvQ, _, heq⟩
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
              (ha_u ▸ n11_12 hu hq12Q)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_12 hu hvQ) (ha_u ▸ h)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_21 hu hvQ)
              (ha_u ▸ n11_22 hu hq22Q)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_22 hu hq22Q) (ha_u ▸ h)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_22 hu hq22Q)
              (ha_u ▸ n11_12 hu (Finset.mem_inter.mp hy).2)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_22 hu hvQ)
              (ha_u ▸ n11_21 hu hq21Q)) id
        exact hnr (hall q11 hq11T)
    · -- u ∈ Q12: cannot reach q11 ∈ T in G(s_{-u})
      refine ne_card_le_one (by rw [hs_Q12 u hu]; simp) ?_ hreach
      intro hall
      let Bad : Set (V × ℕ) := {p |
        (p.2 ≤ 1 ∧ (p.1 = u ∨ (u = q12 ∧ p.1 ∈ Q11 ∧ p.1 ≠ q11))) ∨
        (p.2 = 3 ∧ (p.1 = q22 ∨ p.1 ∈ Q12))}
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
        refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨by omega, Or.inl rfl⟩) ?_ ?_
        · intro τ hmem
          rcases hmem with ⟨_, h | ⟨_, _, h⟩⟩ | ⟨_, h | h⟩
          · exact n11_12 hq11Q hu h
          · exact h rfl
          · exact hne_11_22 h
          · exact n11_12 hq11Q h rfl
        · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨hvQ, hvne, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, heq | ⟨y, hy, heq⟩⟩ | ⟨hvQ, _, heq⟩
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨hu12, ha11, _⟩⟩ | ⟨hτ3, _⟩
            · have ha_q12 : a = q12 := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact absurd (ha_u.symm.trans h) (n11_12 hvQ hu).symm
                · exact h
              have hb_v : b = v := eq_of_pair_eq_right hp ha_q12
              exact Or.inl ⟨le_rfl, Or.inr ⟨ha_u.symm.trans ha_q12, hb_v ▸ hvQ, hb_v ▸ hvne⟩⟩
            · have ha_v : a = v := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact h
                · exact absurd h (n11_12 ha11 hq12Q)
              have hb_q12 : b = q12 := eq_of_pair_eq_left hp ha_v
              exact Or.inl ⟨le_rfl, Or.inl (hb_q12.trans hu12.symm)⟩
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha11, hane⟩⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ (n11_12 hq11Q hu).symm)) id
            · exact absurd (not_adj_of_ne hp (n11_12 ha11 hvQ) hane) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha11, _⟩⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ n12_21 hu hvQ) (ha_u ▸ n12_22 hu hq22Q)) id
            · exact absurd (not_adj_of_ne hp (n11_21 ha11 hvQ) (n11_22 ha11 hq22Q)) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha11, hane⟩⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ n12_22 hu hq22Q)
                (ha_u ▸ (n11_12 hq11Q hu).symm)) id
            · exact absurd (not_adj_of_ne hp (n11_22 ha11 hq22Q) hane) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases mem_pair_right hp with hb | hb
            · exact Or.inr ⟨rfl, Or.inl hb⟩
            · exact Or.inr ⟨rfl, Or.inr (hb ▸ (Finset.mem_inter.mp hy).2)⟩
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u | ⟨_, ha11, _⟩⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ n12_22 hu hvQ) (ha_u ▸ n12_21 hu hq21Q)) id
            · exact absurd (not_adj_of_ne hp (n11_22 ha11 hvQ) (n11_21 ha11 hq21Q)) id
            · omega
      exact hnr (hall q11 hq11T)
    · -- u ∈ Q21
      refine ne_card_le_one (by rw [hs_Q21 u hu]; simp) ?_ hreach
      intro hall
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
        refine not_reaches_of_closed (S := {w | w = u ∨ (u = q21 ∧ w ∈ Q22 ∧ w ≠ q22)})
          (Or.inl rfl)
          (by rintro (h | ⟨_, h, _⟩); exact n11_21 hq11Q hu h; exact n11_22 hq11Q h rfl) ?_
        intro a b τ ha he
        rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
        rcases howner v _ hv with
          ⟨hvQ, _, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, heq | ⟨y, hy, heq⟩⟩ | ⟨hvQ, hv22, heq⟩
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, _⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ (n11_21 hvQ hu).symm)
              (ha_u ▸ (n12_21 hq12Q hu).symm)) id
          · exact absurd (not_adj_of_ne hp (n11_22 hvQ ha22).symm (n12_22 hq12Q ha22).symm) id
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, _⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ (n12_21 hvQ hu).symm)
              (ha_u ▸ (n11_21 hq11Q hu).symm)) id
          · exact absurd (not_adj_of_ne hp (n12_22 hvQ ha22).symm (n11_22 hq11Q ha22).symm) id
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, ha22ne⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ n21_22 hu hq22Q)) id
          · exact absurd (not_adj_of_ne hp (n21_22 hvQ ha22).symm ha22ne) id
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, ha22ne⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ n21_22 hu hq22Q)
              (ha_u ▸ (n11_21 hq11Q hu).symm)) id
          · exact absurd (not_adj_of_ne hp ha22ne (n11_22 hq11Q ha22).symm) id
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, ha22ne⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ n21_22 hu hq22Q)
              (ha_u ▸ (n12_21 (Finset.mem_inter.mp hy).2 hu).symm)) id
          · exact absurd (not_adj_of_ne hp ha22ne (n12_22 (Finset.mem_inter.mp hy).2 ha22).symm) id
        · have hp : s(a, b) = s(v, q21) := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨huq, ha22, _⟩
          · have ha_q21 : a = q21 := by
              rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
              · exact absurd (ha_u.symm.trans h) (n21_22 hu hvQ)
              · exact h
            have hb_v : b = v := eq_of_pair_eq_right hp ha_q21
            exact Or.inr ⟨ha_u.symm.trans ha_q21, hb_v ▸ hvQ, hb_v ▸ hv22⟩
          · have ha_v : a = v := by
              rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
              · exact h
              · exact absurd h (n21_22 hq21Q ha22).symm
            have hb_q21 : b = q21 := eq_of_pair_eq_left hp ha_v
            exact Or.inl (hb_q21.trans huq.symm)
      exact hnr (hall q11 hq11T)
    · -- u ∈ Q22: hub q22 or isolated
      by_cases hu22 : u = q22
      · subst hu22
        rw [hhub22_card]
        refine global_hub_card_le (fun a => (hloc a).1)
          (U := Q21 ∪ Q22) (B := Q21 ∪ Q22) (targets := T)
          (Finset.mem_union_right Q21 hq22Q) (Finset.Subset.refl _)
          (Finset.Subset.refl _)
          (Finset.disjoint_left.mpr fun x hx hA2 => by
            rcases Finset.mem_union.mp (hTsub hx) with h1 | h1 <;>
              rcases Finset.mem_union.mp hA2 with h2 | h2
            · exact n11_21 h1 h2 rfl
            · exact n11_22 h1 h2 rfl
            · exact n12_21 h1 h2 rfl
            · exact n12_22 h1 h2 rfl)
          (quad_cut_A2 hQ') ?_ hS' hreach
        intro a ha te hte hτ2
        rcases howner a te hte with
          ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, _, rfl⟩
        · simp at hτ2
        · simp at hτ2
        · simp at hτ2
        · exact absurd rfl ha
        · simp at hτ2
      · refine ne_card_le_one (by rw [hs_Q22 u hu hu22]; simp) ?_ hreach
        intro hall
        have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
          refine not_reaches_of_closed (S := {u}) rfl (fun h => n11_22 hq11Q hu h) ?_
          intro a b τ ha he; have ha_u : a = u := ha
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨hvQ, _, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, heq | ⟨y, hy, heq⟩⟩ | ⟨_, _, heq⟩
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ (n11_22 hvQ hu).symm)
              (ha_u ▸ (n12_22 hq12Q hu).symm)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ (n12_22 hvQ hu).symm)
              (ha_u ▸ (n11_22 hq11Q hu).symm)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ (n21_22 hvQ hu).symm)
              (ha_u ▸ hu22)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hu22)
              (ha_u ▸ (n11_22 hq11Q hu).symm)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hu22)
              (ha_u ▸ (n12_22 (Finset.mem_inter.mp hy).2 hu).symm)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
              (ha_u ▸ (n21_22 hq21Q hu).symm)) id
        exact hnr (hall q11 hq11T)
  have hcost : socialCost s = Fintype.card V - 2 + T.card := by
    rw [socialCost_erase_two s hne_11_22]
    · rw [hs_q11, Finset.card_empty, add_zero, hhub22_card]
    · intro u hu11 hu22
      rcases hpart u with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · rw [hs_Q11 u h hu11]; simp
      · rw [hs_Q12 u h]; simp
      · rw [hs_Q21 u h]; simp
      · rw [hs_Q22 u h hu22]; simp
  have hsum := quad_card_sum hQ'
  have c1 := Finset.card_pos.mpr h11; have c2 := Finset.card_pos.mpr ⟨q12, hq12Q⟩
  have c3 := Finset.card_pos.mpr ⟨q21, hq21Q⟩; have c4 := Finset.card_pos.mpr ⟨q22, hq22Q⟩
  have hTle : T.card ≤ Q11.card + Q12.card := le_trans (Finset.card_le_card hTsub) (Finset.card_union_le _ _)
  refine ⟨s, isLocalNE_of_isGlobalNE hloc hglob, hglob, hdisj, ?_, ?_, ?_⟩
  · intro _; omega
  · intro _; omega
  · intro hn; omega

/-! ## 6. Subcase 2(b-ii-2): `T ⊆ Q11 ∪ Q12`, `2 ≤ (T ∩ Q11).card`, `(T ∩ Q12).Nonempty` -/

private lemma case2_bii_2 [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T Q11 Q12 Q21 Q22 : Finset V}
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22)
    (hTsub : T ⊆ Q11 ∪ Q12)
    (hTQ11_2 : 2 ≤ (T ∩ Q11).card) (_hTQ12 : (T ∩ Q12).Nonempty) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  have hQ' := hQ
  rcases quad_ne hQ with ⟨n11_12, n11_21, n11_22, n12_21, n12_22, n21_22⟩
  rcases quad_notMem hQ with ⟨m12_11, m21_11, m21_12, m22_11, m22_12, m22_21⟩
  rcases hQ with ⟨_, _, h21, h22, hpart, l1, l2, l3, _, _, l6⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < (T ∩ Q11).card) with ⟨q11, hq11, q11', hq11', hq11_ne⟩
  rcases Finset.mem_inter.mp hq11 with ⟨hq11T, hq11Q⟩
  rcases Finset.mem_inter.mp hq11' with ⟨hq11'T, hq11'Q⟩
  rcases h21 with ⟨q21, hq21Q⟩
  rcases h22 with ⟨q22, hq22Q⟩
  let hub22 : Finset (TimeEdge V) := (T ∩ Q12).image (fun y => (s(q22, y), 3))
  let s : StrategyProfile V := fun u =>
    if u ∈ Q11 then {(s(u, q22), 2)}
    else if u ∈ Q12 then {(s(u, q11), 1)}
    else if u ∈ Q21 then {(s(u, q22), 1)}
    else if u = q22 then hub22
    else {(s(u, q21), 1)}
  have hs_Q11 : ∀ u ∈ Q11, s u = {(s(u, q22), 2)} := fun u hu => by simp [s, hu]
  have hs_Q12 : ∀ u ∈ Q12, s u = {(s(u, q11), 1)} := fun u hu => by
    simp [s, m12_11 hu, hu]
  have hs_Q21 : ∀ u ∈ Q21, s u = {(s(u, q22), 1)} := fun u hu => by
    simp [s, m21_11 hu, m21_12 hu, hu]
  have hs_q22 : s q22 = hub22 := by
    simp [s, m22_11 hq22Q, m22_12 hq22Q, m22_21 hq22Q]
  have hs_Q22 : ∀ u ∈ Q22, u ≠ q22 → s u = {(s(u, q21), 1)} := fun u hu hne => by
    simp [s, m22_11 hu, m22_12 hu, m22_21 hu, hne]
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n11_22 hu hq22Q], by rw [l3 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · rw [hs_Q12 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n11_12 hq11Q hu).symm],
        by rw [Sym2.eq_swap, l1 q11 hq11Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
    · rw [hs_Q21 u hu]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, n21_22 hu hq22Q], by rw [l2 u hu q22 hq22Q]; simp⟩,
        Sym2.mem_mk_left _ _⟩
    · by_cases h : u = q22
      · subst u; rw [hs_q22]
        refine ⟨fun te hte => ?_, fun te hte => ?_⟩
        · rcases Finset.mem_image.mp hte with ⟨y, hy, rfl⟩
          have hyQ : y ∈ Q12 := (Finset.mem_inter.mp hy).2
          refine ⟨by simp [Sym2.mk_isDiag_iff, (n12_22 hyQ hq22Q).symm], ?_⟩
          rw [Sym2.eq_swap, l6 y hyQ q22 hq22Q]; simp
        · rcases Finset.mem_image.mp hte with ⟨y, _, rfl⟩; exact Sym2.mem_mk_left _ _
      · rw [hs_Q22 u hu h]
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, (n21_22 hq21Q hu).symm],
          by rw [Sym2.eq_swap, l2 q21 hq21Q u hu]; simp⟩, Sym2.mem_mk_left _ _⟩
  have howner : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q22), 2)) ∨
      (u ∈ Q12 ∧ te = (s(u, q11), 1)) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1)) ∨
      (u = q22 ∧ ∃ y ∈ T ∩ Q12, te = (s(q22, y), 3)) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1)) := by
    intro u te hte
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · rw [hs_Q11 u hu, Finset.mem_singleton] at hte; exact Or.inl ⟨hu, hte⟩
    · rw [hs_Q12 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inl ⟨hu, hte⟩)
    · rw [hs_Q21 u hu, Finset.mem_singleton] at hte; exact Or.inr (Or.inr (Or.inl ⟨hu, hte⟩))
    · by_cases h : u = q22
      · subst u; rw [hs_q22] at hte
        rcases Finset.mem_image.mp hte with ⟨y, hy, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, y, hy, rfl⟩)))
      · rw [hs_Q22 u hu h, Finset.mem_singleton] at hte
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, h, hte⟩)))
  let tag : TimeEdge V → ℕ := fun te =>
    if te.2 = 2 then 0
    else if te.2 = 3 then 3
    else if q11 ∈ te.1 then 1
    else if q22 ∈ te.1 then 2
    else 4
  have htag : ∀ u te, te ∈ s u →
      (u ∈ Q11 ∧ te = (s(u, q22), 2) ∧ tag te = 0) ∨
      (u ∈ Q12 ∧ te = (s(u, q11), 1) ∧ tag te = 1) ∨
      (u ∈ Q21 ∧ te = (s(u, q22), 1) ∧ tag te = 2) ∨
      (u = q22 ∧ tag te = 3) ∨
      (u ∈ Q22 ∧ u ≠ q22 ∧ te = (s(u, q21), 1) ∧ tag te = 4) := by
    intro u te hte
    rcases howner u te hte with
      ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨hu, hune, rfl⟩
    · exact Or.inl ⟨hu, rfl, by simp [tag]⟩
    · exact Or.inr (Or.inl ⟨hu, rfl, by simp [tag]⟩)
    · have hnq11 : q11 ∉ s(u, q22) := by
        simp [Sym2.mem_iff, n11_21 hq11Q hu, n11_22 hq11Q hq22Q]
      exact Or.inr (Or.inr (Or.inl ⟨hu, rfl, by simp [tag, hnq11]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [tag]⟩)))
    · have hnq11 : q11 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, n11_22 hq11Q hu, n11_21 hq11Q hq21Q]
      have hnq22 : q22 ∉ s(u, q21) := by
        simp [Sym2.mem_iff, hune.symm, (n21_22 hq21Q hq22Q).symm]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hune, rfl, by simp [tag, hnq11, hnq22]⟩)))
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases htag u te htu with
      ⟨hu, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨hu, rfl, t1⟩ | ⟨rfl, t1⟩ | ⟨hu, _, rfl, t1⟩ <;>
    rcases htag v _ htv with
      ⟨hv, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨hv, heq, t2⟩ | ⟨rfl, t2⟩ | ⟨hv, _, heq, t2⟩
    all_goals try omega
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_22 hu hq22Q)
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n11_12 hq11Q hu).symm
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hu hq22Q)
    · rfl
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (n21_22 hq21Q hu).symm
  have hE11 : ∀ x ∈ Q11, (s(x, q22), 2) ∈ createdEdges s := fun x hx =>
    mem_createdEdges_iff.mpr ⟨x, by rw [hs_Q11 x hx]; simp⟩
  have hE12 : ∀ y ∈ Q12, (s(y, q11), 1) ∈ createdEdges s := fun y hy =>
    mem_createdEdges_iff.mpr ⟨y, by rw [hs_Q12 y hy]; simp⟩
  have hE21 : ∀ v ∈ Q21, (s(v, q22), 1) ∈ createdEdges s := fun v hv =>
    mem_createdEdges_iff.mpr ⟨v, by rw [hs_Q21 v hv]; simp⟩
  have hE22 : ∀ z ∈ Q22, z ≠ q22 → (s(z, q21), 1) ∈ createdEdges s := fun z hz hne =>
    mem_createdEdges_iff.mpr ⟨z, by rw [hs_Q22 z hz hne]; simp⟩
  have hEq22 : ∀ y ∈ T ∩ Q12, (s(q22, y), 3) ∈ createdEdges s := fun y hy =>
    mem_createdEdges_iff.mpr ⟨q22, by rw [hs_q22]; exact Finset.mem_image_of_mem _ hy⟩
  have hfrom_q22 : ∀ t ∈ T, ReachesFrom (createdEdges s) 2 q22 t := by
    intro t ht
    rcases Finset.mem_union.mp (hTsub ht) with ht11 | ht12
    · exact reachesFrom_edge le_rfl (by rw [Sym2.eq_swap]; exact hE11 t ht11)
    · exact reachesFrom_edge (t' := 3) (by omega) (hEq22 t (Finset.mem_inter.mpr ⟨ht, ht12⟩))
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · exact reaches_step (hE11 u hu) (hfrom_q22 t ht)
    · exact reaches_step (hE12 u hu)
        (reachesFrom_step (t' := 2) (by omega) (hE11 q11 hq11Q) (hfrom_q22 t ht))
    · exact reaches_step (hE21 u hu) (reachesFrom_mono_time (by omega) (hfrom_q22 t ht))
    · by_cases h : u = q22
      · subst h; exact reaches_of_reachesFrom (hfrom_q22 t ht)
      · exact reaches_step (hE22 u hu h)
          (reachesFrom_step le_rfl (hE21 q21 hq21Q) (reachesFrom_mono_time (by omega) (hfrom_q22 t ht)))
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' hS' hreach => ?_⟩
    rcases hpart u with ⟨hu, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, _, hu⟩
    · refine ne_card_le_one (by rw [hs_Q11 u hu]; simp) ?_ hreach
      intro hall
      by_cases hu11 : u = q11
      · subst u
        let Bad : Set (V × ℕ) := {p |
          (p.2 ≤ 1 ∧ (p.1 = q11 ∨ p.1 ∈ Q12)) ∨
          (p.2 = 3 ∧ (p.1 = q22 ∨ p.1 ∈ Q12))}
        have hnr : ¬ Reaches (createdEdges (Function.update s q11 ∅)) q11 q11' := by
          refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨by omega, Or.inl rfl⟩) ?_ ?_
          · intro τ hmem
            rcases hmem with ⟨_, h | h⟩ | ⟨_, h | h⟩
            · exact hq11_ne h.symm
            · exact n11_12 hq11'Q h rfl
            · exact n11_22 hq11'Q hq22Q h
            · exact n11_12 hq11'Q h rfl
          · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
            rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvne, hv⟩
            rcases howner v _ hv with
              ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, y, hy, heq⟩ | ⟨hvQ, _, heq⟩
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha11 | ha12⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha11 ▸ hvne.symm) (ha11 ▸ n11_22 hq11Q hq22Q)) id
              · exact absurd (not_adj_of_ne hp (n11_12 hvQ ha12).symm (n12_22 ha12 hq22Q)) id
              · omega
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, _⟩ | ⟨hτ3, _⟩
              · rcases mem_pair_right hp with hb | hb
                · exact Or.inl ⟨le_rfl, Or.inr (hb ▸ hvQ)⟩
                · exact Or.inl ⟨le_rfl, Or.inl hb⟩
              · omega
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha11 | ha12⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha11 ▸ n11_21 hq11Q hvQ) (ha11 ▸ n11_22 hq11Q hq22Q)) id
              · exact absurd (not_adj_of_ne hp (n12_21 ha12 hvQ) (n12_22 ha12 hq22Q)) id
              · omega
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases mem_pair_right hp with hb | hb
              · exact Or.inr ⟨rfl, Or.inl hb⟩
              · exact Or.inr ⟨rfl, Or.inr (hb ▸ (Finset.mem_inter.mp hy).2)⟩
            · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
              rcases hpa with ⟨_, ha11 | ha12⟩ | ⟨hτ3, _⟩
              · exact absurd (not_adj_of_ne hp (ha11 ▸ n11_22 hq11Q hvQ) (ha11 ▸ n11_21 hq11Q hq21Q)) id
              · exact absurd (not_adj_of_ne hp (n12_22 ha12 hvQ) (n12_21 ha12 hq21Q)) id
              · omega
        exact hnr (hall q11' hq11'T)
      · have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
          refine not_reaches_of_closed (S := {u}) rfl (fun h => hu11 h.symm) ?_
          intro a b τ ha he; have ha_u : a = u := ha
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨_, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, y, hy, heq⟩ | ⟨hvQ, _, heq⟩
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
              (ha_u ▸ n11_22 hu hq22Q)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_12 hu hvQ) (ha_u ▸ hu11)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_21 hu hvQ)
              (ha_u ▸ n11_22 hu hq22Q)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_22 hu hq22Q)
              (ha_u ▸ n11_12 hu (Finset.mem_inter.mp hy).2)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ n11_22 hu hvQ)
              (ha_u ▸ n11_21 hu hq21Q)) id
        exact hnr (hall q11 hq11T)
    · -- u ∈ Q12
      refine ne_card_le_one (by rw [hs_Q12 u hu]; simp) ?_ hreach
      intro hall
      let Bad : Set (V × ℕ) := {p | (p.2 = 0 ∧ p.1 = u) ∨ (p.2 = 3 ∧ (p.1 = q22 ∨ p.1 ∈ Q12))}
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
        refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨rfl, rfl⟩) ?_ ?_
        · intro τ hmem
          rcases hmem with ⟨_, h⟩ | ⟨_, h | h⟩
          · exact n11_12 hq11Q hu h
          · exact n11_22 hq11Q hq22Q h
          · exact n11_12 hq11Q h rfl
        · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨hvQ, heq⟩ | ⟨_, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, y, hy, heq⟩ | ⟨hvQ, _, heq⟩
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ (n11_12 hvQ hu).symm) (ha_u ▸ n12_22 hu hq22Q)) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ (n11_12 hq11Q hu).symm)) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ n12_21 hu hvQ) (ha_u ▸ n12_22 hu hq22Q)) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases mem_pair_right hp with hb | hb
            · exact Or.inr ⟨rfl, Or.inl hb⟩
            · exact Or.inr ⟨rfl, Or.inr (hb ▸ (Finset.mem_inter.mp hy).2)⟩
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ n12_22 hu hvQ) (ha_u ▸ n12_21 hu hq21Q)) id
            · omega
      exact hnr (hall q11 hq11T)
    · -- u ∈ Q21
      refine ne_card_le_one (by rw [hs_Q21 u hu]; simp) ?_ hreach
      intro hall
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
        refine not_reaches_of_closed (S := {w | w = u ∨ (u = q21 ∧ w ∈ Q22 ∧ w ≠ q22)})
          (Or.inl rfl)
          (by rintro (h | ⟨_, h, _⟩); exact n11_21 hq11Q hu h; exact n11_22 hq11Q h rfl) ?_
        intro a b τ ha he
        rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
        rcases howner v _ hv with
          ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, y, hy, heq⟩ | ⟨hvQ, hv22, heq⟩
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, ha22ne⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ (n11_21 hvQ hu).symm) (ha_u ▸ n21_22 hu hq22Q)) id
          · exact absurd (not_adj_of_ne hp (n11_22 hvQ ha22).symm ha22ne) id
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, _⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ (n12_21 hvQ hu).symm)
              (ha_u ▸ (n11_21 hq11Q hu).symm)) id
          · exact absurd (not_adj_of_ne hp (n12_22 hvQ ha22).symm (n11_22 hq11Q ha22).symm) id
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, ha22ne⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ n21_22 hu hq22Q)) id
          · exact absurd (not_adj_of_ne hp (n21_22 hvQ ha22).symm ha22ne) id
        · have hp := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨_, ha22, ha22ne⟩
          · exact absurd (not_adj_of_ne hp (ha_u ▸ n21_22 hu hq22Q)
              (ha_u ▸ (n12_21 (Finset.mem_inter.mp hy).2 hu).symm)) id
          · exact absurd (not_adj_of_ne hp ha22ne (n12_22 (Finset.mem_inter.mp hy).2 ha22).symm) id
        · have hp : s(a, b) = s(v, q21) := congrArg Prod.fst heq
          rcases ha with ha_u | ⟨huq, ha22, _⟩
          · have ha_q21 : a = q21 := by
              rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
              · exact absurd (ha_u.symm.trans h) (n21_22 hu hvQ)
              · exact h
            have hb_v : b = v := eq_of_pair_eq_right hp ha_q21
            exact Or.inr ⟨ha_u.symm.trans ha_q21, hb_v ▸ hvQ, hb_v ▸ hv22⟩
          · have ha_v : a = v := by
              rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
              · exact h
              · exact absurd h (n21_22 hq21Q ha22).symm
            have hb_q21 : b = q21 := eq_of_pair_eq_left hp ha_v
            exact Or.inl (hb_q21.trans huq.symm)
      exact hnr (hall q11 hq11T)
    · -- u ∈ Q22: hub q22 or isolated
      by_cases hu22 : u = q22
      · subst hu22
        rw [hs_q22, card_image_edge (fun h => n12_22 (Finset.mem_inter.mp h).2 hq22Q rfl)]
        refine global_hub_card_le (fun a => (hloc a).1)
          (U := Q21 ∪ Q22) (B := (Q21 ∪ Q22) ∪ Q11) (targets := T ∩ Q12)
          (Finset.mem_union_right Q21 hq22Q) Finset.subset_union_left
          Finset.inter_subset_left
          (Finset.disjoint_left.mpr fun x hx hB => by
            have hx12 := (Finset.mem_inter.mp hx).2
            rcases Finset.mem_union.mp hB with hA2 | hx11
            · rcases Finset.mem_union.mp hA2 with h21' | h22'
              · exact n12_21 hx12 h21' rfl
              · exact n12_22 hx12 h22' rfl
            · exact n11_12 hx11 hx12 rfl)
          (quad_cut_A2 hQ') ?_ hS' hreach
        intro a ha te hte hτ2 x hx
        rcases howner a te hte with
          ⟨haQ, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _, _, _⟩ | ⟨_, _, rfl⟩
        · rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_union_right _ haQ
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq22Q)
        · simp at hτ2
        · simp at hτ2
        · exact absurd rfl ha
        · simp at hτ2
      · refine ne_card_le_one (by rw [hs_Q22 u hu hu22]; simp) ?_ hreach
        intro hall
        have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u q11 := by
          refine not_reaches_of_closed (S := {u}) rfl (fun h => n11_22 hq11Q hu h) ?_
          intro a b τ ha he; have ha_u : a = u := ha
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with
            ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨hvQ, heq⟩ | ⟨rfl, y, hy, heq⟩ | ⟨_, _, heq⟩
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ (n11_22 hvQ hu).symm)
              (ha_u ▸ hu22)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ (n12_22 hvQ hu).symm)
              (ha_u ▸ (n11_22 hq11Q hu).symm)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ (n21_22 hvQ hu).symm)
              (ha_u ▸ hu22)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hu22)
              (ha_u ▸ (n12_22 (Finset.mem_inter.mp hy).2 hu).symm)) id
          · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
              (ha_u ▸ (n21_22 hq21Q hu).symm)) id
        exact hnr (hall q11 hq11T)
  have hcost : socialCost s = Fintype.card V - 1 + (T ∩ Q12).card := by
    rw [socialCost_hub_one s q22]
    · rw [hs_q22, card_image_edge (fun h => n12_22 (Finset.mem_inter.mp h).2 hq22Q rfl)]
    · intro u hu22
      rcases hpart u with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · rw [hs_Q11 u h]; simp
      · rw [hs_Q12 u h]; simp
      · rw [hs_Q21 u h]; simp
      · rw [hs_Q22 u h hu22]; simp
  have hT_split : (T ∩ Q11).card + (T ∩ Q12).card = T.card := by
    have hd : Disjoint (T ∩ Q11) (T ∩ Q12) := Finset.disjoint_left.mpr fun x h1 h2 =>
      n11_12 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2 rfl
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; rcases Finset.mem_union.mp (hTsub hx) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hsum := quad_card_sum hQ'
  have c1 : 2 ≤ Q11.card := le_trans hTQ11_2 (Finset.card_le_card Finset.inter_subset_right)
  have c2 : (T ∩ Q12).card ≤ Q12.card := Finset.card_le_card Finset.inter_subset_right
  have c3 : 1 ≤ Q21.card := Finset.card_pos.mpr ⟨q21, hq21Q⟩
  have c4 : 1 ≤ Q22.card := Finset.card_pos.mpr ⟨q22, hq22Q⟩
  refine ⟨s, isLocalNE_of_isGlobalNE hloc hglob, hglob, hdisj, ?_, ?_, ?_⟩
  · intro _; omega
  · intro _; omega
  · intro hn; omega

/-! ## 7. Main Case 2 Dispatcher (via Klein-4 Symmetry) -/

/-- **Case 2 Main Theorem:** Every 4-quadrant decomposition with `2 ≤ T.card` admits a
simultaneous local and global Pure NE satisfying all main bounds. -/
lemma exists_ne_case2 [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T Q11 Q12 Q21 Q22 : Finset V)
    (hQ : IsQuadDecomp labels Q11 Q12 Q21 Q22) (hT2 : 2 ≤ T.card) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  have hpart := hQ.2.2.2.2.1
  by_cases h11 : (T ∩ Q11).Nonempty
  · by_cases h21 : (T ∩ Q21).Nonempty
    · exact case2_ai hQ h11 h21
    · by_cases h22 : (T ∩ Q22).Nonempty
      · by_cases h12 : (T ∩ Q12).Nonempty
        · exact case2_ai (isQuadDecomp_swapCols hQ) h12 h22
        · refine case2_aii hQ ?_ h11 h22
          intro x hx
          rcases hpart x with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
          · exact Finset.mem_union_left _ h
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h12
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h21
          · exact Finset.mem_union_right _ h
      · have hTsub : T ⊆ Q11 ∪ Q12 := by
          intro x hx
          rcases hpart x with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h21
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h22
        by_cases h12 : (T ∩ Q12).Nonempty
        · by_cases hcard : (T ∩ Q11).card = 1
          · exact case2_bii_1 hQ hTsub hcard h12
          · have hpos : 1 ≤ (T ∩ Q11).card := Finset.card_pos.mpr h11
            exact case2_bii_2 hQ hTsub (by omega) h12
        · refine case2_bi hQ ?_ hT2
          intro x hx
          rcases Finset.mem_union.mp (hTsub hx) with h | h
          · exact h
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h12
  · by_cases h12 : (T ∩ Q12).Nonempty
    · by_cases h22 : (T ∩ Q22).Nonempty
      · exact case2_ai (isQuadDecomp_swapCols hQ) h12 h22
      · by_cases h21 : (T ∩ Q21).Nonempty
        · refine case2_aii (isQuadDecomp_swapCols hQ) ?_ h12 h21
          intro x hx
          rcases hpart x with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h11
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h22
        · refine case2_bi (isQuadDecomp_swapCols hQ) ?_ hT2
          intro x hx
          rcases hpart x with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h11
          · exact h
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h21
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h22
    · have hTsub : T ⊆ Q21 ∪ Q22 := by
        intro x hx
        rcases hpart x with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
        · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h11
        · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h12
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      have hQ' := isQuadDecomp_swapRows hQ
      by_cases h21 : (T ∩ Q21).Nonempty
      · by_cases h22 : (T ∩ Q22).Nonempty
        · by_cases hcard : (T ∩ Q21).card = 1
          · exact case2_bii_1 hQ' hTsub hcard h22
          · have hpos : 1 ≤ (T ∩ Q21).card := Finset.card_pos.mpr h21
            exact case2_bii_2 hQ' hTsub (by omega) h22
        · refine case2_bi hQ' ?_ hT2
          intro x hx
          rcases Finset.mem_union.mp (hTsub hx) with h | h
          · exact h
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h22
      · refine case2_bi (isQuadDecomp_swapCols hQ') ?_ hT2
        intro x hx
        rcases Finset.mem_union.mp (hTsub hx) with h | h
        · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩ h21
        · exact h

end TemporalNCG
