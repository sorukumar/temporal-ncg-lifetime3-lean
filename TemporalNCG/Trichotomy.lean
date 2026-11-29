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

public import Mathlib.Tactic
public import TemporalNCG.Basic

/-!
# 3-Layer Trichotomy of Complete Multi-Label Graphs

Proves `three_layer_trichotomy_proof`: any valid multi-label covering of the
complete graph $K_n$ with timestamps in $\{1, 2, 3\}$ either has a connected
single-timestamp layer, admits a 4-quadrant blow-up of $K_4$'s 1-factorization,
or admits a 3-partite $(X, Q_{12}, Q_{21})$ plus $Y$ decomposition whose
$C_{\mathrm{big}} = V \setminus X$ is connected in layer $2$.
-/

@[expose] public section

namespace TemporalNCG

variable {V : Type*}

lemma mem_labels_123 {labels : Sym2 V → Finset ℕ}
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    {u v : V} (hne : u ≠ v) {t : ℕ} (ht : t ∈ labels s(u, v)) :
    t = 1 ∨ t = 2 ∨ t = 3 := by
  have h1 : 1 ≤ t := hValid.2 s(u, v) t ht
  have h3 : t ≤ 3 := hLife s(u, v) (by simpa [Sym2.mk_isDiag_iff] using hne) t ht
  omega

lemma labels_eq_singleton_1 {labels : Sym2 V → Finset ℕ}
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    {u v : V} (hne : u ≠ v) (h2 : 2 ∉ labels s(u, v)) (h3 : 3 ∉ labels s(u, v)) :
    labels s(u, v) = {1} := by
  have hneL : (labels s(u, v)).Nonempty :=
    hValid.1 s(u, v) (by simpa [Sym2.mk_isDiag_iff] using hne)
  ext t
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    rcases mem_labels_123 hValid hLife hne ht with rfl | rfl | rfl
    · rfl
    · exact absurd ht h2
    · exact absurd ht h3
  · rintro rfl
    rcases hneL with ⟨t₀, ht₀⟩
    rcases mem_labels_123 hValid hLife hne ht₀ with rfl | rfl | rfl
    · exact ht₀
    · exact absurd ht₀ h2
    · exact absurd ht₀ h3

lemma labels_eq_singleton_2 {labels : Sym2 V → Finset ℕ}
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    {u v : V} (hne : u ≠ v) (h1 : 1 ∉ labels s(u, v)) (h3 : 3 ∉ labels s(u, v)) :
    labels s(u, v) = {2} := by
  have hneL : (labels s(u, v)).Nonempty :=
    hValid.1 s(u, v) (by simpa [Sym2.mk_isDiag_iff] using hne)
  ext t
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    rcases mem_labels_123 hValid hLife hne ht with rfl | rfl | rfl
    · exact absurd ht h1
    · rfl
    · exact absurd ht h3
  · rintro rfl
    rcases hneL with ⟨t₀, ht₀⟩
    rcases mem_labels_123 hValid hLife hne ht₀ with rfl | rfl | rfl
    · exact absurd ht₀ h1
    · exact ht₀
    · exact absurd ht₀ h3

lemma labels_eq_singleton_3 {labels : Sym2 V → Finset ℕ}
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    {u v : V} (hne : u ≠ v) (h1 : 1 ∉ labels s(u, v)) (h2 : 2 ∉ labels s(u, v)) :
    labels s(u, v) = {3} := by
  have hneL : (labels s(u, v)).Nonempty :=
    hValid.1 s(u, v) (by simpa [Sym2.mk_isDiag_iff] using hne)
  ext t
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    rcases mem_labels_123 hValid hLife hne ht with rfl | rfl | rfl
    · exact absurd ht h1
    · exact absurd ht h2
    · rfl
  · rintro rfl
    rcases hneL with ⟨t₀, ht₀⟩
    rcases mem_labels_123 hValid hLife hne ht₀ with rfl | rfl | rfl
    · exact absurd ht₀ h1
    · exact absurd ht₀ h2
    · exact ht₀

/-- A disconnected time-layer yields a nontrivial bipartition `(A₁, A₂)` with no
edges of timestamp `c` crossing between `A₁` and `A₂`. -/
lemma exists_cut_of_not_connected [Fintype V] [DecidableEq V] [Nonempty V]
    (labels : Sym2 V → Finset ℕ) (c : ℕ)
    (hnc : ¬ (layerGraph labels c).Connected) :
    ∃ A₁ A₂ : Finset V,
      A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = Finset.univ ∧
      ∀ u ∈ A₁, ∀ v ∈ A₂, c ∉ labels s(u, v) := by
  classical
  let G := layerGraph labels c
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let A₁ := Finset.univ.filter (fun u => G.Reachable v₀ u)
  let A₂ := Finset.univ \ A₁
  have hA1ne : A₁.Nonempty := ⟨v₀, by simp [A₁]⟩
  have hA2ne : A₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnc
    refine ⟨fun u w => ?_⟩
    have hu : u ∈ A₁ := by
      by_contra hnu
      have : u ∈ A₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnu⟩
      rw [hemp] at this; exact Finset.notMem_empty u this
    have hw : w ∈ A₁ := by
      by_contra hnw
      have : w ∈ A₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnw⟩
      rw [hemp] at this; exact Finset.notMem_empty w this
    exact (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hw).2
  refine ⟨A₁, A₂, hA1ne, hA2ne, Finset.disjoint_sdiff, by ext x; simp [A₂], ?_⟩
  intro u hu v hv hc
  have huv : u ≠ v := fun h => by
    subst h; exact (Finset.mem_sdiff.mp hv).2 hu
  have hadj : G.Adj u v := ⟨huv, hc⟩
  have hr : G.Reachable v₀ v := (Finset.mem_filter.mp hu).2.trans hadj.reachable
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩)

/-- A complete bipartite graph in `layerGraph labels c` on two nonempty sets `P, Q`
makes `P ∪ Q` connected in `layerGraph labels c`. -/
lemma complete_bipartite_reachable [DecidableEq V] {labels : Sym2 V → Finset ℕ} {c : ℕ}
    {P Q : Finset V} (hP : P.Nonempty) (hQ : Q.Nonempty) (hdisj : Disjoint P Q)
    (hcross : ∀ u ∈ P, ∀ v ∈ Q, c ∈ labels s(u, v))
    {x y : V} (hx : x ∈ P ∪ Q) (hy : y ∈ P ∪ Q) :
    (layerGraph labels c).Reachable x y := by
  rcases hP with ⟨p₀, hp₀⟩
  rcases hQ with ⟨q₀, hq₀⟩
  have hadjPQ : ∀ u ∈ P, ∀ v ∈ Q, (layerGraph labels c).Adj u v := fun u hu v hv =>
    ⟨fun heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hv), hcross u hu v hv⟩
  have hto_p0 : ∀ z ∈ P ∪ Q, (layerGraph labels c).Reachable z p₀ := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzP | hzQ
    · exact (hadjPQ z hzP q₀ hq₀).reachable.trans (hadjPQ p₀ hp₀ q₀ hq₀).symm.reachable
    · exact (hadjPQ p₀ hp₀ z hzQ).symm.reachable
  exact (hto_p0 x hx).trans (hto_p0 y hy).symm

/-- Connected component of `a₀` in `G` is connected as an induced subgraph. -/
lemma reachable_filter_induce_connected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a₀ : V) :
    letI := Classical.decPred (fun u : V => G.Reachable a₀ u)
    let C := Finset.univ.filter (fun u : V => G.Reachable a₀ u)
    (G.induce (C : Set V)).Connected := by
  classical
  intro C
  have ha0 : a₀ ∈ C := by simp [C]
  have : Nonempty ↥(C : Set V) := ⟨⟨a₀, ha0⟩⟩
  have hwalk_in : ∀ (x y : V) (hx : G.Reachable a₀ x) (p : G.Walk x y),
      (G.induce (C : Set V)).Reachable ⟨x, by simp [C, hx]⟩
        ⟨y, by simp [C]; exact hx.trans ⟨p⟩⟩ := by
    intro x y hx p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w hadj rest ih =>
      have hv : G.Reachable a₀ v := hx.trans hadj.reachable
      have hstep : (G.induce (C : Set V)).Adj ⟨u, by simp [C, hx]⟩ ⟨v, by simp [C, hv]⟩ := hadj
      exact hstep.reachable.trans (ih hv)
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hu : G.Reachable a₀ u.val := (Finset.mem_filter.mp u.property).2
  have hv : G.Reachable a₀ v.val := (Finset.mem_filter.mp v.property).2
  rcases hu with ⟨pu⟩
  rcases hv with ⟨pv⟩
  have h1 := hwalk_in a₀ u.val (SimpleGraph.Reachable.refl a₀) pu
  have h2 := hwalk_in a₀ v.val (SimpleGraph.Reachable.refl a₀) pv
  exact h1.symm.trans h2

/-- Case 3 helper when `Q22 = A₂ ∩ B₂ = ∅` and `Q11, Q12, Q21` are all nonempty. -/
private lemma case3_of_Q22_empty [Fintype V] [DecidableEq V] [Nonempty V]
    (labels : Sym2 V → Finset ℕ) (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    (hnc2 : ¬ (layerGraph labels 2).Connected)
    (A₁ A₂ B₁ B₂ : Finset V)
    (hAdisj : Disjoint A₁ A₂) (hAuniv : A₁ ∪ A₂ = Finset.univ)
    (_hBdisj : Disjoint B₁ B₂) (hBuniv : B₁ ∪ B₂ = Finset.univ)
    (hAcut : ∀ u ∈ A₁, ∀ v ∈ A₂, 1 ∉ labels s(u, v))
    (hBcut : ∀ u ∈ B₁, ∀ v ∈ B₂, 3 ∉ labels s(u, v))
    (_hQ11 : (A₁ ∩ B₁).Nonempty) (hQ12 : (A₁ ∩ B₂).Nonempty) (hQ21 : (A₂ ∩ B₁).Nonempty)
    (hQ22 : A₂ ∩ B₂ = ∅) :
    ∃ X Cbig Q12 Q21 : Finset V,
      X.Nonempty ∧ Q12.Nonempty ∧ Q21.Nonempty ∧
      Disjoint X Cbig ∧ X ∪ Cbig = Finset.univ ∧
      Q12 ⊆ Cbig ∧ Q21 ⊆ Cbig ∧ Disjoint Q12 Q21 ∧
      ((layerGraph labels 2).induce (Cbig : Set V)).Connected ∧
      (∀ u ∈ Q21, ∀ v ∉ Q21, 1 ∉ labels s(u, v)) ∧
      (∀ u ∈ X, ∀ v ∈ Q12, labels s(u, v) = {1}) ∧
      (∀ u ∈ Q12, ∀ v ∈ Q21, labels s(u, v) = {2}) ∧
      (∀ u ∈ X, ∀ v ∈ Q21, labels s(u, v) = {3}) := by
  classical
  let Q12 := A₁ ∩ B₂
  let Q21 := A₂ ∩ B₁
  have hQ12Q21_disj : Disjoint Q12 Q21 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hx2).1
  have hQ12Q21_lbl : ∀ u ∈ Q12, ∀ v ∈ Q21, labels s(u, v) = {2} := by
    intro u hu v hv
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hQ12Q21_disj hu (h ▸ hv)
    have h1 : 1 ∉ labels s(u, v) := hAcut u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
    have h3 : 3 ∉ labels s(u, v) := by
      rw [Sym2.eq_swap]; exact hBcut v (Finset.mem_inter.mp hv).2 u (Finset.mem_inter.mp hu).2
    exact labels_eq_singleton_2 hValid hLife huv h1 h3
  rcases hQ12 with ⟨a₀, ha₀⟩
  let Cbig := Finset.univ.filter (fun u => (layerGraph labels 2).Reachable a₀ u)
  let X := Finset.univ \ Cbig
  have hXne : X.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnc2
    refine SimpleGraph.Connected.mk fun u w => ?_
    have hu : (layerGraph labels 2).Reachable a₀ u := by
      by_contra hnu
      have : u ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [Cbig, hnu]⟩
      rw [hemp] at this; exact Finset.notMem_empty u this
    have hw : (layerGraph labels 2).Reachable a₀ w := by
      by_contra hnw
      have : w ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [Cbig, hnw]⟩
      rw [hemp] at this; exact Finset.notMem_empty w this
    exact hu.symm.trans hw
  have hQ12_sub : Q12 ⊆ Cbig := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    exact complete_bipartite_reachable ⟨a₀, ha₀⟩ hQ21 hQ12Q21_disj
      (fun x hx y hy => by rw [hQ12Q21_lbl x hx y hy]; simp)
      (Finset.mem_union_left _ ha₀) (Finset.mem_union_left _ hu)
  have hQ21_sub : Q21 ⊆ Cbig := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    exact complete_bipartite_reachable ⟨a₀, ha₀⟩ hQ21 hQ12Q21_disj
      (fun x hx y hy => by rw [hQ12Q21_lbl x hx y hy]; simp)
      (Finset.mem_union_left _ ha₀) (Finset.mem_union_right _ hv)
  have hQ21_eq_A2 : Q21 = A₂ := by
    ext x
    constructor
    · intro hx; exact (Finset.mem_inter.mp hx).1
    · intro hx
      have hxB : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hxB with hxB1 | hxB2
      · exact Finset.mem_inter.mpr ⟨hx, hxB1⟩
      · exfalso
        have : x ∈ A₂ ∩ B₂ := Finset.mem_inter.mpr ⟨hx, hxB2⟩
        rw [hQ22] at this; exact Finset.notMem_empty x this
  have hX_sub_Q11 : ∀ u ∈ X, u ∈ A₁ ∧ u ∈ B₁ := by
    intro u hu
    have hu_notC : u ∉ Cbig := (Finset.mem_sdiff.mp hu).2
    have huA : u ∈ A₁ ∪ A₂ := by rw [hAuniv]; exact Finset.mem_univ u
    have huB : u ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ u
    have huA1 : u ∈ A₁ := by
      rcases Finset.mem_union.mp huA with h | h
      · exact h
      · exact absurd (hQ21_sub (hQ21_eq_A2 ▸ h)) hu_notC
    have huB1 : u ∈ B₁ := by
      rcases Finset.mem_union.mp huB with h | h
      · exact h
      · exact absurd (hQ12_sub (Finset.mem_inter.mpr ⟨huA1, h⟩)) hu_notC
    exact ⟨huA1, huB1⟩
  have hno2_XC : ∀ u ∈ X, ∀ v ∈ Cbig, 2 ∉ labels s(u, v) := by
    intro u hu v hv h2
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hv)
    have hadj : (layerGraph labels 2).Adj v u := ⟨huv.symm, by rwa [Sym2.eq_swap]⟩
    have hr : (layerGraph labels 2).Reachable a₀ u :=
      (Finset.mem_filter.mp hv).2.trans hadj.reachable
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr⟩)
  refine ⟨X, Cbig, Q12, Q21, hXne, ⟨a₀, ha₀⟩, hQ21, Finset.sdiff_disjoint,
    by ext x; simp [X], hQ12_sub, hQ21_sub, hQ12Q21_disj,
    reachable_filter_induce_connected (layerGraph labels 2) a₀, ?_, ?_, hQ12Q21_lbl, ?_⟩
  · intro u hu v hv
    rw [hQ21_eq_A2] at hu hv
    have hvA1 : v ∈ A₁ := by
      have : v ∈ A₁ ∪ A₂ := by rw [hAuniv]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp this with h | h
      · exact h
      · exact absurd h hv
    rw [Sym2.eq_swap]
    exact hAcut v hvA1 u hu
  · intro u hu v hv
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hu).2 (hQ12_sub (h ▸ hv))
    have h2 : 2 ∉ labels s(u, v) := hno2_XC u hu v (hQ12_sub hv)
    have h3 : 3 ∉ labels s(u, v) := hBcut u (hX_sub_Q11 u hu).2 v (Finset.mem_inter.mp hv).2
    exact labels_eq_singleton_1 hValid hLife huv h2 h3
  · intro u hu v hv
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hu).2 (hQ21_sub (h ▸ hv))
    have h1 : 1 ∉ labels s(u, v) := hAcut u (hX_sub_Q11 u hu).1 v (Finset.mem_inter.mp hv).1
    have h2 : 2 ∉ labels s(u, v) := hno2_XC u hu v (hQ21_sub hv)
    exact labels_eq_singleton_3 hValid hLife huv h1 h2

/-- Proof of Theorem 1 (`three_layer_trichotomy`). -/
theorem three_layer_trichotomy_proof [Fintype V] [DecidableEq V] [Nonempty V]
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
  by_cases hc1 : (layerGraph labels 1).Connected
  · exact Or.inl (Or.inl hc1)
  by_cases hc2 : (layerGraph labels 2).Connected
  · exact Or.inl (Or.inr (Or.inl hc2))
  by_cases hc3 : (layerGraph labels 3).Connected
  · exact Or.inl (Or.inr (Or.inr hc3))
  right
  rcases exists_cut_of_not_connected labels 1 hc1 with ⟨A₁, A₂, hA1, hA2, hAdisj, hAuniv, hAcut⟩
  rcases exists_cut_of_not_connected labels 3 hc3 with ⟨B₁, B₂, hB1, hB2, hBdisj, hBuniv, hBcut⟩
  have hAcut' : ∀ u ∈ A₂, ∀ v ∈ A₁, 1 ∉ labels s(u, v) := fun u hu v hv => by
    rw [Sym2.eq_swap]; exact hAcut v hv u hu
  have hBcut' : ∀ u ∈ B₂, ∀ v ∈ B₁, 3 ∉ labels s(u, v) := fun u hu v hv => by
    rw [Sym2.eq_swap]; exact hBcut v hv u hu
  let Q11 := A₁ ∩ B₁
  let Q12 := A₁ ∩ B₂
  let Q21 := A₂ ∩ B₁
  let Q22 := A₂ ∩ B₂
  have hpart : ∀ v : V,
      (v ∈ Q11 ∧ v ∉ Q12 ∧ v ∉ Q21 ∧ v ∉ Q22) ∨
      (v ∉ Q11 ∧ v ∈ Q12 ∧ v ∉ Q21 ∧ v ∉ Q22) ∨
      (v ∉ Q11 ∧ v ∉ Q12 ∧ v ∈ Q21 ∧ v ∉ Q22) ∨
      (v ∉ Q11 ∧ v ∉ Q12 ∧ v ∉ Q21 ∧ v ∈ Q22) := by
    intro v
    have hvA : v ∈ A₁ ∪ A₂ := by rw [hAuniv]; exact Finset.mem_univ v
    have hvB : v ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hvA with h1 | h2 <;> rcases Finset.mem_union.mp hvB with k1 | k2
    · left
      have hnA2 : v ∉ A₂ := Finset.disjoint_left.mp hAdisj h1
      have hnB2 : v ∉ B₂ := Finset.disjoint_left.mp hBdisj k1
      simp [Q11, Q12, Q21, Q22, h1, k1, hnA2, hnB2]
    · right; left
      have hnA2 : v ∉ A₂ := Finset.disjoint_left.mp hAdisj h1
      have hnB1 : v ∉ B₁ := Finset.disjoint_right.mp hBdisj k2
      simp [Q11, Q12, Q21, Q22, h1, k2, hnA2, hnB1]
    · right; right; left
      have hnA1 : v ∉ A₁ := Finset.disjoint_right.mp hAdisj h2
      have hnB2 : v ∉ B₂ := Finset.disjoint_left.mp hBdisj k1
      simp [Q11, Q12, Q21, Q22, h2, k1, hnA1, hnB2]
    · right; right; right
      have hnA1 : v ∉ A₁ := Finset.disjoint_right.mp hAdisj h2
      have hnB1 : v ∉ B₁ := Finset.disjoint_right.mp hBdisj k2
      simp [Q11, Q12, Q21, Q22, h2, k2, hnA1, hnB1]
  have hQ11Q22_lbl : ∀ u ∈ Q11, ∀ v ∈ Q22, labels s(u, v) = {2} := by
    intro u hu v hv
    have huv : u ≠ v := fun h =>
      Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hu).1 (h ▸ (Finset.mem_inter.mp hv).1)
    exact labels_eq_singleton_2 hValid hLife huv
      (hAcut u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
      (hBcut u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
  have hQ12Q21_lbl : ∀ u ∈ Q12, ∀ v ∈ Q21, labels s(u, v) = {2} := by
    intro u hu v hv
    have huv : u ≠ v := fun h =>
      Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hu).1 (h ▸ (Finset.mem_inter.mp hv).1)
    exact labels_eq_singleton_2 hValid hLife huv
      (hAcut u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
      (hBcut' u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
  by_cases h11 : Q11.Nonempty <;> by_cases h12 : Q12.Nonempty <;>
    by_cases h21 : Q21.Nonempty <;> by_cases h22 : Q22.Nonempty
  · -- All 4 quadrants nonempty: Case 2!
    left
    have hdisj1 : Disjoint Q11 Q22 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hx2).1
    have hdisj2 : Disjoint Q12 Q21 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hx2).1
    have hno2_diag : ∀ u ∈ Q11 ∪ Q22, ∀ v ∈ Q12 ∪ Q21, 2 ∉ labels s(u, v) := by
      intro u hu v hv h2
      apply hc2
      have huv : u ≠ v := by
        rintro rfl
        rcases hpart u with ⟨_, h1, h2', _⟩ | ⟨h1, _, _, h2'⟩ | ⟨h1, _, _, h2'⟩ | ⟨_, h1, h2', _⟩ <;>
          simp_all
      have hadj : (layerGraph labels 2).Adj u v := ⟨huv, h2⟩
      refine ⟨fun x y => ?_⟩
      have hx_or : x ∈ Q11 ∪ Q22 ∨ x ∈ Q12 ∪ Q21 := by
        rcases hpart x with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> simp [h]
      have hy_or : y ∈ Q11 ∪ Q22 ∨ y ∈ Q12 ∪ Q21 := by
        rcases hpart y with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> simp [h]
      have hR1 : ∀ a ∈ Q11 ∪ Q22, ∀ b ∈ Q11 ∪ Q22, (layerGraph labels 2).Reachable a b :=
        fun a ha b hb => complete_bipartite_reachable h11 h22 hdisj1
          (fun p hp q hq => by rw [hQ11Q22_lbl p hp q hq]; simp) ha hb
      have hR2 : ∀ a ∈ Q12 ∪ Q21, ∀ b ∈ Q12 ∪ Q21, (layerGraph labels 2).Reachable a b :=
        fun a ha b hb => complete_bipartite_reachable h12 h21 hdisj2
          (fun p hp q hq => by rw [hQ12Q21_lbl p hp q hq]; simp) ha hb
      rcases hx_or with hx1 | hx2 <;> rcases hy_or with hy1 | hy2
      · exact hR1 x hx1 y hy1
      · exact (hR1 x hx1 u hu).trans (hadj.reachable.trans (hR2 v hv y hy2))
      · exact (hR2 x hx2 v hv).trans (hadj.symm.reachable.trans (hR1 u hu y hy1))
      · exact hR2 x hx2 y hy2
    refine ⟨Q11, Q12, Q21, Q22, h11, h12, h21, h22, hpart, ?_, ?_, hQ11Q22_lbl, hQ12Q21_lbl, ?_, ?_⟩
    · intro u hu v hv
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.mp hBdisj (Finset.mem_inter.mp hu).2 (h ▸ (Finset.mem_inter.mp hv).2)
      exact labels_eq_singleton_1 hValid hLife huv
        (hno2_diag u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv))
        (hBcut u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
    · intro u hu v hv
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.mp hBdisj (Finset.mem_inter.mp hu).2 (h ▸ (Finset.mem_inter.mp hv).2)
      exact labels_eq_singleton_1 hValid hLife huv
        (by rw [Sym2.eq_swap]; exact hno2_diag v (Finset.mem_union_right _ hv) u (Finset.mem_union_right _ hu))
        (hBcut u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
    · intro u hu v hv
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hu).1 (h ▸ (Finset.mem_inter.mp hv).1)
      exact labels_eq_singleton_3 hValid hLife huv
        (hAcut u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
        (hno2_diag u (Finset.mem_union_left _ hu) v (Finset.mem_union_right _ hv))
    · intro u hu v hv
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hu).1 (h ▸ (Finset.mem_inter.mp hv).1)
      exact labels_eq_singleton_3 hValid hLife huv
        (hAcut u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
        (by rw [Sym2.eq_swap]; exact hno2_diag v (Finset.mem_union_right _ hv) u (Finset.mem_union_left _ hu))
  · -- Q22 = ∅, others nonempty -> Case 3 directly!
    right
    exact case3_of_Q22_empty labels hValid hLife hc2 A₁ A₂ B₁ B₂
      hAdisj hAuniv hBdisj hBuniv hAcut hBcut h11 h12 h21 (Finset.not_nonempty_iff_eq_empty.mp h22)
  · -- Q21 = ∅, others nonempty -> swap B₁, B₂!
    right
    exact case3_of_Q22_empty labels hValid hLife hc2 A₁ A₂ B₂ B₁
      hAdisj hAuniv hBdisj.symm (by rw [Finset.union_comm]; exact hBuniv) hAcut hBcut'
      h12 h11 h22 (Finset.not_nonempty_iff_eq_empty.mp h21)
  · -- Q21 = ∅ ∧ Q22 = ∅ -> contradicts A₂ nonempty!
    exfalso; rcases hA2 with ⟨x, hx⟩
    have : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with hb1 | hb2
    · exact h21 ⟨x, Finset.mem_inter.mpr ⟨hx, hb1⟩⟩
    · exact h22 ⟨x, Finset.mem_inter.mpr ⟨hx, hb2⟩⟩
  · -- Q12 = ∅, others nonempty -> swap A₁, A₂!
    right
    exact case3_of_Q22_empty labels hValid hLife hc2 A₂ A₁ B₁ B₂
      hAdisj.symm (by rw [Finset.union_comm]; exact hAuniv) hBdisj hBuniv hAcut' hBcut
      h21 h22 h11 (Finset.not_nonempty_iff_eq_empty.mp h12)
  · -- Q12 = ∅ ∧ Q22 = ∅ -> contradicts B₂ nonempty!
    exfalso; rcases hB2 with ⟨x, hx⟩
    have : x ∈ A₁ ∪ A₂ := by rw [hAuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with ha1 | ha2
    · exact h12 ⟨x, Finset.mem_inter.mpr ⟨ha1, hx⟩⟩
    · exact h22 ⟨x, Finset.mem_inter.mpr ⟨ha2, hx⟩⟩
  · -- Q12 = ∅ ∧ Q21 = ∅ -> A₁ = Q11 and A₂ = Q22, so H₂ is connected!
    exfalso; apply hc2
    have hdisj1 : Disjoint Q11 Q22 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hx2).1
    refine ⟨fun x y => complete_bipartite_reachable h11 h22 hdisj1
      (fun p hp q hq => by rw [hQ11Q22_lbl p hp q hq]; simp) ?_ ?_⟩
    · rcases hpart x with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · exact Finset.mem_union_left _ h
      · exact absurd ⟨x, h⟩ h12
      · exact absurd ⟨x, h⟩ h21
      · exact Finset.mem_union_right _ h
    · rcases hpart y with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · exact Finset.mem_union_left _ h
      · exact absurd ⟨y, h⟩ h12
      · exact absurd ⟨y, h⟩ h21
      · exact Finset.mem_union_right _ h
  · -- Q12 = Q21 = Q22 = ∅ -> contradicts A₂ nonempty!
    exfalso; rcases hA2 with ⟨x, hx⟩
    have : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with hb1 | hb2
    · exact h21 ⟨x, Finset.mem_inter.mpr ⟨hx, hb1⟩⟩
    · exact h22 ⟨x, Finset.mem_inter.mpr ⟨hx, hb2⟩⟩
  · -- Q11 = ∅, others nonempty -> swap both A₁↔A₂ and B₁↔B₂!
    right
    exact case3_of_Q22_empty labels hValid hLife hc2 A₂ A₁ B₂ B₁
      hAdisj.symm (by rw [Finset.union_comm]; exact hAuniv)
      hBdisj.symm (by rw [Finset.union_comm]; exact hBuniv) hAcut' hBcut'
      h22 h21 h12 (Finset.not_nonempty_iff_eq_empty.mp h11)
  · -- Q11 = ∅ ∧ Q22 = ∅ -> A₁ = Q12 and A₂ = Q21, so H₂ is connected!
    exfalso; apply hc2
    have hdisj2 : Disjoint Q12 Q21 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hAdisj (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hx2).1
    refine ⟨fun x y => complete_bipartite_reachable h12 h21 hdisj2
      (fun p hp q hq => by rw [hQ12Q21_lbl p hp q hq]; simp) ?_ ?_⟩
    · rcases hpart x with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · exact absurd ⟨x, h⟩ h11
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
      · exact absurd ⟨x, h⟩ h22
    · rcases hpart y with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · exact absurd ⟨y, h⟩ h11
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
      · exact absurd ⟨y, h⟩ h22
  · -- Q11 = ∅ ∧ Q21 = ∅ -> contradicts B₁ nonempty!
    exfalso; rcases hB1 with ⟨x, hx⟩
    have : x ∈ A₁ ∪ A₂ := by rw [hAuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with ha1 | ha2
    · exact h11 ⟨x, Finset.mem_inter.mpr ⟨ha1, hx⟩⟩
    · exact h21 ⟨x, Finset.mem_inter.mpr ⟨ha2, hx⟩⟩
  · -- Q11 = Q21 = Q22 = ∅ -> contradicts A₂ nonempty!
    exfalso; rcases hA2 with ⟨x, hx⟩
    have : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with hb1 | hb2
    · exact h21 ⟨x, Finset.mem_inter.mpr ⟨hx, hb1⟩⟩
    · exact h22 ⟨x, Finset.mem_inter.mpr ⟨hx, hb2⟩⟩
  · -- Q11 = Q12 = ∅ -> contradicts A₁ nonempty!
    exfalso; rcases hA1 with ⟨x, hx⟩
    have : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with hb1 | hb2
    · exact h11 ⟨x, Finset.mem_inter.mpr ⟨hx, hb1⟩⟩
    · exact h12 ⟨x, Finset.mem_inter.mpr ⟨hx, hb2⟩⟩
  · -- Q11 = Q12 = Q22 = ∅ -> contradicts A₁ nonempty!
    exfalso; rcases hA1 with ⟨x, hx⟩
    have : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with hb1 | hb2
    · exact h11 ⟨x, Finset.mem_inter.mpr ⟨hx, hb1⟩⟩
    · exact h12 ⟨x, Finset.mem_inter.mpr ⟨hx, hb2⟩⟩
  · -- Q11 = Q12 = Q21 = ∅ -> contradicts A₁ nonempty!
    exfalso; rcases hA1 with ⟨x, hx⟩
    have : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with hb1 | hb2
    · exact h11 ⟨x, Finset.mem_inter.mpr ⟨hx, hb1⟩⟩
    · exact h12 ⟨x, Finset.mem_inter.mpr ⟨hx, hb2⟩⟩
  · -- All 4 empty -> contradicts A₁ nonempty!
    exfalso; rcases hA1 with ⟨x, hx⟩
    have : x ∈ B₁ ∪ B₂ := by rw [hBuniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp this with hb1 | hb2
    · exact h11 ⟨x, Finset.mem_inter.mpr ⟨hx, hb1⟩⟩
    · exact h12 ⟨x, Finset.mem_inter.mpr ⟨hx, hb2⟩⟩

end TemporalNCG
