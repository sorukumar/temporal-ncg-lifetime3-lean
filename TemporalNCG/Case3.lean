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

public import TemporalNCG.Case2
public import TemporalNCG.Trichotomy

/-!
# Case 3 and Complete Proof of `exists_ne_lifetime_three_proof`

Proves:
1. `exists_ne_case3`: Simultaneous local and global Pure NE for all Case 3
   decompositions `(X, Cbig, Q12, Q21)` via Subcases 3(a), 3(b), and 3(c).
2. `exists_ne_lifetime_three_proof`: Assembles `exists_ne_k1`, `three_layer_trichotomy_proof`,
   `exists_ne_case1`, `exists_ne_case2`, and `exists_ne_case3` into the complete proof
   of Theorem 2 (`exists_ne_lifetime_three`).
-/

@[expose] public section

namespace TemporalNCG

variable {V : Type*}

/-! ## 1. Subcase 3(a): `T ∩ X = ∅` -/

private lemma case3_a [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T X Cbig Q12 : Finset V}
    (hQ12 : Q12.Nonempty) (hXC_disj : Disjoint X Cbig) (hXC_univ : X ∪ Cbig = Finset.univ)
    (hQ12_sub : Q12 ⊆ Cbig)
    (hCbig_conn : ((layerGraph labels 2).induce (Cbig : Set V)).Connected)
    (hXQ12 : ∀ u ∈ X, ∀ v ∈ Q12, labels s(u, v) = {1})
    (hT : T.Nonempty) (hTsub : T ⊆ Cbig) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  rcases hT with ⟨r, hrT⟩
  have hrC : r ∈ Cbig := hTsub hrT
  rcases hQ12 with ⟨aStar, haStarQ12⟩
  have haStarC : aStar ∈ Cbig := hQ12_sub haStarQ12
  rcases exists_rooted_parent labels 2 Cbig r hrC hCbig_conn with ⟨dist, parent, hdist_r, hpar⟩
  have hmem_or : ∀ u : V, u ∈ X ∨ u ∈ Cbig := fun u =>
    Finset.mem_union.mp (hXC_univ ▸ Finset.mem_univ u)
  have hne_XC : ∀ {u v}, u ∈ X → v ∈ Cbig → u ≠ v := fun hu hv h =>
    Finset.disjoint_left.mp hXC_disj hu (h ▸ hv)
  have hC_notX : ∀ {u}, u ∈ Cbig → u ∉ X := fun hu h => Finset.disjoint_left.mp hXC_disj h hu
  let s : StrategyProfile V := fun u =>
    if u ∈ X then {(s(u, aStar), 1)}
    else if u = r then ∅
    else {(s(u, parent u), 2)}
  have hs_X : ∀ u ∈ X, s u = {(s(u, aStar), 1)} := fun u hu => by simp [s, hu]
  have hs_r : s r = ∅ := by simp [s, hC_notX hrC]
  have hs_C : ∀ u ∈ Cbig, u ≠ r → s u = {(s(u, parent u), 2)} := fun u hu hne => by
    simp [s, hC_notX hu, hne]
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hne_XC huX haStarC],
        by rw [hXQ12 u huX aStar haStarQ12]; simp⟩, Sym2.mem_mk_left _ _⟩
    · by_cases h : u = r
      · subst u; rw [hs_r]; simp [IsLocalStrategy, IsGlobalStrategy]
      · rw [hs_C u huC h]
        rcases hpar u huC h with ⟨_, hadj, _⟩
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hadj.1], hadj.2⟩, Sym2.mem_mk_left _ _⟩
  have howner : ∀ u te, te ∈ s u →
      (u ∈ X ∧ te = (s(u, aStar), 1)) ∨
      (u ∈ Cbig ∧ u ≠ r ∧ te = (s(u, parent u), 2)) := by
    intro u te hte
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX, Finset.mem_singleton] at hte; exact Or.inl ⟨huX, hte⟩
    · by_cases h : u = r
      · subst u; rw [hs_r] at hte; simp at hte
      · rw [hs_C u huC h, Finset.mem_singleton] at hte; exact Or.inr ⟨huC, h, hte⟩
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases howner u te htu with ⟨huX, rfl⟩ | ⟨huC, hur, rfl⟩ <;>
    rcases howner v _ htv with ⟨hvX, heq⟩ | ⟨hvC, hvr, heq⟩
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (hne_XC huX haStarC)
    · have := congrArg Prod.snd heq; omega
    · have := congrArg Prod.snd heq; omega
    · by_contra huv
      exact parent_edge_ne (fun x hx hxr => (hpar x hx hxr).2.2)
        huC hur hvC hvr huv (congrArg Prod.fst heq)
  have hCbig_reach : ∀ u ∈ Cbig, ∀ v ∈ Cbig,
      ReachesFrom (createdEdges s) 2 u v := by
    intro u hu v hv
    refine reachesFrom_const_time_iff
      (reaches_tree_between (U := Cbig) (root := r) (dist := dist) (parent := parent) ?_ hu hv)
    intro x hx hxr
    rcases hpar x hx hxr with ⟨hpC, _, hpd⟩
    exact ⟨hpC, mem_createdEdges_iff.mpr ⟨x, by rw [hs_C x hx hxr]; simp⟩, hpd⟩
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    have htC : t ∈ Cbig := hTsub ht
    rcases hmem_or u with huX | huC
    · have he : (s(u, aStar), 1) ∈ createdEdges s :=
        mem_createdEdges_iff.mpr ⟨u, by rw [hs_X u huX]; simp⟩
      exact reaches_step he (reachesFrom_mono_time (by omega) (hCbig_reach aStar haStarC t htC))
    · exact reaches_of_reachesFrom (hCbig_reach u huC t htC)
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' _ hreach => ?_⟩
    rcases hmem_or u with huX | huC
    · refine ne_card_le_one (by rw [hs_X u huX]; simp) ?_ hreach
      intro hall
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u r := by
        refine not_reaches_of_closed (S := {u}) rfl (fun h => hne_XC huX hrC h.symm) ?_
        intro a b τ ha he; have ha_u : a = u := ha
        rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
        rcases howner v _ hv with ⟨_, heq⟩ | ⟨hvC, hvr, heq⟩
        · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
            (ha_u ▸ hne_XC huX haStarC)) id
        · have hpC := (hpar v hvC hvr).1
          exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hne_XC huX hvC)
            (ha_u ▸ hne_XC huX hpC)) id
      exact hnr (hall r hrT)
    · by_cases hur : u = r
      · subst u; rw [hs_r]; simp
      · refine ne_card_le_one (by rw [hs_C u huC hur]; simp) ?_ hreach
        intro hall
        let Sub := fun w => InSubtree Cbig r parent u w
        have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u r := by
          refine not_reaches_of_closed (S := {w | Sub w ∨ (Sub aStar ∧ w ∈ X)})
            (Or.inl (inSubtree_refl _ _ _ u))
            (by rintro (h | ⟨_, h⟩)
                · exact not_inSubtree_root hdist_r (fun x hx hxr => (hpar x hx hxr).2.2) huC hur h
                · exact hne_XC h hrC rfl) ?_
          intro a b τ ha he
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with ⟨hvX, heq⟩ | ⟨hvC, hvr, heq⟩
          · have hp : s(a, b) = s(v, aStar) := congrArg Prod.fst heq
            rcases ha with haSub | ⟨haStarSub, haX⟩
            · have haC : a ∈ Cbig := inSubtree_mem_U huC haSub
              have ha_eq : a = aStar := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact absurd h (hne_XC hvX haC).symm
                · exact h
              have hb_eq : b = v := eq_of_pair_eq_right hp ha_eq
              exact Or.inr ⟨ha_eq ▸ haSub, hb_eq ▸ hvX⟩
            · have ha_eq : a = v := by
                rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                · exact h
                · exact absurd h (hne_XC haX haStarC)
              have hb_eq : b = aStar := eq_of_pair_eq_left hp ha_eq
              exact Or.inl (hb_eq ▸ haStarSub)
          · have hp := congrArg Prod.fst heq
            have hpC := (hpar v hvC hvr).1
            rcases ha with haSub | ⟨_, haX⟩
            · have hiff := inSubtree_parent_iff (U := Cbig) (root := r) (parent := parent)
                hvC hvr hvu
              rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (hiff.mp haSub)
              · exact Or.inl (hiff.mpr haSub)
            · exact absurd (not_adj_of_ne hp (hne_XC haX hvC) (hne_XC haX hpC)) id
        exact hnr (hall r hrT)
  have hcost : socialCost s = Fintype.card V - 1 := by
    refine socialCost_erase_one s r (by rw [hs_r]; simp) fun u hur => ?_
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX]; simp
    · rw [hs_C u huC hur]; simp
  exact ⟨s, satisfiesMainBounds_of_tree ⟨r, hrT⟩ hloc hglob hdisj hcost⟩

/-! ## 2. Subcase 3(b): `T ∩ X ≠ ∅` and `T ∩ Cbig ⊆ {bStar}` -/

private lemma case3_b [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T X Cbig Q21 : Finset V} {bStar : V}
    (hXC_disj : Disjoint X Cbig) (hXC_univ : X ∪ Cbig = Finset.univ)
    (hQ21_sub : Q21 ⊆ Cbig) (hbStarQ21 : bStar ∈ Q21)
    (hCbig_conn : ((layerGraph labels 2).induce (Cbig : Set V)).Connected)
    (hXQ21 : ∀ u ∈ X, ∀ v ∈ Q21, labels s(u, v) = {3})
    (hT2 : 2 ≤ T.card) (hTX : (T ∩ X).Nonempty)
    (hTC_sub : T ∩ Cbig ⊆ {bStar}) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  have hbStarC : bStar ∈ Cbig := hQ21_sub hbStarQ21
  rcases hTX with ⟨t0, ht0⟩; rcases Finset.mem_inter.mp ht0 with ⟨ht0T, ht0X⟩
  rcases exists_rooted_parent labels 2 Cbig bStar hbStarC hCbig_conn with ⟨dist, parent, hdist_b, hpar⟩
  have hmem_or : ∀ u : V, u ∈ X ∨ u ∈ Cbig := fun u =>
    Finset.mem_union.mp (hXC_univ ▸ Finset.mem_univ u)
  have hne_XC : ∀ {u v}, u ∈ X → v ∈ Cbig → u ≠ v := fun hu hv h =>
    Finset.disjoint_left.mp hXC_disj hu (h ▸ hv)
  have hC_notX : ∀ {u}, u ∈ Cbig → u ∉ X := fun hu h => Finset.disjoint_left.mp hXC_disj h hu
  let s : StrategyProfile V := fun u =>
    if u ∈ X then {(s(u, bStar), 3)}
    else if u = bStar then ∅
    else {(s(u, parent u), 2)}
  have hs_X : ∀ u ∈ X, s u = {(s(u, bStar), 3)} := fun u hu => by simp [s, hu]
  have hs_b : s bStar = ∅ := by simp [s, hC_notX hbStarC]
  have hs_C : ∀ u ∈ Cbig, u ≠ bStar → s u = {(s(u, parent u), 2)} := fun u hu hne => by
    simp [s, hC_notX hu, hne]
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hne_XC huX hbStarC],
        by rw [hXQ21 u huX bStar hbStarQ21]; simp⟩, Sym2.mem_mk_left _ _⟩
    · by_cases h : u = bStar
      · subst u; rw [hs_b]; simp [IsLocalStrategy, IsGlobalStrategy]
      · rw [hs_C u huC h]
        rcases hpar u huC h with ⟨_, hadj, _⟩
        simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
        exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hadj.1], hadj.2⟩, Sym2.mem_mk_left _ _⟩
  have howner : ∀ u te, te ∈ s u →
      (u ∈ X ∧ te = (s(u, bStar), 3)) ∨
      (u ∈ Cbig ∧ u ≠ bStar ∧ te = (s(u, parent u), 2)) := by
    intro u te hte
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX, Finset.mem_singleton] at hte; exact Or.inl ⟨huX, hte⟩
    · by_cases h : u = bStar
      · subst u; rw [hs_b] at hte; simp at hte
      · rw [hs_C u huC h, Finset.mem_singleton] at hte; exact Or.inr ⟨huC, h, hte⟩
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases howner u te htu with ⟨huX, rfl⟩ | ⟨huC, hub, rfl⟩ <;>
    rcases howner v _ htv with ⟨hvX, heq⟩ | ⟨hvC, hvb, heq⟩
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (hne_XC huX hbStarC)
    · have := congrArg Prod.snd heq; omega
    · have := congrArg Prod.snd heq; omega
    · by_contra huv
      exact parent_edge_ne (fun x hx hxb => (hpar x hx hxb).2.2)
        huC hub hvC hvb huv (congrArg Prod.fst heq)
  have hfrom_b : ∀ t ∈ T, ReachesFrom (createdEdges s) 3 bStar t := by
    intro t ht
    rcases hmem_or t with htX | htC
    · have he : (s(bStar, t), 3) ∈ createdEdges s := by
        rw [Sym2.eq_swap]; exact mem_createdEdges_iff.mpr ⟨t, by rw [hs_X t htX]; simp⟩
      exact reachesFrom_edge le_rfl he
    · have htb : t = bStar := Finset.mem_singleton.mp (hTC_sub (Finset.mem_inter.mpr ⟨ht, htC⟩))
      subst htb; exact reachesFrom_refl _ _ _
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    rcases hmem_or u with huX | huC
    · have he : (s(u, bStar), 3) ∈ createdEdges s :=
        mem_createdEdges_iff.mpr ⟨u, by rw [hs_X u huX]; simp⟩
      exact reaches_step he (hfrom_b t ht)
    · have htree : Relation.ReflTransGen (fun a b => (s(a, b), 2) ∈ createdEdges s) u bStar :=
        (reaches_tree_to_root (U := Cbig) (root := bStar) (dist := dist) (parent := parent)
          (fun x hx hxb => let ⟨hpC, _, hpd⟩ := hpar x hx hxb
            ⟨hpC, mem_createdEdges_iff.mpr ⟨x, by rw [hs_C x hx hxb]; simp⟩, hpd⟩) huC).1
      exact reaches_of_reachesFrom (t := 2) (reachesFrom_same_time_trans
        (reachesFrom_const_time_of_path htree) (reachesFrom_mono_time (by omega) (hfrom_b t ht)))
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' _ hreach => ?_⟩
    rcases hmem_or u with huX | huC
    · refine ne_card_le_one (by rw [hs_X u huX]; simp) ?_ hreach
      intro hall
      -- Since 2 ≤ T.card, pick some terminal t1 ≠ u!
      have hex : ∃ t1 ∈ T, t1 ≠ u := by
        rcases Finset.one_lt_card.mp (by omega : 1 < T.card) with ⟨a, ha, b, hb, hab⟩
        by_cases hau : a = u
        · exact ⟨b, hb, fun h => hab (hau.trans h.symm)⟩
        · exact ⟨a, ha, hau⟩
      rcases hex with ⟨t1, ht1T, ht1u⟩
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u t1 := by
        refine not_reaches_of_closed (S := {u}) rfl (fun h => ht1u h) ?_
        intro a b τ ha he; have ha_u : a = u := ha
        rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
        rcases howner v _ hv with ⟨_, heq⟩ | ⟨hvC, hvb, heq⟩
        · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hvu.symm)
            (ha_u ▸ hne_XC huX hbStarC)) id
        · have hpC := (hpar v hvC hvb).1
          exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (ha_u ▸ hne_XC huX hvC)
            (ha_u ▸ hne_XC huX hpC)) id
      exact hnr (hall t1 ht1T)
    · by_cases hub : u = bStar
      · subst u; rw [hs_b]; simp
      · refine ne_card_le_one (by rw [hs_C u huC hub]; simp) ?_ hreach
        intro hall
        have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u t0 := by
          refine not_reaches_of_closed (S := {w | InSubtree Cbig bStar parent u w})
            (inSubtree_refl _ _ _ u)
            (fun h => hne_XC ht0X (inSubtree_mem_U huC h) rfl) ?_
          intro a b τ ha he
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with ⟨hvX, heq⟩ | ⟨hvC, hvb, heq⟩
          · have haC : a ∈ Cbig := inSubtree_mem_U huC ha
            have ha_neb : a ≠ bStar := fun h =>
              not_inSubtree_root hdist_b (fun x hx hxb => (hpar x hx hxb).2.2) huC hub (h ▸ ha)
            exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (hne_XC hvX haC).symm ha_neb) id
          · have hiff := inSubtree_parent_iff (U := Cbig) (root := bStar) (parent := parent)
              hvC hvb hvu
            rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hiff.mp ha
            · exact hiff.mpr ha
        exact hnr (hall t0 ht0T)
  have hcost : socialCost s = Fintype.card V - 1 := by
    refine socialCost_erase_one s bStar (by rw [hs_b]; simp) fun u hub => ?_
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX]; simp
    · rw [hs_C u huC hub]; simp
  exact ⟨s, satisfiesMainBounds_of_tree ⟨t0, ht0T⟩ hloc hglob hdisj hcost⟩

/-! ## 3. Subcase 3(c): `T ∩ X ≠ ∅` and `((T ∩ Cbig).erase bStar).Nonempty` -/

private lemma case3_c [Fintype V] [DecidableEq V]
    {labels : Sym2 V → Finset ℕ} {T X Cbig Q12 Q21 : Finset V} {bStar : V}
    (hValid : IsValidHost labels)
    (hX : X.Nonempty) (hQ12 : Q12.Nonempty) (hXC_disj : Disjoint X Cbig) (hXC_univ : X ∪ Cbig = Finset.univ)
    (hQ12_sub : Q12 ⊆ Cbig) (hQ21_sub : Q21 ⊆ Cbig) (hQ12Q21_disj : Disjoint Q12 Q21)
    (hbStarQ21 : bStar ∈ Q21)
    (hCbig_conn : ((layerGraph labels 2).induce (Cbig : Set V)).Connected)
    (hQ21_no1 : ∀ u ∈ Q21, ∀ v ∉ Q21, 1 ∉ labels s(u, v))
    (hXQ12 : ∀ u ∈ X, ∀ v ∈ Q12, labels s(u, v) = {1})
    (hXQ21 : ∀ u ∈ X, ∀ v ∈ Q21, labels s(u, v) = {3})
    (hTC_rest : ((T ∩ Cbig).erase bStar).Nonempty) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  classical
  rcases hQ12 with ⟨aStar, haStarQ12⟩
  have haStarC : aStar ∈ Cbig := hQ12_sub haStarQ12
  have hbStarC : bStar ∈ Cbig := hQ21_sub hbStarQ21
  rcases hTC_rest with ⟨tc, htc⟩
  rcases Finset.mem_erase.mp htc with ⟨htc_neb, htc_inter⟩
  rcases Finset.mem_inter.mp htc_inter with ⟨htcT, htcC⟩
  rcases exists_rooted_parent labels 2 Cbig tc htcC hCbig_conn with ⟨dist, parent, hdist_tc, hpar⟩
  have hmem_or : ∀ u : V, u ∈ X ∨ u ∈ Cbig := fun u =>
    Finset.mem_union.mp (hXC_univ ▸ Finset.mem_univ u)
  have hne_XC : ∀ {u v}, u ∈ X → v ∈ Cbig → u ≠ v := fun hu hv h =>
    Finset.disjoint_left.mp hXC_disj hu (h ▸ hv)
  have hC_notX : ∀ {u}, u ∈ Cbig → u ∉ X := fun hu h => Finset.disjoint_left.mp hXC_disj h hu
  have haStar_neb : aStar ≠ bStar := fun h =>
    Finset.disjoint_left.mp hQ12Q21_disj haStarQ12 (h ▸ hbStarQ21)
  let hubB : Finset (TimeEdge V) :=
    insert (s(bStar, parent bStar), 2) ((T ∩ X).image (fun x => (s(bStar, x), 3)))
  let s : StrategyProfile V := fun u =>
    if u ∈ X then {(s(u, aStar), 1)}
    else if u = tc then ∅
    else if u = bStar then hubB
    else {(s(u, parent u), 2)}
  have hs_X : ∀ u ∈ X, s u = {(s(u, aStar), 1)} := fun u hu => by simp [s, hu]
  have hs_tc : s tc = ∅ := by simp [s, hC_notX htcC]
  have hs_b : s bStar = hubB := by simp [s, hC_notX hbStarC, htc_neb.symm]
  have hs_C : ∀ u ∈ Cbig, u ≠ tc → u ≠ bStar → s u = {(s(u, parent u), 2)} := fun u hu h1 h2 => by
    simp [s, hC_notX hu, h1, h2]
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hne_XC huX haStarC],
        by rw [hXQ12 u huX aStar haStarQ12]; simp⟩, Sym2.mem_mk_left _ _⟩
    · by_cases h1 : u = tc
      · subst u; rw [hs_tc]; simp [IsLocalStrategy, IsGlobalStrategy]
      · by_cases h2 : u = bStar
        · subst u; rw [hs_b]
          rcases hpar bStar hbStarC htc_neb.symm with ⟨_, hadj, _⟩
          refine ⟨fun te hte => ?_, fun te hte => ?_⟩
          · rcases Finset.mem_insert.mp hte with rfl | himg
            · exact ⟨by simp [Sym2.mk_isDiag_iff, hadj.1], hadj.2⟩
            · rcases Finset.mem_image.mp himg with ⟨x, hx, rfl⟩
              have hxX : x ∈ X := (Finset.mem_inter.mp hx).2
              refine ⟨by simp [Sym2.mk_isDiag_iff, (hne_XC hxX hbStarC).symm], ?_⟩
              rw [Sym2.eq_swap, hXQ21 x hxX bStar hbStarQ21]; simp
          · rcases Finset.mem_insert.mp hte with rfl | himg
            · exact Sym2.mem_mk_left _ _
            · rcases Finset.mem_image.mp himg with ⟨x, _, rfl⟩; exact Sym2.mem_mk_left _ _
        · rw [hs_C u huC h1 h2]
          rcases hpar u huC h1 with ⟨_, hadj, _⟩
          simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
          exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hadj.1], hadj.2⟩, Sym2.mem_mk_left _ _⟩
  have howner : ∀ u te, te ∈ s u →
      (u ∈ X ∧ te = (s(u, aStar), 1)) ∨
      (u ∈ Cbig ∧ u ≠ tc ∧ te = (s(u, parent u), 2)) ∨
      (u = bStar ∧ ∃ x ∈ T ∩ X, te = (s(bStar, x), 3)) := by
    intro u te hte
    rcases hmem_or u with huX | huC
    · rw [hs_X u huX, Finset.mem_singleton] at hte; exact Or.inl ⟨huX, hte⟩
    · by_cases h1 : u = tc
      · subst u; rw [hs_tc] at hte; simp at hte
      · by_cases h2 : u = bStar
        · subst u; rw [hs_b] at hte
          rcases Finset.mem_insert.mp hte with rfl | himg
          · exact Or.inr (Or.inl ⟨hbStarC, htc_neb.symm, rfl⟩)
          · rcases Finset.mem_image.mp himg with ⟨x, hx, rfl⟩
            exact Or.inr (Or.inr ⟨rfl, x, hx, rfl⟩)
        · rw [hs_C u huC h1 h2, Finset.mem_singleton] at hte
          exact Or.inr (Or.inl ⟨huC, h1, hte⟩)
  have hdisj : PairwiseDisjointStrategies s := by
    refine pairwiseDisjoint_of_unique_owner fun u v te htu htv => ?_
    rcases howner u te htu with ⟨huX, rfl⟩ | ⟨huC, hutc, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;>
    rcases howner v _ htv with ⟨hvX, heq⟩ | ⟨hvC, hvtc, heq⟩ | ⟨rfl, _, _, heq⟩
    all_goals try (have := congrArg Prod.snd heq; omega)
    · rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with ⟨rfl, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (hne_XC huX haStarC)
    · by_contra huv
      exact parent_edge_ne (fun x hx hxr => (hpar x hx hxr).2.2)
        huC hutc hvC hvtc huv (congrArg Prod.fst heq)
    · rfl
  -- Terminal spanner
  have hCbig_tree : ∀ u ∈ Cbig, ∀ v ∈ Cbig,
      Relation.ReflTransGen (fun a b => (s(a, b), 2) ∈ createdEdges s) u v := by
    intro u hu v hv
    refine reaches_tree_between (U := Cbig) (root := tc) (dist := dist) (parent := parent) ?_ hu hv
    intro x hx hxtc
    rcases hpar x hx hxtc with ⟨hpC, _, hpd⟩
    refine ⟨hpC, mem_createdEdges_iff.mpr ⟨x, ?_⟩, hpd⟩
    by_cases hxb : x = bStar
    · subst hxb; rw [hs_b]; exact Finset.mem_insert_self _ _
    · rw [hs_C x hx hxtc hxb]; simp
  have hfrom_Cbig : ∀ u ∈ Cbig, ∀ t ∈ T, ReachesFrom (createdEdges s) 2 u t := by
    intro u hu t ht
    rcases hmem_or t with htX | htC
    · have h1 : Relation.ReflTransGen (TemporalStep (createdEdges s)) (u, 2) (bStar, 2) :=
        reachesFrom_const_time_of_path (hCbig_tree u hu bStar hbStarC)
      have he : (s(bStar, t), 3) ∈ createdEdges s :=
        mem_createdEdges_iff.mpr ⟨bStar, by
          rw [hs_b]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨ht, htX⟩))⟩
      exact reachesFrom_same_time_trans h1 (reachesFrom_edge (t' := 3) (by omega) he)
    · exact reachesFrom_const_time_iff (hCbig_tree u hu t htC)
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    rcases hmem_or u with huX | huC
    · have he : (s(u, aStar), 1) ∈ createdEdges s :=
        mem_createdEdges_iff.mpr ⟨u, by rw [hs_X u huX]; simp⟩
      exact reaches_step he (reachesFrom_mono_time (by omega) (hfrom_Cbig aStar haStarC t ht))
    · exact reaches_of_reachesFrom (hfrom_Cbig u huC t ht)
  -- Card of hubB
  have hhubB_card : (s bStar).card = (T ∩ X).card + 1 := by
    rw [hs_b, Finset.card_insert_of_notMem]
    · rw [card_image_edge (fun h => hne_XC (Finset.mem_inter.mp h).2 hbStarC rfl)]
    · intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩
      have := congrArg Prod.snd heq; omega
  -- Global NE
  have hglob : IsGlobalNE labels T s := by
    refine ⟨fun u => (hloc u).1, hspan, fun u S' hS' hreach => ?_⟩
    rcases hmem_or u with huX | huC
    · -- u ∈ X: buys 1 edge; only possible incident edge in G(s_{-u}) is (s(bStar, u), 3)
      refine ne_card_le_one (by rw [hs_X u huX]; simp) ?_ hreach
      intro hall
      let Bad : Set (V × ℕ) := {p |
        (p.2 = 0 ∧ p.1 = u) ∨ (p.2 = 3 ∧ (p.1 = bStar ∨ p.1 ∈ X))}
      have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u tc := by
        refine not_reaches_of_closed_time (S := Bad) (Or.inl ⟨rfl, rfl⟩) ?_ ?_
        · intro τ hmem
          rcases hmem with ⟨_, h⟩ | ⟨_, h | h⟩
          · exact hne_XC huX htcC h.symm
          · exact htc_neb h
          · exact hne_XC h htcC rfl
        · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
          rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
          rcases howner v _ hv with ⟨_, heq⟩ | ⟨hvC, hvtc, heq⟩ | ⟨rfl, x, hx, heq⟩
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ hvu.symm) (ha_u ▸ hne_XC huX haStarC)) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            have hpC := (hpar v hvC hvtc).1
            rcases hpa with ⟨_, ha_u⟩ | ⟨hτ3, _⟩
            · exact absurd (not_adj_of_ne hp (ha_u ▸ hne_XC huX hvC) (ha_u ▸ hne_XC huX hpC)) id
            · omega
          · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
            rcases mem_pair_right hp with hb | hb
            · exact Or.inr ⟨rfl, Or.inl hb⟩
            · exact Or.inr ⟨rfl, Or.inr (hb ▸ (Finset.mem_inter.mp hx).2)⟩
      exact hnr (hall tc htcT)
    · by_cases hutc : u = tc
      · subst u; rw [hs_tc]; simp
      · by_cases hub : u = bStar
        · -- u = bStar: global deviation bound `(T ∩ X).card + 1 ≤ S'.card`!
          subst u
          rw [hhubB_card]
          let S1 := S'.filter (fun te => ¬ (2 ≤ te.2))
          let S2 := S'.filter (fun te => 2 ≤ te.2)
          have hSsplit : S2.card + S1.card = S'.card := by
            have hd : Disjoint S2 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
            have hu : S2 ∪ S1 = S' := by ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
            rw [← Finset.card_union_of_disjoint hd, hu]
          by_cases hS1 : S1.Nonempty
          · -- S1 nonempty -> 1 ≤ S1.card, and global_hub_card_le_ge2 gives (T ∩ X).card ≤ S2.card!
            have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr hS1
            have hge2 : (T ∩ X).card ≤ S2.card := by
              refine global_hub_card_le_ge2 (fun a => (hloc a).1)
                (U := Q21) (B := Cbig) (targets := T ∩ X)
                hbStarQ21 hQ21_sub Finset.inter_subset_left
                (Finset.disjoint_left.mpr fun x hx hxC =>
                  hne_XC (Finset.mem_inter.mp hx).2 hxC rfl)
                (fun a ha b hb τ hτ => by
                  have h1 : 1 ≤ τ := hValid.2 s(a, b) τ hτ
                  have hne1 : τ ≠ 1 := fun h => hQ21_no1 a ha b hb (h ▸ hτ)
                  omega)
                ?_ hS' hreach
              intro a ha te hte hτ2 x hx
              rcases howner a te hte with ⟨_, rfl⟩ | ⟨haC, hatc, rfl⟩ | ⟨rfl, _, _, _⟩
              · simp at hτ2
              · rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact haC
                · exact (hpar a haC hatc).1
              · exact absurd rfl ha
            omega
          · -- S1 = ∅ -> every edge in S' has timestamp ≥ 2, so bStar has NO timestamp < 2 edge!
            have hS'ge2 : ∀ te ∈ S', 2 ≤ te.2 := by
              intro te hte; by_contra hlt
              exact hS1 ⟨te, Finset.mem_filter.mpr ⟨hte, hlt⟩⟩
            let E' := createdEdges (Function.update s bStar S')
            let E_other := createdEdges (Function.update s bStar ∅)
            let F₀ : Finset (Sym2 V) := (E_other.filter (fun te => 2 ≤ te.2)).image Prod.fst
            let F₁ : Finset (Sym2 V) := S2.image Prod.fst
            have hF₀_edge : ∀ e ∈ F₀, ∃ v ∈ Cbig, v ≠ tc ∧ v ≠ bStar ∧ e = s(v, parent v) := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨te, hte, rfl⟩
              rcases Finset.mem_filter.mp hte with ⟨hEm, hτ2⟩
              rcases mem_createdEdges_update_empty_iff.mp hEm with ⟨v, hvb, hv⟩
              rcases howner v te hv with ⟨_, rfl⟩ | ⟨hvC, hvtc, rfl⟩ | ⟨rfl, _, _, _⟩
              · simp at hτ2
              · exact ⟨v, hvC, hvtc, hvb, rfl⟩
              · exact absurd rfl hvb
            have hF₀_isol_X : ∀ x ∈ X, ∀ y : V, UReach F₀ x y → x = y := by
              intro x hxX y hr
              rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨b, hstep, _⟩
              · rfl
              · rcases hF₀_edge s(x, b) hstep with ⟨v, hvC, hvtc, _, heq⟩
                exact absurd (not_adj_of_ne heq (hne_XC hxX hvC)
                  (hne_XC hxX (hpar v hvC hvtc).1)) id
            have hF₀_sub_b : ∀ y : V, UReach F₀ bStar y → InSubtree Cbig tc parent bStar y := by
              intro y hr
              induction hr with
              | refl => exact inSubtree_refl _ _ _ bStar
              | @tail a b _ hstep ih =>
                rcases hF₀_edge s(a, b) hstep with ⟨v, hvC, hvtc, hvb, heq⟩
                have hiff := inSubtree_parent_iff (U := Cbig) (root := tc) (parent := parent)
                  hvC hvtc hvb
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hiff.mp ih
                · exact hiff.mpr ih
            have hreachesFrom2 : ∀ t : V, Reaches E' bStar t → ReachesFrom E' 2 bStar t := by
              intro t ⟨t₁, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with heq | ⟨⟨y, τ'⟩, ⟨_, hmem⟩, hrest⟩
              · have ht_eq : bStar = t := congrArg Prod.fst heq
                rw [← ht_eq]; exact reachesFrom_refl E' 2 bStar
              · have hτ'2 : 2 ≤ τ' := by
                  rcases mem_createdEdges_iff.mp hmem with ⟨v, hv⟩
                  by_cases hvb : v = bStar
                  · subst v
                    have hvS' : (s(bStar, y), τ') ∈ S' := by simpa using hv
                    exact hS'ge2 _ hvS'
                  · have hvsv : (s(bStar, y), τ') ∈ s v := by
                      simpa [Function.update_of_ne hvb] using hv
                    rcases howner v _ hvsv with ⟨hvX, heq⟩ | ⟨_, _, heq⟩ | ⟨rfl, _, _, _⟩
                    · exact absurd (not_adj_of_ne (congrArg Prod.fst heq) (hne_XC hvX hbStarC).symm
                        haStar_neb.symm) id
                    · have := congrArg Prod.snd heq; omega
                    · exact absurd rfl hvb
                exact reachesFrom_step hτ'2 hmem ⟨t₁, hrest⟩
            have hsubF : (E'.filter (fun te => 2 ≤ te.2)).image Prod.fst ⊆ F₀ ∪ F₁ := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨te, hte, rfl⟩
              rcases Finset.mem_filter.mp hte with ⟨hEm, hτ2⟩
              rcases mem_createdEdges_iff.mp hEm with ⟨v, hv⟩
              by_cases hvb : v = bStar
              · subst v
                have hvS' : te ∈ S' := by simpa using hv
                exact Finset.mem_union_right F₀
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hvS', hτ2⟩))
              · have hvsv : te ∈ s v := by simpa [Function.update_of_ne hvb] using hv
                exact Finset.mem_union_left F₁
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                    ⟨mem_createdEdges_update_empty_iff.mpr ⟨v, hvb, hvsv⟩, hτ2⟩))
            have hcard_ins : (insert tc (T ∩ X)).card ≤ F₁.card := by
              refine card_ge_of_merging_to_base F₀ F₁ bStar (insert tc (T ∩ X)) ?_ ?_ ?_
              · intro x hx hr
                rcases Finset.mem_insert.mp hx with hxtc | hxTX
                · rw [hxtc] at hr
                  exact not_inSubtree_root hdist_tc (fun z hz hzt => (hpar z hz hzt).2.2)
                    hbStarC htc_neb.symm (hF₀_sub_b tc hr)
                · exact hne_XC (Finset.mem_inter.mp hxTX).2 hbStarC
                    (hF₀_isol_X x (Finset.mem_inter.mp hxTX).2 bStar (uReach_symm hr))
              · intro x hx y hy hne hr
                rcases Finset.mem_insert.mp hx with hxtc | hxTX
                · rcases Finset.mem_insert.mp hy with hytc | hyTX
                  · exact hne (hxtc.trans hytc.symm)
                  · exact hne (hF₀_isol_X y (Finset.mem_inter.mp hyTX).2 x (uReach_symm hr)).symm
                · exact hne (hF₀_isol_X x (Finset.mem_inter.mp hxTX).2 y hr)
              · intro x hx
                have hxT : x ∈ T := by
                  rcases Finset.mem_insert.mp hx with rfl | hxTX
                  · exact htcT
                  · exact (Finset.mem_inter.mp hxTX).1
                exact uReach_mono hsubF
                  (uReach_of_reachesFrom_filter (hreachesFrom2 x (hreach x hxT)))
            have htc_not_TX : tc ∉ T ∩ X := fun h => hne_XC (Finset.mem_inter.mp h).2 htcC rfl
            rw [Finset.card_insert_of_notMem htc_not_TX] at hcard_ins
            have hF1le : F₁.card ≤ S2.card := Finset.card_image_le
            omega
        · -- u ∈ Cbig \ {tc, bStar}: buys 1 edge; cannot reach tc ∈ T in G(s_{-u})
          refine ne_card_le_one (by rw [hs_C u huC hutc hub]; simp) ?_ hreach
          intro hall
          let Sub := fun w => InSubtree Cbig tc parent u w
          let Bad : Set (V × ℕ) := {p |
            (p.2 ≤ 2 ∧ Sub p.1) ∨
            (p.2 ≤ 1 ∧ Sub aStar ∧ p.1 ∈ X) ∨
            (p.2 = 3 ∧ (p.1 = bStar ∨ p.1 ∈ X))}
          have hnr : ¬ Reaches (createdEdges (Function.update s u ∅)) u tc := by
            refine not_reaches_of_closed_time (S := Bad)
              (Or.inl ⟨by omega, inSubtree_refl _ _ _ u⟩) ?_ ?_
            · intro τ hmem
              rcases hmem with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h | h⟩
              · exact not_inSubtree_root hdist_tc (fun x hx hxr => (hpar x hx hxr).2.2) huC hutc h
              · exact hne_XC h htcC rfl
              · exact htc_neb h
              · exact hne_XC h htcC rfl
            · intro ⟨a, τ⟩ ⟨b, τ'⟩ hpa ⟨hle, he⟩
              rcases mem_createdEdges_update_empty_iff.mp he with ⟨v, hvu, hv⟩
              rcases howner v _ hv with ⟨hvX, heq⟩ | ⟨hvC, hvtc, heq⟩ | ⟨rfl, x, hx, heq⟩
              · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
                rcases hpa with ⟨_, haSub⟩ | ⟨_, haStarSub, haX⟩ | ⟨hτ3, _⟩
                · have haC : a ∈ Cbig := inSubtree_mem_U huC haSub
                  have ha_eq : a = aStar := by
                    rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                    · exact absurd h (hne_XC hvX haC).symm
                    · exact h
                  have hb_eq : b = v := eq_of_pair_eq_right hp ha_eq
                  exact Or.inr (Or.inl ⟨le_rfl, ha_eq ▸ haSub, hb_eq ▸ hvX⟩)
                · have ha_eq : a = v := by
                    rcases Sym2.mem_iff.mp (hp ▸ Sym2.mem_mk_left a b) with h | h
                    · exact h
                    · exact absurd h (hne_XC haX haStarC)
                  have hb_eq : b = aStar := eq_of_pair_eq_left hp ha_eq
                  exact Or.inl ⟨by omega, hb_eq ▸ haStarSub⟩
                · omega
              · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
                have hpC := (hpar v hvC hvtc).1
                rcases hpa with ⟨_, haSub⟩ | ⟨_, _, haX⟩ | ⟨hτ3, _⟩
                · have hiff := inSubtree_parent_iff (U := Cbig) (root := tc) (parent := parent)
                    hvC hvtc hvu
                  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨le_rfl, hiff.mp haSub⟩
                  · exact Or.inl ⟨le_rfl, hiff.mpr haSub⟩
                · exact absurd (not_adj_of_ne hp (hne_XC haX hvC) (hne_XC haX hpC)) id
                · omega
              · rcases Prod.mk.inj heq with ⟨hp, rfl⟩
                rcases mem_pair_right hp with hb | hb
                · exact Or.inr (Or.inr ⟨rfl, Or.inl hb⟩)
                · exact Or.inr (Or.inr ⟨rfl, Or.inr (hb ▸ (Finset.mem_inter.mp hx).2)⟩)
          exact hnr (hall tc htcT)
  -- Social cost bounds
  have hcost : socialCost s = Fintype.card V - 1 + (T ∩ X).card := by
    have h1 := socialCost_erase_two s htc_neb (fun u h1 h2 => by
      rcases hmem_or u with huX | huC
      · rw [hs_X u huX]; simp
      · rw [hs_C u huC h1 h2]; simp)
    rw [hs_tc, Finset.card_empty, add_zero, hhubB_card] at h1
    have hV2 : 2 ≤ Fintype.card V := by
      have hcard : ({tc, bStar} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_pair htc_neb] at hcard; exact hcard
    omega
  have hTX_lt_T : (T ∩ X).card + 1 ≤ T.card := by
    have hsub : insert tc (T ∩ X) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxTX
      · exact htcT
      · exact (Finset.mem_inter.mp hxTX).1
    have hnot : tc ∉ T ∩ X := fun h => hne_XC (Finset.mem_inter.mp h).2 htcC rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hle
    exact hle
  have hX_plus_2 : X.card + 2 ≤ Fintype.card V := by
    have hC2 : 2 ≤ Cbig.card := by
      have hsub : ({aStar, bStar} : Finset V) ⊆ Cbig := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
        · exact haStarC
        · rw [Finset.mem_singleton.mp h]; exact hbStarC
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair haStar_neb] at hle; exact hle
    have htot : X.card + Cbig.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hXC_disj, hXC_univ, Finset.card_univ]
    omega
  have hTX_le_X : (T ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hX
  have hn3 : 3 ≤ Fintype.card V := by omega
  refine ⟨s, isLocalNE_of_isGlobalNE hloc hglob, hglob, hdisj, ?_, ?_, ?_⟩
  · intro _; omega
  · intro _; omega
  · intro hn; omega

/-! ## 4. Main Case 3 Dispatcher and Complete Proof of Theorem 2 -/

/-- **Case 3 Main Theorem:** Every Case 3 decomposition with `2 ≤ T.card` admits a
simultaneous local and global Pure NE satisfying all main bounds. -/
lemma exists_ne_case3 [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T X Cbig Q12 Q21 : Finset V)
    (hValid : IsValidHost labels)
    (hX : X.Nonempty) (hQ12 : Q12.Nonempty) (hQ21 : Q21.Nonempty)
    (hXC_disj : Disjoint X Cbig) (hXC_univ : X ∪ Cbig = Finset.univ)
    (hQ12_sub : Q12 ⊆ Cbig) (hQ21_sub : Q21 ⊆ Cbig) (hQ12Q21_disj : Disjoint Q12 Q21)
    (hCbig_conn : ((layerGraph labels 2).induce (Cbig : Set V)).Connected)
    (hQ21_no1 : ∀ u ∈ Q21, ∀ v ∉ Q21, 1 ∉ labels s(u, v))
    (hXQ12 : ∀ u ∈ X, ∀ v ∈ Q12, labels s(u, v) = {1})
    (hXQ21 : ∀ u ∈ X, ∀ v ∈ Q21, labels s(u, v) = {3})
    (hT2 : 2 ≤ T.card) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hTX : (T ∩ X).Nonempty
  · -- Pick bStar ∈ T ∩ Q21 if nonempty, else arbitrary bStar ∈ Q21
    have hbStar_ex : ∃ bStar ∈ Q21, (T ∩ Q21).Nonempty → bStar ∈ T := by
      by_cases hTQ21 : (T ∩ Q21).Nonempty
      · rcases hTQ21 with ⟨b, hb⟩
        exact ⟨b, (Finset.mem_inter.mp hb).2, fun _ => (Finset.mem_inter.mp hb).1⟩
      · rcases hQ21 with ⟨b, hb⟩
        exact ⟨b, hb, fun h => absurd h hTQ21⟩
    rcases hbStar_ex with ⟨bStar, hbStarQ21, _⟩
    by_cases hrest : ((T ∩ Cbig).erase bStar).Nonempty
    · exact case3_c hValid hX hQ12 hXC_disj hXC_univ hQ12_sub hQ21_sub hQ12Q21_disj
        hbStarQ21 hCbig_conn hQ21_no1 hXQ12 hXQ21 hrest
    · refine case3_b hXC_disj hXC_univ hQ21_sub hbStarQ21 hCbig_conn hXQ21 hT2 hTX ?_
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hne
      exact hrest ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩⟩
  · refine case3_a hQ12 hXC_disj hXC_univ hQ12_sub hCbig_conn hXQ12 hT ?_
    intro x hx
    have hxU : x ∈ X ∪ Cbig := hXC_univ ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hxU with hxX | hxC
    · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, hxX⟩⟩ hTX
    · exact hxC

/-- **Proof of Theorem 2 (`exists_ne_lifetime_three`):**
Every finite complete multi-label temporal host graph with lifetime `≤ 3` and any
nonempty terminal set `T` admits a simultaneous local and global Pure NE with pairwise
disjoint strategies and tight social cost bounds. -/
lemma exists_ne_lifetime_three_proof [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V)
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3) (hT : T.Nonempty) :
    ∃ s : StrategyProfile V, SatisfiesMainBounds labels T s := by
  have : Nonempty V := ⟨hT.choose⟩
  by_cases hT1 : T.card = 1
  · exact exists_ne_k1 labels T hValid hT hT1
  · have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hT
    have hT2 : 2 ≤ T.card := by omega
    rcases three_layer_trichotomy_proof labels hValid hLife with
      (h1 | h2 | h3) |
      ⟨Q11, Q12, Q21, Q22, hQ⟩ |
      ⟨X, Cbig, Q12, Q21, hX, hQ12, hQ21, hXC_disj, hXC_univ, hQ12_sub, hQ21_sub,
       hQ12Q21_disj, hCbig_conn, hQ21_no1, hXQ12, _, hXQ21⟩
    · exact exists_ne_case1 labels T 1 hT h1
    · exact exists_ne_case1 labels T 2 hT h2
    · exact exists_ne_case1 labels T 3 hT h3
    · exact exists_ne_case2 labels T Q11 Q12 Q21 Q22 hQ hT2
    · exact exists_ne_case3 labels T X Cbig Q12 Q21 hValid hX hQ12 hQ21
        hXC_disj hXC_univ hQ12_sub hQ21_sub hQ12Q21_disj hCbig_conn hQ21_no1 hXQ12 hXQ21 hT2

end TemporalNCG
