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

public import TemporalNCG.Case3

/-!
# Price of Stability, Spanning-Tree Characterization, and Non-Terminal Elimination

Proves:
1. `pos_bound_lifetime_three_proof` (Theorem 4): Price of Stability strictly below 2
   for all finite complete multi-label lifetime-3 instances with `|V| ≥ 2` and `T ≠ ∅`.
2. `spanning_tree_iff_layer_connected_proof` (Theorem 5): For `T = Finset.univ` and
   lifetime `≤ 3`, a spanning-tree temporal spanner exists iff some single time-layer
   `c ∈ {1, 2, 3}` is connected.
3. `min_edge_nonterminal_elimination_proof` (Theorem 6): For arbitrary lifetime, any
   local Pure NE on `V \ {v}` lifts to a local Pure NE on `V` when `{v, w}` is the
   unique strict minimum-label edge and `v ∉ T`.
-/

@[expose] public section

namespace TemporalNCG

variable {V : Type*}

/-! ## 1. Theorem 4: Price of Stability Bound `< 2` -/

lemma pos_bound_lifetime_three_proof [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V)
    (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3)
    (hT : T.Nonempty) (hn : 2 ≤ Fintype.card V) :
    ∃ s : StrategyProfile V,
      IsLocalNE labels T s ∧
      IsGlobalNE labels T s ∧
      ∀ E : Finset (TimeEdge V), IsTerminalSpanner T E →
        socialCost s < 2 * E.card ∧ socialCost s ≤ E.card + T.card - 1 := by
  rcases exists_ne_lifetime_three_proof labels T hValid hLife hT with
    ⟨s, hloc, hglob, _, hle_k, hle_2n, hle2⟩
  refine ⟨s, hloc, hglob, fun E hSpan => ?_⟩
  have hE : Fintype.card V - 1 ≤ E.card := terminalSpanner_card_ge_proof T E hT hSpan
  have hk : 1 ≤ T.card := Finset.card_pos.mpr hT
  by_cases hn2 : Fintype.card V = 2
  · have hsc : socialCost s = 1 := by
      have := hle2 (by omega)
      omega
    omega
  · have h3 : 3 ≤ Fintype.card V := by omega
    have h1 := hle_k hn
    have h2 := hle_2n h3
    omega

/-! ## 2. Theorem 5: Sharp Spanning-Tree Characterization for `T = univ`, Lifetime `≤ 3` -/

/-- `uComps ∅` has cardinality `Fintype.card V`. -/
private lemma uComps_empty_card [Fintype V] [DecidableEq V] :
    (uComps (∅ : Finset (Sym2 V))).card = Fintype.card V := by
  unfold uComps
  rw [← Finset.card_univ, Finset.card_image_iff]
  · intro u _ v _ heq
    have h := uComp_eq_iff.mp heq
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
    · rfl
    · simp at hstep

/-- If every pair of vertices is connected in `F`, then `(uComps F).card = 1`. -/
private lemma uComps_card_one_of_connected [Fintype V] [DecidableEq V] [Nonempty V]
    {F : Finset (Sym2 V)} (hconn : ∀ u v : V, UReach F u v) :
    (uComps F).card = 1 := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have heq : uComps F = {uComp F r} := by
    ext C
    simp only [uComps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      exact uComp_eq_iff.mpr (hconn u r)
    · rintro rfl
      exact ⟨r, rfl⟩
  rw [heq, Finset.card_singleton]

/-- A temporal walk starting at `(a, t₀)` with `a ∉ B` and ending at `w ∈ B` must
cross from `V \ B` to `B` at some step with timestamp `≥ t₀`. -/
private lemma exists_enter_set_step {E : Finset (TimeEdge V)} {B : Set V} {t₀ : ℕ} {a w : V}
    (ha : a ∉ B) (hw : w ∈ B) (hr : ReachesFrom E t₀ a w) :
    ∃ p q : V, ∃ τ : ℕ, p ∉ B ∧ q ∈ B ∧ t₀ ≤ τ ∧ (s(p, q), τ) ∈ E := by
  rcases hr with ⟨t₁, hp⟩
  have hgen : ∀ x y : V × ℕ, Relation.ReflTransGen (TemporalStep E) x y →
      t₀ ≤ x.2 → x.1 ∉ B → y.1 ∈ B →
      ∃ p q : V, ∃ τ : ℕ, p ∉ B ∧ q ∈ B ∧ t₀ ≤ τ ∧ (s(p, q), τ) ∈ E := by
    intro x y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ hx hy; exact absurd hy hx
    | @head c d hstep hrest ih =>
      intro hc_le hcB hyB
      have hd_le : t₀ ≤ d.2 := le_trans hc_le hstep.1
      by_cases hdB : d.1 ∈ B
      · exact ⟨c.1, d.1, d.2, hcB, hdB, hd_le, hstep.2⟩
      · exact ih hd_le hdB hyB
  exact hgen (a, t₀) (w, t₁) hp le_rfl ha hw

lemma spanning_tree_iff_layer_connected_proof [Fintype V] [DecidableEq V] [Nonempty V]
    (labels : Sym2 V → Finset ℕ) (hValid : IsValidHost labels) (hLife : LifetimeLe labels 3) :
    (∃ E : Finset (TimeEdge V),
      IsGlobalStrategy labels E ∧
      IsTerminalSpanner Finset.univ E ∧
      E.card ≤ Fintype.card V - 1) ↔
    ((layerGraph labels 1).Connected ∨
     (layerGraph labels 2).Connected ∨
     (layerGraph labels 3).Connected) := by
  classical
  constructor
  · -- (⇒) Forward direction: every tree all-pairs temporal spanner is monochromatic!
    rintro ⟨E, hValidE, hSpan, hCard⟩
    by_cases hEempty : E = ∅
    · -- E = ∅ => Fintype.card V = 1 => layer 1 is trivially connected!
      left
      refine SimpleGraph.Connected.mk fun u v => ?_
      rcases hSpan u v (Finset.mem_univ v) with ⟨t₁, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨_, ⟨_, hmem⟩, _⟩
      · have huv : u = v := congrArg Prod.fst heq
        subst huv; exact SimpleGraph.Reachable.refl _
      · rw [hEempty] at hmem; simp at hmem
    · let F : Finset (Sym2 V) := E.image Prod.fst
      have hFconn : ∀ u v : V, UReach F u v := fun u v =>
        uReach_of_reaches (hSpan u v (Finset.mem_univ v))
      have hFcard_ge : Fintype.card V - 1 ≤ F.card := by
        have h1 := uComps_union_le (∅ : Finset (Sym2 V)) F
        rw [Finset.empty_union, uComps_empty_card, uComps_card_one_of_connected hFconn] at h1
        omega
      have hFcard_le : F.card ≤ E.card := Finset.card_image_le
      have hFcard_eq : F.card = Fintype.card V - 1 := by omega
      have hEFcard : F.card = E.card := by omega
      -- Prod.fst is injective on E: each underlying edge has a unique timestamp in E!
      have huniq_t : ∀ {e : Sym2 V} {t₁ t₂ : ℕ}, (e, t₁) ∈ E → (e, t₂) ∈ E → t₁ = t₂ := by
        intro e t₁ t₂ h1 h2
        have hinj := Finset.card_image_iff.mp hEFcard
        exact congrArg Prod.snd (hinj h1 h2 rfl)
      -- Every edge e ∈ F is a bridge: removing e disconnects its endpoints!
      have hbridge : ∀ {x y : V}, s(x, y) ∈ F → ¬ UReach (F.erase s(x, y)) x y := by
        intro x y hxy hreach
        have hstill : ∀ u v : V, UReach (F.erase s(x, y)) u v := by
          intro u v
          have huv := hFconn u v
          induction huv with
          | refl => exact .refl
          | @tail a b _ hstep ih =>
            by_cases heq : s(a, b) = s(x, y)
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ih.trans hreach
              · exact ih.trans (uReach_symm hreach)
            · exact ih.tail (Finset.mem_erase.mpr ⟨heq, hstep⟩)
        have h1 := uComps_union_le (∅ : Finset (Sym2 V)) (F.erase s(x, y))
        rw [Finset.empty_union, uComps_empty_card, uComps_card_one_of_connected hstill,
          Finset.card_erase_of_mem hxy] at h1
        have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨s(x, y), hxy⟩
        omega
      -- Adjacent edges in E must have equal timestamps!
      have hadj_le : ∀ {u v w : V} {t₁ t₂ : ℕ},
          (s(u, v), t₁) ∈ E → (s(v, w), t₂) ∈ E → s(u, v) ≠ s(v, w) → t₁ ≤ t₂ := by
        intro u v w t₁ t₂ h1 h2 hne
        have h1F : s(u, v) ∈ F := Finset.mem_image.mpr ⟨(s(u, v), t₁), h1, rfl⟩
        have h2F : s(v, w) ∈ F := Finset.mem_image.mpr ⟨(s(v, w), t₂), h2, rfl⟩
        let A : Finset V := uComp (F.erase s(u, v)) u
        let B : Set V := {z | UReach (F.erase s(v, w)) w z}
        have huA : u ∈ A := mem_uComp.mpr (uReach_refl _ _)
        have hvA : v ∉ A := fun h => hbridge h1F (mem_uComp.mp h)
        have hwA : w ∉ A := by
          intro hw
          have hvw_in : s(w, v) ∈ F.erase s(u, v) := by
            rw [Sym2.eq_swap (a := w) (b := v)]; exact Finset.mem_erase.mpr ⟨hne.symm, h2F⟩
          exact hvA (mem_uComp.mpr ((mem_uComp.mp hw).tail hvw_in))
        -- Every edge of E crossing A has underlying edge s(u, v), hence timestamp t₁!
        have hAcut : ∀ a ∈ A, ∀ b ∉ A, ∀ τ, (s(a, b), τ) ∈ E → t₁ ≤ τ := by
          intro a ha b hb τ hmem
          have habF : s(a, b) ∈ F := Finset.mem_image.mpr ⟨(s(a, b), τ), hmem, rfl⟩
          have heq : s(a, b) = s(u, v) := by
            by_contra hne_ab
            exact hb (mem_uComp.mpr ((mem_uComp.mp ha).tail (Finset.mem_erase.mpr ⟨hne_ab, habF⟩)))
          rw [heq] at hmem
          exact le_of_eq (huniq_t h1 hmem)
        rcases exists_cut_crossing_reachesFrom huA hwA hAcut
          (hSpan u w (Finset.mem_univ w)) with ⟨a, haA, hrf⟩
        -- Show a ∉ B: any walk in F.erase s(u, v) from u stays inside A, hence avoids {v, w},
        -- hence also lies in F.erase s(v, w)!
        have ha_reach_erase2 : UReach (F.erase s(v, w)) u a := by
          have hgen : ∀ z, UReach (F.erase s(u, v)) u z → UReach (F.erase s(v, w)) u z := by
            intro z huz
            induction huz with
            | refl => exact .refl
            | @tail x y hprev hstep ih =>
              have hxA : x ∈ A := mem_uComp.mpr hprev
              have hxy_ne : s(x, y) ≠ s(v, w) := by
                intro heq
                have hx_in : x ∈ s(v, w) := heq ▸ Sym2.mem_mk_left x y
                rcases Sym2.mem_iff.mp hx_in with rfl | rfl
                · exact hvA hxA
                · exact hwA hxA
              exact ih.tail (Finset.mem_erase.mpr ⟨hxy_ne, Finset.mem_of_mem_erase hstep⟩)
          exact hgen a (mem_uComp.mp haA)
        have ha_notB : a ∉ B := by
          intro haB
          have huw : UReach (F.erase s(v, w)) u w := ha_reach_erase2.trans (uReach_symm haB)
          have hvu_in : s(v, u) ∈ F.erase s(v, w) := by
            rw [Sym2.eq_swap (a := v) (b := u)]; exact Finset.mem_erase.mpr ⟨hne, h1F⟩
          exact hbridge h2F (Relation.ReflTransGen.head hvu_in huw)
        have hwB : w ∈ B := uReach_refl _ _
        rcases exists_enter_set_step ha_notB hwB hrf with ⟨p, q, τ, hpB, hqB, ht1_le, hmem⟩
        have hpqF : s(p, q) ∈ F := Finset.mem_image.mpr ⟨(s(p, q), τ), hmem, rfl⟩
        have hpq_eq : s(p, q) = s(v, w) := by
          by_contra hne_pq
          have hqp : s(q, p) ∈ F.erase s(v, w) := by
            rw [Sym2.eq_swap (a := q) (b := p)]; exact Finset.mem_erase.mpr ⟨hne_pq, hpqF⟩
          exact hpB (hqB.tail hqp)
        rw [hpq_eq] at hmem
        have hτ_eq : τ = t₂ := huniq_t hmem h2
        omega
      have hadj_eq : ∀ {u v w : V} {t₁ t₂ : ℕ},
          (s(u, v), t₁) ∈ E → (s(v, w), t₂) ∈ E → t₁ = t₂ := by
        intro u v w t₁ t₂ h1 h2
        by_cases hne : s(u, v) = s(v, w)
        · rw [hne] at h1; exact huniq_t h1 h2
        · have hle1 : t₁ ≤ t₂ := hadj_le h1 h2 hne
          have hle2 : t₂ ≤ t₁ := hadj_le (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
            (by rw [Sym2.eq_swap (a := w) (b := v), Sym2.eq_swap (a := v) (b := u)]; exact Ne.symm hne)
          omega
      -- Pick any edge (e₀, c) ∈ E; every edge in E has timestamp c!
      rcases Finset.nonempty_iff_ne_empty.mpr hEempty with ⟨⟨e₀, c⟩, he₀⟩
      have hsame_all : ∀ {a b : V} {t : ℕ}, (s(a, b), t) ∈ E → t = c := by
        -- Induct over Sym2 e₀ = s(r, r')
        have hr_ex : ∃ r r' : V, (s(r, r'), c) ∈ E := by
          induction e₀ using Sym2.ind with
          | _ r r' => exact ⟨r, r', he₀⟩
        rcases hr_ex with ⟨r, r', hrr'⟩
        have hsame_v : ∀ x : V, ∀ y t, (s(x, y), t) ∈ E → t = c := by
          intro x
          have hrx : UReach F r x := hFconn r x
          induction hrx with
          | refl =>
            intro y t hyt
            exact hadj_eq (by rw [Sym2.eq_swap]; exact hyt) hrr'
          | @tail p q _ hstep ih =>
            rcases Finset.mem_image.mp hstep with ⟨⟨e, tpq⟩, hmem, heq⟩
            simp only at heq; rw [heq] at hmem
            have htpq_c : tpq = c := ih q tpq hmem
            intro y t hqt
            exact (hadj_eq (by rw [Sym2.eq_swap]; exact hqt) (by rw [Sym2.eq_swap]; exact hmem)).trans htpq_c
        intro a b t hab
        exact hsame_v a b t hab
      have hconn_c : (layerGraph labels c).Connected := by
        refine SimpleGraph.Connected.mk fun u v => ?_
        have huv : UReach F u v := hFconn u v
        induction huv with
        | refl => exact SimpleGraph.Reachable.refl _
        | @tail a b _ hstep ih =>
          rcases Finset.mem_image.mp hstep with ⟨⟨e, t⟩, hmem, heq⟩
          simp only at heq; rw [heq] at hmem
          have htc : t = c := hsame_all hmem
          subst htc
          have hte := hValidE (s(a, b), t) hmem
          have hadj : (layerGraph labels t).Adj a b :=
            ⟨by simpa [Sym2.mk_isDiag_iff] using hte.1, hte.2⟩
          exact ih.trans hadj.reachable
      have hvalid0 := hValidE (e₀, c) he₀
      have hc1 : 1 ≤ c := hValid.2 e₀ c hvalid0.2
      have hc3 : c ≤ 3 := hLife e₀ hvalid0.1 c hvalid0.2
      have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases hc_cases with rfl | rfl | rfl
      · exact Or.inl hconn_c
      · exact Or.inr (Or.inl hconn_c)
      · exact Or.inr (Or.inr hconn_c)
  · -- (⇐) Backward direction: a connected single layer yields a spanning tree of size |V| - 1!
    intro hconn_or
    have htree_of_layer : ∀ c : ℕ, (layerGraph labels c).Connected →
        ∃ E : Finset (TimeEdge V),
          IsGlobalStrategy labels E ∧
          IsTerminalSpanner Finset.univ E ∧
          E.card ≤ Fintype.card V - 1 := by
      intro c hconn
      obtain ⟨r⟩ := ‹Nonempty V›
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
        ⟨dist, parent, _, hpar⟩
      let E : Finset (TimeEdge V) :=
        (Finset.univ.erase r).image (fun u => (s(u, parent u), c))
      refine ⟨E, ?_, ?_, ?_⟩
      · intro te hte
        rcases Finset.mem_image.mp hte with ⟨u, hu, rfl⟩
        rcases hpar u (Finset.mem_univ u) (Finset.mem_erase.mp hu).1 with ⟨_, hadj, _⟩
        exact ⟨by simp [Sym2.mk_isDiag_iff, hadj.1], hadj.2⟩
      · intro u t _
        refine reaches_of_reachesFrom (t := c) (reachesFrom_const_time_iff ?_)
        refine reaches_tree_between (U := Finset.univ) (root := r) (dist := dist) (parent := parent)
          ?_ (Finset.mem_univ u) (Finset.mem_univ t)
        intro x hx hxr
        rcases hpar x hx hxr with ⟨hpU, _, hpd⟩
        exact ⟨hpU, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxr, hx⟩), hpd⟩
      · calc E.card ≤ (Finset.univ.erase r).card := Finset.card_image_le
          _ = Fintype.card V - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    rcases hconn_or with h1 | h2 | h3
    · exact htree_of_layer 1 h1
    · exact htree_of_layer 2 h2
    · exact htree_of_layer 3 h3

/-! ## 3. Theorem 6: Minimum-Edge Non-Terminal Elimination (Arbitrary Lifetime) -/

/-- Lift a time-edge from `{x : V // x ≠ v}` to `V`. -/
private def liftEdge (v : V) (te : TimeEdge {x : V // x ≠ v}) : TimeEdge V :=
  (te.1.map Subtype.val, te.2)

private lemma liftEdge_injective (v : V) : Function.Injective (liftEdge v) := by
  intro ⟨e₁, t₁⟩ ⟨e₂, t₂⟩ h
  rcases Prod.mk.inj h with ⟨he, rfl⟩
  have he' : e₁ = e₂ := Sym2.map.injective Subtype.val_injective he
  rw [he']

private lemma not_mem_liftEdge (v : V) (te : TimeEdge {x : V // x ≠ v}) :
    v ∉ (liftEdge v te).1 := by
  intro hmem
  rcases Sym2.mem_map.mp hmem with ⟨x, _, hxv⟩
  exact x.property hxv

lemma min_edge_nonterminal_elimination_proof [Fintype V] [DecidableEq V]
    (labels : Sym2 V → Finset ℕ) (T : Finset V) (v w : V) (tStar : ℕ)
    (_hValid : IsValidHost labels) (_hSimple : IsSimpleHost labels)
    (hT : T.Nonempty) (hv : v ∉ T) (hvw : v ≠ w)
    (htMem : tStar ∈ labels s(v, w))
    (htMin : ∀ e : Sym2 V, ¬ e.IsDiag → e ≠ s(v, w) → ∀ t ∈ labels e, tStar < t)
    (s' : StrategyProfile {x : V // x ≠ v})
    (hNE' : IsLocalNE (restrictLabels labels v) (restrictTerminals T v) s') :
    IsLocalNE labels T (liftStrategy v w tStar s') := by
  classical
  let s := liftStrategy v w tStar s'
  have hs_v : s v = {(s(v, w), tStar)} := by simp [s, liftStrategy]
  have hs_ne : ∀ (u : V) (hu : u ≠ v), s u = (s' ⟨u, hu⟩).image (liftEdge v) := fun u hu => by
    simp only [s, liftStrategy, hu, ↓reduceDIte]; rfl
  -- 1. Local validity
  have hloc : ∀ u, IsLocalStrategy labels u (s u) := by
    intro u
    by_cases huv : u = v
    · subst u; rw [hs_v]
      simp only [IsLocalStrategy, IsGlobalStrategy, Finset.mem_singleton, forall_eq, IsTimeEdge]
      exact ⟨⟨by simp [Sym2.mk_isDiag_iff, hvw], htMem⟩, Sym2.mem_mk_left _ _⟩
    · rw [hs_ne u huv]
      have hloc' := hNE'.1 ⟨u, huv⟩
      refine ⟨fun te hte => ?_, fun te hte => ?_⟩
      · rcases Finset.mem_image.mp hte with ⟨te', hte', rfl⟩
        rcases hloc'.1 te' hte' with ⟨hnd, hlbl⟩
        refine ⟨?_, hlbl⟩
        rcases te' with ⟨e', τ⟩
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [liftEdge, Sym2.map_mk, Sym2.mk_isDiag_iff] at hnd ⊢
          exact fun h => hnd (Subtype.ext h)
      · rcases Finset.mem_image.mp hte with ⟨te', hte', rfl⟩
        exact Sym2.mem_map.mpr ⟨⟨u, huv⟩, hloc'.2 te' hte', rfl⟩
  -- Helper: every edge in createdEdges s' lifts into createdEdges s with timestamp > tStar
  have hlift_mem : ∀ {a b : {x : V // x ≠ v}} {τ : ℕ},
      (s(a, b), τ) ∈ createdEdges s' →
      (s(a.val, b.val), τ) ∈ createdEdges s ∧ tStar < τ := by
    intro a b τ hmem
    rcases mem_createdEdges_iff.mp hmem with ⟨z, hz⟩
    have hte' := (hNE'.1 z).1 _ hz
    have hnd : ¬ s(a.val, b.val).IsDiag := by
      simp only [Sym2.mk_isDiag_iff] at hte' ⊢
      exact fun h => hte'.1 (Subtype.ext h)
    have hne_vw : s(a.val, b.val) ≠ s(v, w) := by
      intro heq
      have : v ∈ s(a.val, b.val) := heq ▸ Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.mp this with h | h
      · exact a.property h.symm
      · exact b.property h.symm
    have hgt : tStar < τ := htMin s(a.val, b.val) hnd hne_vw τ hte'.2
    have hm : (s(a.val, b.val), τ) ∈ createdEdges s :=
      mem_createdEdges_iff.mpr ⟨z.val, by
        rw [hs_ne z.val z.property]
        exact Finset.mem_image.mpr ⟨(s(a, b), τ), hz, rfl⟩⟩
    exact ⟨hm, hgt⟩
  have hlift_walk : ∀ {a b : {x : V // x ≠ v}} {τ₁ : ℕ},
      Relation.ReflTransGen (TemporalStep (createdEdges s')) (a, 0) (b, τ₁) →
      ReachesFrom (createdEdges s) tStar a.val b.val := by
    intro a b τ₁ hp
    rcases Relation.ReflTransGen.cases_head hp with heq | ⟨⟨c, τc⟩, ⟨_, hstep⟩, hrest⟩
    · have hab : a = b := congrArg Prod.fst heq
      subst hab; exact reachesFrom_refl _ _ _
    · have h1 := hlift_mem hstep
      have hrest_lift : ∀ {p q : {x : V // x ≠ v} × ℕ},
          Relation.ReflTransGen (TemporalStep (createdEdges s')) p q →
          Relation.ReflTransGen (TemporalStep (createdEdges s)) (p.1.val, p.2) (q.1.val, q.2) := by
        intro p q hr
        induction hr with
        | refl => exact .refl
        | tail _ hs ih => exact ih.tail ⟨hs.1, (hlift_mem hs.2).1⟩
      exact reachesFrom_step (le_of_lt h1.2) h1.1 ⟨τ₁, hrest_lift hrest⟩
  -- 2. Terminal Spanner
  have hspan : IsTerminalSpanner T (createdEdges s) := by
    intro u t ht
    have htv : t ≠ v := fun h => hv (h ▸ ht)
    have htR : (⟨t, htv⟩ : {x : V // x ≠ v}) ∈ restrictTerminals T v := by
      simp [restrictTerminals, ht]
    by_cases huv : u = v
    · subst u
      rcases hNE'.2.1 ⟨w, hvw.symm⟩ ⟨t, htv⟩ htR with ⟨τ₁, hp⟩
      have he : (s(v, w), tStar) ∈ createdEdges s :=
        mem_createdEdges_iff.mpr ⟨v, by rw [hs_v]; simp⟩
      exact reaches_step he (hlift_walk hp)
    · rcases hNE'.2.1 ⟨u, huv⟩ ⟨t, htv⟩ htR with ⟨τ₁, hp⟩
      exact reaches_of_reachesFrom (hlift_walk hp)
  -- 3. Local NE stability
  refine ⟨hloc, hspan, fun u S' hS' hreach => ?_⟩
  change (s u).card ≤ S'.card
  by_cases huv : u = v
  · -- u = v: buys 1 edge; in G(s_{-v}) no edge touches v, so cannot reach any t₀ ∈ T!
    subst u
    refine ne_card_le_one (by rw [hs_v]; simp) ?_ hreach
    intro hall
    rcases hT with ⟨t₀, ht₀T⟩
    have ht₀v : t₀ ≠ v := fun h => hv (h ▸ ht₀T)
    have hnr : ¬ Reaches (createdEdges (Function.update s v ∅)) v t₀ := by
      refine not_reaches_of_closed (S := {v}) rfl (fun h => ht₀v h) ?_
      intro a b τ ha he; have hav : a = v := ha
      rcases mem_createdEdges_update_empty_iff.mp he with ⟨z, hzv, hz⟩
      rw [hs_ne z hzv] at hz
      rcases Finset.mem_image.mp hz with ⟨te', _, heq⟩
      have hv_not : v ∉ (liftEdge v te').1 := not_mem_liftEdge v te'
      have hv_in : v ∈ s(a, b) := hav ▸ Sym2.mem_mk_left a b
      exact absurd (congrArg Prod.fst heq ▸ hv_in) hv_not
    exact hnr (hall t₀ ht₀T)
  · -- u ≠ v: project S' by dropping edges incident to v!
    let E_dev := createdEdges (Function.update s u S')
    let E_no_v := E_dev.filter (fun te => v ∉ te.1)
    -- Every edge in E_dev is a valid host edge
    have hEdev_valid : ∀ te ∈ E_dev, IsTimeEdge labels te := by
      intro te hte
      rcases mem_createdEdges_iff.mp hte with ⟨z, hz⟩
      by_cases hzu : z = u
      · subst z; exact hS'.1 te (by simpa using hz)
      · exact (hloc z).1 te (by simpa [Function.update_of_ne hzu] using hz)
    -- Every edge in E_no_v has timestamp > tStar!
    have hEnov_gt : ∀ te ∈ E_no_v, tStar < te.2 := by
      intro te hte
      rcases Finset.mem_filter.mp hte with ⟨hEm, hnv⟩
      have hval := hEdev_valid te hEm
      have hne_vw : te.1 ≠ s(v, w) := fun h => hnv (h ▸ Sym2.mem_mk_left v w)
      exact htMin te.1 hval.1 hne_vw te.2 hval.2
    -- Key invariant on E_dev walks starting from (u, 0):
    -- If p.1 ≠ v then ∃ τ' ≤ p.2, walk in E_no_v from (u, 0) to (p.1, τ').
    -- If p.1 = v then u = w ∨ tStar < p.2.
    have hinv : ∀ p : V × ℕ, Relation.ReflTransGen (TemporalStep E_dev) (u, 0) p →
        (p.1 ≠ v → ∃ τ' ≤ p.2, Relation.ReflTransGen (TemporalStep E_no_v) (u, 0) (p.1, τ')) ∧
        (p.1 = v → u = w ∨ tStar < p.2) := by
      intro p hp
      induction hp with
      | refl =>
        exact ⟨fun _ => ⟨0, le_rfl, .refl⟩, fun h => absurd h huv⟩
      | @tail p q _ hstep ih =>
        rcases p with ⟨a, τ₁⟩; rcases q with ⟨b, τ₂⟩
        rcases hstep with ⟨hle, hmem⟩
        by_cases hav : a = v
        · subst a
          have hinv_v : u = w ∨ tStar < τ₁ := ih.2 rfl
          by_cases hbv : b = v
          · subst b
            refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            rcases hinv_v with h | h
            · exact Or.inl h
            · exact Or.inr (lt_of_lt_of_le h hle)
          · refine ⟨fun _ => ?_, fun h => absurd h hbv⟩
            -- Leaving v to b ≠ v via (s(v, b), τ₂) ∈ E_dev: forces b = u!
            have hbu : b = u := by
              rcases mem_createdEdges_iff.mp hmem with ⟨z, hz⟩
              by_cases hzu : z = u
              · subst z
                have hzS' : (s(v, b), τ₂) ∈ S' := by simpa using hz
                have hu_in : u ∈ s(v, b) := hS'.2 _ hzS'
                rcases Sym2.mem_iff.mp hu_in with h | h
                · exact absurd h huv
                · exact h.symm
              · have hzsz : (s(v, b), τ₂) ∈ s z := by simpa [Function.update_of_ne hzu] using hz
                by_cases hzv : z = v
                · subst z
                  rw [hs_v, Finset.mem_singleton] at hzsz
                  rcases Prod.mk.inj hzsz with ⟨hp_eq, hτ_eq⟩
                  have hbw : b = w := eq_of_pair_eq_left hp_eq rfl
                  rcases hinv_v with huw | hgt
                  · exact hbw.trans huw.symm
                  · omega
                · rw [hs_ne z hzv] at hzsz
                  rcases Finset.mem_image.mp hzsz with ⟨te', _, heq⟩
                  exact absurd (congrArg Prod.fst heq ▸ Sym2.mem_mk_left v b) (not_mem_liftEdge v te')
            subst hbu
            exact ⟨0, Nat.zero_le _, .refl⟩
        · rcases ih.1 hav with ⟨τ', hτ'le, hwalk⟩
          by_cases hbv : b = v
          · subst b
            refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            by_cases huw : u = w
            · exact Or.inl huw
            · right
              by_cases heq_vw : s(a, v) = s(v, w)
              · have haw : a = w := eq_of_pair_eq_left (by rw [Sym2.eq_swap (a := v) (b := a)]; exact heq_vw) rfl
                -- Since a = w ≠ u, hwalk in E_no_v has ≥ 1 step, so tStar < τ' ≤ τ₁ ≤ τ₂!
                rcases Relation.ReflTransGen.cases_tail hwalk with heq | ⟨_, _, ⟨_, hlast⟩⟩
                · have h1 : a = u := congrArg Prod.fst heq; exact absurd (h1.symm.trans haw) huw
                · exact lt_of_lt_of_le (hEnov_gt _ hlast) (le_trans hτ'le hle)
              · have hval := hEdev_valid _ hmem
                exact htMin s(a, v) hval.1 heq_vw τ₂ hval.2
          · refine ⟨fun _ => ?_, fun h => absurd h hbv⟩
            have hnv : v ∉ s(a, b) := by
              simp [Sym2.mem_iff, Ne.symm hav, Ne.symm hbv]
            have hmem_nov : (s(a, b), τ₂) ∈ E_no_v := Finset.mem_filter.mpr ⟨hmem, hnv⟩
            exact ⟨τ₂, le_rfl, hwalk.tail ⟨le_trans hτ'le hle, hmem_nov⟩⟩
    -- Build the restricted local strategy S'_sub on {x // x ≠ v}
    let S'_sub : Finset (TimeEdge {x : V // x ≠ v}) :=
      (S'.filter (fun te => v ∉ te.1)).attach.image fun ⟨te, hte⟩ =>
        have hnv : v ∉ te.1 := (Finset.mem_filter.mp hte).2
        (te.1.pmap (fun x hx => ⟨x, fun h => hnv (h ▸ hx)⟩) (fun _ h => h), te.2)
    have hlift_sub : ∀ te' : TimeEdge {x : V // x ≠ v},
        te' ∈ S'_sub ↔ liftEdge v te' ∈ S' := by
      intro ⟨e', τ⟩
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨⟨⟨e, τ₀⟩, hmem⟩, _, heq⟩
        rcases Prod.mk.inj heq with ⟨he_eq, hτ_eq⟩
        dsimp only at he_eq hτ_eq
        have hS'm : (e, τ) ∈ S' := hτ_eq ▸ (Finset.mem_filter.mp hmem).1
        have hmap : (e'.map Subtype.val) = e := by
          rw [← he_eq]
          induction e using Sym2.ind with
          | _ x y => rfl
        simpa [liftEdge, hmap] using hS'm
      · intro h
        have hnv : v ∉ (liftEdge v (e', τ)).1 := not_mem_liftEdge v (e', τ)
        have hf : liftEdge v (e', τ) ∈ S'.filter (fun te => v ∉ te.1) :=
          Finset.mem_filter.mpr ⟨h, hnv⟩
        refine Finset.mem_image.mpr ⟨⟨liftEdge v (e', τ), hf⟩, Finset.mem_attach _ _, ?_⟩
        refine Prod.ext ?_ rfl
        induction e' using Sym2.ind with
        | _ x y => rfl
    have hS'_sub_loc : IsLocalStrategy (restrictLabels labels v) ⟨u, huv⟩ S'_sub := by
      refine ⟨fun te' hte' => ?_, fun te' hte' => ?_⟩
      · have hm : liftEdge v te' ∈ S' := (hlift_sub te').mp hte'
        rcases hS'.1 _ hm with ⟨hnd, hlbl⟩
        refine ⟨?_, hlbl⟩
        rcases te' with ⟨e', τ⟩
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [liftEdge, Sym2.map_mk, Sym2.mk_isDiag_iff] at hnd ⊢
          exact fun h => hnd (congrArg Subtype.val h)
      · have hm : liftEdge v te' ∈ S' := (hlift_sub te').mp hte'
        have hu_in : u ∈ (liftEdge v te').1 := hS'.2 _ hm
        rcases Sym2.mem_map.mp hu_in with ⟨x, hx, hxu⟩
        have hxeq : x = ⟨u, huv⟩ := Subtype.ext hxu
        exact hxeq ▸ hx
    -- Project any E_no_v edge into createdEdges (Function.update s' ⟨u, huv⟩ S'_sub)
    let E'_sub := createdEdges (Function.update s' ⟨u, huv⟩ S'_sub)
    have hproj_edge : ∀ {a b : {x : V // x ≠ v}} {τ : ℕ},
        (s(a.val, b.val), τ) ∈ E_no_v → (s(a, b), τ) ∈ E'_sub := by
      intro a b τ hmem
      have hEm : (s(a.val, b.val), τ) ∈ E_dev := (Finset.mem_filter.mp hmem).1
      rcases mem_createdEdges_iff.mp hEm with ⟨z, hz⟩
      by_cases hzu : z = u
      · subst z
        have hzS' : liftEdge v (s(a, b), τ) ∈ S' := by simpa [liftEdge] using hz
        exact mem_createdEdges_iff.mpr ⟨⟨u, huv⟩, by simpa using (hlift_sub _).mpr hzS'⟩
      · have hzsz : (s(a.val, b.val), τ) ∈ s z := by simpa [Function.update_of_ne hzu] using hz
        by_cases hzv : z = v
        · subst z
          rw [hs_v, Finset.mem_singleton] at hzsz
          have hfst : s(a.val, b.val) = s(v, w) := congrArg Prod.fst hzsz
          have hv_in : v ∈ s(a.val, b.val) := hfst ▸ Sym2.mem_mk_left v w
          exact absurd hv_in (Finset.mem_filter.mp hmem).2
        · rw [hs_ne z hzv] at hzsz
          rcases Finset.mem_image.mp hzsz with ⟨te', hte', heq⟩
          have hte_eq : te' = (s(a, b), τ) := liftEdge_injective v heq
          subst hte_eq
          have hne_sub : (⟨z, hzv⟩ : {x : V // x ≠ v}) ≠ ⟨u, huv⟩ :=
            fun h => hzu (congrArg Subtype.val h)
          exact mem_createdEdges_iff.mpr ⟨⟨z, hzv⟩, by
            simpa [Function.update_of_ne hne_sub] using hte'⟩
    have hproj_walk : ∀ p q : V × ℕ,
        Relation.ReflTransGen (TemporalStep E_no_v) p q →
        ∀ (hp : p.1 ≠ v) (hq : q.1 ≠ v),
          Relation.ReflTransGen (TemporalStep E'_sub) (⟨p.1, hp⟩, p.2) (⟨q.1, hq⟩, q.2) := by
      intro p q hr
      induction hr with
      | refl => intro hp hq; exact .refl
      | @tail c d _ hstep ih =>
        intro hp hd
        have hc : c.1 ≠ v := fun h =>
          (Finset.mem_filter.mp hstep.2).2 (h ▸ Sym2.mem_mk_left c.1 d.1)
        exact (ih hp hc).tail ⟨hstep.1, hproj_edge (a := ⟨c.1, hc⟩) (b := ⟨d.1, hd⟩) hstep.2⟩
    have hreach' : ReachesAllTerminals (restrictTerminals T v) E'_sub ⟨u, huv⟩ := by
      intro t ht
      have htT : t.val ∈ T := (Finset.mem_filter.mp ht).2
      rcases hreach t.val htT with ⟨τ₁, hp⟩
      rcases (hinv (t.val, τ₁) hp).1 t.property with ⟨τ', _, hwalk⟩
      exact ⟨τ', hproj_walk (u, 0) (t.val, τ') hwalk huv t.property⟩
    have hNE_le : (s' ⟨u, huv⟩).card ≤ S'_sub.card := hNE'.2.2 ⟨u, huv⟩ S'_sub hS'_sub_loc hreach'
    have hsu_card : (s u).card = (s' ⟨u, huv⟩).card := by
      rw [hs_ne u huv, Finset.card_image_of_injective _ (liftEdge_injective v)]
    have hS'_sub_le : S'_sub.card ≤ S'.card := by
      calc S'_sub.card ≤ (S'.filter (fun te => v ∉ te.1)).attach.card := Finset.card_image_le
        _ = (S'.filter (fun te => v ∉ te.1)).card := Finset.card_attach
        _ ≤ S'.card := Finset.card_filter_le _ _
    omega

end TemporalNCG
