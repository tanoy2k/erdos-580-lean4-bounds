import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Erdős 580, iteration 2: rooted peeling
Self-contained.  `namespace Erdos580` is copied verbatim from `certificate.lean` (needed parts only),
`namespace Erdos580B` verbatim from `threadB/FewNonleaves.lean`; `namespace Erdos580R` is new.
Headlines: `erdos_580_slope`, `erdos_580_five_seventeen`, `erdos_580_rooted_cubic`,
`erdos_580_bundle`, `erdos_580_large_bundle`.  See `AUDIT_BRIDGE.md`.
-/

namespace Erdos580

open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-! ## 1. Greedy extension -/

/-- `f` is injective and edge preserving on `S` (extra host edges are allowed). -/
def Good (T : SimpleGraph W) (G : SimpleGraph V) (S : Finset W) (f : W → V) : Prop :=
  Set.InjOn f S ∧ ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → G.Adj (f x) (f y)

omit [Fintype V] [Fintype W] in
theorem Good.extend {T : SimpleGraph W} {G : SimpleGraph V} {S : Finset W} {f : W → V}
    (h : Good T G S f) {x : W} (hx : x ∉ S) {w : V} (hw : w ∉ S.image f)
    (hadj : ∀ y ∈ S, T.Adj x y → G.Adj w (f y)) :
    Good T G (insert x S) (Function.update f x w) := by
  have hne : ∀ y ∈ S, y ≠ x := fun y hy e => hx (e ▸ hy)
  have hu : ∀ y ∈ S, Function.update f x w y = f y := fun y hy => by
    simp [Function.update_of_ne (hne y hy)]
  have hw' : ∀ y ∈ S, f y ≠ w := fun y hy e => hw (mem_image.2 ⟨y, hy, e⟩)
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_insert.1 (mem_coe.1 ha) with hax | ha' <;>
      rcases mem_insert.1 (mem_coe.1 hb) with hbx | hb'
    · rw [hax, hbx]
    · rw [hu b hb', hax, Function.update_self] at hab; exact absurd hab.symm (hw' b hb')
    · rw [hu a ha', hbx, Function.update_self] at hab; exact absurd hab (hw' a ha')
    · rw [hu a ha', hu b hb'] at hab; exact h.1 ha' hb' hab
  · intro a ha b hb hab
    rcases mem_insert.1 ha with hax | ha' <;> rcases mem_insert.1 hb with hbx | hb'
    · rw [hax, hbx] at hab; exact absurd hab (T.loopless.irrefl _)
    · rw [hu b hb', hax, Function.update_self]; exact hadj b hb' (hax ▸ hab)
    · rw [hu a ha', hbx, Function.update_self]; exact (hadj a ha' (hbx ▸ hab.symm)).symm
    · rw [hu a ha', hu b hb']; exact h.2 a ha' b hb' hab

omit [Fintype V] [Fintype W] in
/-- Pigeonhole: if only `Z` can occupy `R` and `Z` is smaller, `R` has a free vertex. -/
theorem exists_fresh {S Z : Finset W} {f : W → V} {R : Finset V}
    (hZ : ∀ y ∈ S, f y ∈ R → y ∈ Z) (h : #Z < #R) : ∃ w ∈ R, w ∉ S.image f := by
  by_contra hc
  push Not at hc
  have : R ⊆ Z.image f := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (hc w hw)
    exact mem_image_of_mem f (hZ y hy hw)
  exact absurd ((card_le_card this).trans card_image_le) (by omega)

omit [Fintype V] in
/-- Universal greedy extension with prescribed target sets `D`: extend `f₀` from `S₀` to `S₁`,
provided `S₁ \ S₀` can be peeled by vertices with at most one neighbour in what remains. -/
theorem greedy_extend (T : SimpleGraph W) (G : SimpleGraph V) (D : W → Finset V)
    (S₀ : Finset W) (f₀ : W → V) (h₀ : Good T G S₀ f₀) (hD₀ : ∀ y ∈ S₀, f₀ y ∈ D y)
    (S₁ : Finset W) (hsub : S₀ ⊆ S₁)
    (hpeel : ∀ S, S₀ ⊆ S → S ⊆ S₁ → S ≠ S₀ →
      ∃ x ∈ S, x ∉ S₀ ∧ ∀ y ∈ S, ∀ z ∈ S, T.Adj x y → T.Adj x z → y = z)
    (hroot : ∀ S f x, S₀ ⊆ S → S ⊆ S₁ → x ∈ S₁ → x ∉ S → Good T G S f →
      (∀ y ∈ S, f y ∈ D y) → (∀ p ∈ S, ¬ T.Adj x p) → ∃ w ∈ D x, w ∉ S.image f)
    (hedge : ∀ S f x p, S₀ ⊆ S → S ⊆ S₁ → x ∈ S₁ → x ∉ S → Good T G S f →
      (∀ y ∈ S, f y ∈ D y) → p ∈ S → T.Adj x p →
      ∃ w ∈ D x, w ∉ S.image f ∧ G.Adj (f p) w) :
    ∃ f, Good T G S₁ f ∧ (∀ y ∈ S₁, f y ∈ D y) ∧ ∀ y ∈ S₀, f y = f₀ y := by
  suffices H : ∀ n, ∀ S, #S = n → S₀ ⊆ S → S ⊆ S₁ →
      ∃ f, Good T G S f ∧ (∀ y ∈ S, f y ∈ D y) ∧ ∀ y ∈ S₀, f y = f₀ y from
    H _ S₁ rfl hsub subset_rfl
  intro n
  induction n with
  | zero =>
    intro S hS h0 _
    have : S = ∅ := card_eq_zero.1 hS
    subst this
    have : S₀ = ∅ := subset_empty.1 h0
    subst this
    exact ⟨f₀, h₀, hD₀, fun _ _ => rfl⟩
  | succ n ih =>
    intro S hS h0 h1
    by_cases hSS : S = S₀
    · subst hSS; exact ⟨f₀, h₀, hD₀, fun _ _ => rfl⟩
    obtain ⟨x, hxS, hx0, huniq⟩ := hpeel S h0 h1 hSS
    have h0' : S₀ ⊆ S.erase x := fun y hy => mem_erase.2 ⟨fun e => hx0 (e ▸ hy), h0 hy⟩
    have h1' : S.erase x ⊆ S₁ := (erase_subset _ _).trans h1
    obtain ⟨f, hf, hfD, hf0⟩ := ih (S.erase x) (by rw [card_erase_of_mem hxS]; omega) h0' h1'
    have hxe : x ∉ S.erase x := notMem_erase x S
    have key : ∃ w ∈ D x, w ∉ (S.erase x).image f ∧
        ∀ y ∈ S.erase x, T.Adj x y → G.Adj w (f y) := by
      by_cases hp : ∃ p ∈ S.erase x, T.Adj x p
      · obtain ⟨p, hp, hxp⟩ := hp
        obtain ⟨w, hw, hw1, hw2⟩ := hedge _ f x p h0' h1' (h1 hxS) hxe hf hfD hp hxp
        refine ⟨w, hw, hw1, fun y hy hxy => ?_⟩
        rw [huniq y (mem_of_mem_erase hy) p (mem_of_mem_erase hp) hxy hxp]
        exact hw2.symm
      · push Not at hp
        obtain ⟨w, hw, hw1⟩ := hroot _ f x h0' h1' (h1 hxS) hxe hf hfD hp
        exact ⟨w, hw, hw1, fun y hy hxy => absurd hxy (hp y hy)⟩
    obtain ⟨w, hwD, hw1, hw2⟩ := key
    refine ⟨Function.update f x w, ?_, ?_, ?_⟩
    · have := hf.extend hxe hw1 hw2
      rwa [insert_erase hxS] at this
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simpa using hwD
      · rw [Function.update_of_ne hyx]; exact hfD y (mem_erase.2 ⟨hyx, hy⟩)
    · intro y hy
      rw [Function.update_of_ne (by rintro rfl; exact hx0 hy)]; exact hf0 y hy

/-- `C` is a core: every vertex outside `C` has exactly one neighbour, and it lies in `C`. -/
def IsCore (T : SimpleGraph W) (C : Finset W) : Prop :=
  ∀ x ∉ C, ∃ p ∈ C, ∀ y, T.Adj x y ↔ y = p

omit [Fintype W] in
theorem IsCore.peel {T : SimpleGraph W} {C : Finset W} (hC : IsCore T C) {S₀ S : Finset W}
    (hCS : C ⊆ S₀) (h : S₀ ⊆ S) (hne : S ≠ S₀) :
    ∃ x ∈ S, x ∉ S₀ ∧ ∀ y ∈ S, ∀ z ∈ S, T.Adj x y → T.Adj x z → y = z := by
  obtain ⟨x, hx, hx0⟩ := exists_of_ssubset (h.ssubset_of_ne hne.symm)
  obtain ⟨p, _, hp⟩ := hC x (fun hh => hx0 (hCS hh))
  exact ⟨x, hx, hx0, fun y _ z _ hy hz => ((hp y).1 hy).trans ((hp z).1 hz).symm⟩

omit [Fintype V] in
theorem contained_of_good {T : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (h : Good T G univ f) : T.IsContained G :=
  ⟨⟨⟨f, fun {a b} hab => h.2 a (mem_univ _) b (mem_univ _) hab⟩,
    fun a b hab => h.1 (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab⟩⟩

/-- Support-core compression: a good embedding of a core in which every leaf parent has
degree at least `|W| - 1` extends to all of `T`. -/
theorem support_core_extend (T : SimpleGraph W) (G : SimpleGraph V) {C : Finset W}
    (hC : IsCore T C) (f₀ : W → V) (h₀ : Good T G C f₀)
    (hheavy : ∀ p ∈ C, (∃ x ∉ C, T.Adj x p) → Fintype.card W ≤ G.degree (f₀ p) + 1) :
    ∃ f, Good T G univ f ∧ ∀ y ∈ C, f y = f₀ y := by
  suffices H : ∃ f, Good T G univ f ∧
      (∀ y ∈ univ, f y ∈ (if y ∈ C then {f₀ y} else univ : Finset V)) ∧
      ∀ y ∈ C, f y = f₀ y by
    obtain ⟨f, h1, _, h2⟩ := H; exact ⟨f, h1, h2⟩
  apply greedy_extend T G _ C f₀ h₀ (fun y hy => by simp [hy]) univ (subset_univ _)
    (fun S h _ hne => hC.peel subset_rfl h hne)
  · intro S f x hCS _ _ hxS _ _ hno
    obtain ⟨p, hp, hp'⟩ := hC x (fun h => hxS (hCS h))
    exact absurd ((hp' p).2 rfl) (hno p (hCS hp))
  · intro S f x p hCS _ _ hxS _ hfD hpS hxp
    have hxC : x ∉ C := fun h => hxS (hCS h)
    obtain ⟨q, hq, hq'⟩ := hC x hxC
    obtain rfl := (hq' p).1 hxp
    have hfp : f p = f₀ p := by simpa [hq] using hfD p hpS
    have hlt : #S < Fintype.card W := by
      rw [← card_univ]; exact card_lt_card ⟨subset_univ _, fun h => hxS (h (mem_univ x))⟩
    have hd := hheavy p hq ⟨x, hxC, hxp⟩
    have hpos : 0 < #S := card_pos.2 ⟨p, hpS⟩
    obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (Z := S.erase p) (f := f)
      (R := G.neighborFinset (f p))
      (fun y hy hyR => mem_erase.2 ⟨by rintro rfl; simp at hyR, hy⟩)
      (by rw [card_erase_of_mem hpS, card_neighborFinset_eq_degree, hfp]; omega)
    exact ⟨w, by simp [hxC], hw', by simpa using hw⟩

/-! ## 2. Forests -/

omit [Fintype W] in
/-- Every nonempty finite vertex set of a forest has a vertex with at most one neighbour in it. -/
theorem forest_peel {T : SimpleGraph W} (hT : T.IsAcyclic) (S : Finset W) (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, T.Adj x y → T.Adj x z → y = z := by
  by_contra hc
  push Not at hc
  let H := T.induce (S : Set W)
  have hH : H.IsAcyclic := hT.induce _
  have : Nonempty (S : Set W) := ⟨⟨_, hS.choose_spec⟩⟩
  have h1 := hH.ncard_edgeSet_add_one_le_card
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ v : (S : Set W), 2 ≤ H.degree v := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, z, hz, hxy, hxz, hne⟩ := hc x hx
    rw [← card_neighborFinset_eq_degree]
    have : ({⟨y, hy⟩, ⟨z, hz⟩} : Finset (S : Set W)) ⊆ H.neighborFinset ⟨x, hx⟩ := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [H, hxy, hxz]
    refine le_trans ?_ (card_le_card this)
    rw [card_pair (by simpa using hne)]
  have h4 := Finset.sum_le_sum (fun v (_ : v ∈ (univ : Finset (S : Set W))) => h3 v)
  rw [h2, sum_const, card_univ, smul_eq_mul] at h4
  have h5 : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [Nat.card_eq_fintype_card] at h1
  omega

omit [Fintype W] in
theorem tree_core [Finite W] (T : SimpleGraph W) (hT : T.IsTree) (h3 : 3 ≤ Nat.card W)
    {x p : W} (hx : ∀ y, T.Adj x y ↔ y = p) (hp : ∀ y, T.Adj p y ↔ y = x) : False := by
  have hcl : ∀ v, T.Reachable x v → v = x ∨ v = p := by
    rintro v ⟨q⟩
    suffices H : ∀ u v, T.Walk u v → (u = x ∨ u = p) → (v = x ∨ v = p) from H x v q (.inl rfl)
    intro u v q
    induction q with
    | nil => exact id
    | cons h _ ih =>
      rintro (rfl | rfl)
      · exact ih (.inr ((hx _).1 h))
      · exact ih (.inl ((hp _).1 h))
  have hsub : (Set.univ : Set W) ⊆ {x, p} := fun v _ => hcl v (hT.1.preconnected x v)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_insert_le x {p}
  rw [Set.ncard_singleton] at h2
  rw [Set.ncard_univ] at h1
  omega

/-- The non-leaf vertices of a tree on at least three vertices form a core. -/
theorem isCore_nonleaves (T : SimpleGraph W) (hT : T.IsTree) (h3 : 3 ≤ Fintype.card W) :
    IsCore T (univ.filter (fun v => T.degree v ≠ 1)) := by
  have hone : ∀ v, T.degree v = 1 → ∃ p, ∀ y, T.Adj v y ↔ y = p := by
    intro v hv
    rw [← card_neighborFinset_eq_degree, card_eq_one] at hv
    obtain ⟨p, hp⟩ := hv
    exact ⟨p, fun y => by rw [← mem_neighborFinset, hp, mem_singleton]⟩
  intro x hx
  obtain ⟨p, hp⟩ := hone x (by simpa using hx)
  refine ⟨p, ?_, hp⟩
  rw [mem_filter]
  refine ⟨mem_univ _, fun h1 => ?_⟩
  obtain ⟨q, hq⟩ := hone p h1
  obtain rfl : x = q := (hq x).1 ((hp p).2 rfl).symm
  exact tree_core T hT (by rwa [Nat.card_eq_fintype_card]) hp hq

end Erdos580

namespace Erdos580B
open Finset
open scoped Classical in
/-- Asymmetric bipartite peeling with the sharp `- a*b` term. -/
theorem peel {V : Type} (G : SimpleGraph V) (a b : ℕ) :
    ∀ (n : ℕ) (H L : Finset V), H.card + L.card = n → a ≤ H.card → b ≤ L.card →
      a * L.card + b * H.card < (∑ h ∈ H, (L.filter (G.Adj h)).card) + a * b →
      ∃ H' ⊆ H, ∃ L' ⊆ L, H'.Nonempty ∧
        (∀ h ∈ H', b < (L'.filter (G.Adj h)).card) ∧
        (∀ l ∈ L', a < (H'.filter (G.Adj l)).card) := by
  intro n
  induction n with
  | zero =>
    intro H L hn ha hb hlt
    have h1 : H = ∅ := card_eq_zero.mp (by omega)
    have h2 : L = ∅ := card_eq_zero.mp (by omega)
    subst h1; subst h2
    simp at ha hb hlt
    simp [ha] at hlt
  | succ n ih =>
    intro H L hn ha hb hlt
    by_cases hH : ∃ h ∈ H, (L.filter (G.Adj h)).card ≤ b
    · obtain ⟨h, hh, hdeg⟩ := hH
      have hsum := Finset.add_sum_erase H (fun h => (L.filter (G.Adj h)).card) hh
      have hc := card_erase_add_one hh
      have hle : ∑ x ∈ H, (L.filter (G.Adj x)).card ≤ H.card * L.card := by
        simpa using Finset.sum_le_card_nsmul H _ L.card (fun x _ => card_filter_le L (G.Adj x))
      have hne : a ≠ H.card := by
        rintro rfl
        nlinarith
      obtain ⟨H', hH', L', hL', r⟩ := ih (H.erase h) L (by omega) (by omega) hb (by
        nlinarith)
      exact ⟨H', hH'.trans (erase_subset _ _), L', hL', r⟩
    by_cases hL : ∃ l ∈ L, (H.filter (G.Adj l)).card ≤ a
    · obtain ⟨l, hl, hdeg⟩ := hL
      have hc := card_erase_add_one hl
      have hsum : ∑ h ∈ H, (L.filter (G.Adj h)).card
          = ∑ h ∈ H, ((L.erase l).filter (G.Adj h)).card + (H.filter (G.Adj l)).card := by
        rw [card_filter (G.Adj l) H, ← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        conv_lhs => rw [← insert_erase hl]
        rw [filter_insert]
        by_cases e : G.Adj h l
        · rw [ite_eq_left e, card_insert_of_notMem (by simp), ite_eq_left e.symm]
        · rw [ite_eq_right e, ite_eq_right (fun e' => e e'.symm), add_zero]
      have hle : ∑ x ∈ H, (L.filter (G.Adj x)).card ≤ H.card * L.card := by
        simpa using Finset.sum_le_card_nsmul H _ L.card (fun x _ => card_filter_le L (G.Adj x))
      have hne : b ≠ L.card := by
        rintro rfl
        nlinarith
      obtain ⟨H', hH', L', hL', r⟩ := ih H (L.erase l) (by omega) ha (by omega) (by nlinarith)
      exact ⟨H', hH', L', hL'.trans (erase_subset _ _), r⟩
    · push Not at hH hL
      refine ⟨H, Subset.rfl, L, Subset.rfl, ?_, hH, hL⟩
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      simp at ha hlt
      simp [ha] at hlt

open scoped Classical in
/-- Tree embedding: colour `true` into `H'`, nonfree colour `false` into `L'`,
free `false` leaves anywhere (attached last to vertices of large degree). -/
theorem embed {V : Type} [Fintype V] (G : SimpleGraph V) (a b k : ℕ) (H' L' : Finset V)
    (hdisj : Disjoint H' L') (hne : H'.Nonempty)
    (hdeg : ∀ h ∈ H', k ≤ G.degree h)
    (h1 : ∀ h ∈ H', b < (L'.filter (G.Adj h)).card)
    (h2 : ∀ l ∈ L', a < (H'.filter (G.Adj l)).card) :
    ∀ (n : ℕ) (W : Type) [Fintype W] (T : SimpleGraph W) (c free : W → Prop),
      Fintype.card W = n → n ≤ k → T.IsTree →
      (∀ u v, T.Adj u v → (c u ↔ ¬ c v)) →
      (∀ w, free w → ¬ c w ∧ T.degree w ≤ 1) →
      (univ.filter c).card ≤ a + 1 →
      (univ.filter (fun w => ¬ c w ∧ ¬ free w)).card ≤ b + 1 →
      ∃ f : W → V, Function.Injective f ∧ (∀ u v, T.Adj u v → G.Adj (f u) (f v)) ∧
        (∀ w, c w → f w ∈ H') ∧ (∀ w, ¬ c w → ¬ free w → f w ∈ L') := by
  intro n
  induction n with
  | zero =>
    intro W _ T c free hn _ hT
    have := hT.1.nonempty
    exact absurd hn Fintype.card_ne_zero
  | succ n ih =>
    intro W _ T c free hn hk hT hc hfree hX hY
    obtain ⟨h0, hh0⟩ := hne
    obtain ⟨l0, hl0⟩ : (L'.filter (G.Adj h0)).Nonempty := card_pos.mp (by have := h1 h0 hh0; omega)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨fun w => if c w then h0 else l0, Function.injective_of_subsingleton _, ?_, ?_, ?_⟩
      · intro u v e; exact absurd (Subsingleton.elim u v) e.ne
      · intro w hw; simp [hw, hh0]
      · intro w hw _; simp only [hw, ite_false]; exact (mem_filter.mp hl0).1
    · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      -- choose a leaf, a free one whenever some free vertex exists
      obtain ⟨v, hv, hvf⟩ : ∃ v, T.degree v = 1 ∧ (free v ∨ ∀ w, ¬ free w) := by
        by_cases hf : ∃ v, free v
        · obtain ⟨v, hv⟩ := hf
          have := hT.1.preconnected.degree_pos_of_nontrivial v
          exact ⟨v, by have := (hfree v hv).2; omega, Or.inl hv⟩
        · push Not at hf
          obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
          exact ⟨v, hv, Or.inr hf⟩
      obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      have huv : u ≠ v := hu.ne'
      let S : Set W := {v}ᶜ
      have hTS : (T.induce S).IsTree :=
        ⟨hT.1.induce_compl_singleton_of_degree_eq_one hv, hT.2.induce S⟩
      have hmap : ∀ P : W → Prop, ((univ : Finset S).filter (fun w => P w.1)).card + (if P v then 1 else 0)
          = (univ.filter P).card := by
        intro P
        have e : ((univ : Finset S).filter (fun w => P w.1)).map (Function.Embedding.subtype _)
            = (univ.filter P).erase v := by
          ext x; simp [S, and_comm]
        rw [← card_map (Function.Embedding.subtype _), e]
        by_cases hP : P v
        · rw [ite_eq_left hP]; exact card_erase_add_one (by simp [hP])
        · rw [ite_eq_right hP, add_zero, erase_eq_of_notMem (by simp [hP])]
      have hcardS : Fintype.card S = n := by
        have h1 : Fintype.card S = (univ.erase v).card :=
          Fintype.card_of_subtype (univ.erase v) (fun x => by simp [S])
        have h2 := card_erase_add_one (mem_univ v)
        rw [card_univ] at h2
        omega
      have mX := hmap c
      have mY : ((univ : Finset S).filter (fun w => ¬ c w.1 ∧ ¬ free w.1)).card
          + (if ¬ c v ∧ ¬ free v then 1 else 0)
          = (univ.filter (fun w => ¬ c w ∧ ¬ free w)).card := by
        have := hmap (fun w => ¬ c w ∧ ¬ free w)
        convert this
      obtain ⟨f, finj, fadj, fc, fl⟩ := ih S (T.induce S) (fun w => c w.1) (fun w => free w.1)
        hcardS (by omega) hTS (fun x y e => hc _ _ e)
        (fun w hw => ⟨(hfree _ hw).1, by
          refine le_trans ?_ (hfree _ hw).2
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
            ← card_map (Function.Embedding.subtype _)]
          refine card_le_card ?_
          intro x hx
          simp only [mem_map, SimpleGraph.mem_neighborFinset] at hx ⊢
          obtain ⟨y, hy, rfl⟩ := hx
          exact hy⟩)
        (by split_ifs at mX <;> omega)
        (by split_ifs at mY <;> omega)
      let u' : S := ⟨u, by simp [S, huv]⟩
      -- it suffices to find an unused neighbour of `f u` in the right class
      have key : ∃ x, G.Adj (f u') x ∧ (∀ w, f w ≠ x) ∧ (c v → x ∈ H') ∧ (¬ c v → ¬ free v → x ∈ L') := by
        have hcu : c v ↔ ¬ c u := hc v u hu
        by_cases hfv : free v
        · have hcv := (hfree v hfv).1
          have hfu : f u' ∈ H' := fc u' (by simp only [u']; tauto)
          have : (univ.image f).card < (G.neighborFinset (f u')).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            have := hdeg _ hfu
            have := card_image_le (s := (univ : Finset S)) (f := f)
            rw [card_univ, hcardS] at this
            omega
          obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card this
          exact ⟨x, by simpa using hx, fun w e => hx' (by simp [← e]), fun h => absurd h hcv,
            fun _ h => absurd hfv h⟩
        have hnf : ∀ w, ¬ free w := hvf.resolve_left hfv
        by_cases hcv : c v
        · have hfu : f u' ∈ L' := fl u' (hcu.mp hcv) (hnf _)
          have hlt : (((univ : Finset S).filter (fun w => c w.1)).image f).card
              < (H'.filter (G.Adj (f u'))).card := by
            have := h2 _ hfu
            have := card_image_le (s := (univ : Finset S).filter (fun w => c w.1)) (f := f)
            rw [ite_eq_left hcv] at mX
            omega
          obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
          rw [mem_filter] at hx
          refine ⟨x, hx.2, fun w e => hx' ?_, fun _ => hx.1, fun h => absurd hcv h⟩
          refine mem_image.mpr ⟨w, by
            simp only [mem_filter, mem_univ, true_and]
            by_contra hw
            exact (Finset.disjoint_left.mp hdisj hx.1) (e ▸ fl w hw (hnf _)), e⟩
        · have hfu : f u' ∈ H' := fc u' (by simp only [u']; tauto)
          have hlt : (((univ : Finset S).filter (fun w => ¬ c w.1 ∧ ¬ free w.1)).image f).card
              < (L'.filter (G.Adj (f u'))).card := by
            have := h1 _ hfu
            have := card_image_le (s := (univ : Finset S).filter (fun w => ¬ c w.1 ∧ ¬ free w.1)) (f := f)
            rw [ite_eq_left ⟨hcv, hfv⟩] at mY
            omega
          obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
          rw [mem_filter] at hx
          refine ⟨x, hx.2, fun w e => hx' ?_, fun h => absurd h hcv, fun _ _ => hx.1⟩
          refine mem_image.mpr ⟨w, by
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨fun hw => ?_, hnf _⟩
            exact (Finset.disjoint_left.mp hdisj (e ▸ fc w hw)) hx.1, e⟩
      obtain ⟨x, hux, hxnew, hxH, hxL⟩ := key
      have mem : ∀ {w : W}, w ≠ v → w ∈ S := fun h => by simp [S, h]
      refine ⟨fun w => if h : w = v then x else f ⟨w, mem h⟩, ?_, ?_, ?_, ?_⟩
      · intro s t e
        by_cases hs : s = v <;> by_cases ht : t = v
        · rw [hs, ht]
        · simp only [hs, ht, dite_eq_left, dite_eq_right, not_false_eq_true] at e
          exact absurd e.symm (hxnew _)
        · simp only [hs, ht, dite_eq_left, dite_eq_right, not_false_eq_true] at e
          exact absurd e (hxnew _)
        · simp only [hs, ht, dite_eq_right, not_false_eq_true] at e
          exact congrArg Subtype.val (finj e)
      · intro s t e
        by_cases hs : s = v <;> by_cases ht : t = v
        · exact absurd (hs.trans ht.symm) e.ne
        · subst hs
          have : t = u := huniq t e
          subst this
          simpa [ht] using hux.symm
        · subst ht
          have : s = u := huniq s e.symm
          subst this
          simpa [hs] using hux
        · simp only [hs, ht, dite_eq_right, not_false_eq_true]
          exact fadj ⟨s, mem hs⟩ ⟨t, mem ht⟩ e
      · intro w hw
        by_cases h : w = v
        · subst h; simpa using hxH hw
        · simp only [h, dite_eq_right, not_false_eq_true]; exact fc ⟨w, mem h⟩ hw
      · intro w hw hw'
        by_cases h : w = v
        · subst h; simpa using hxL hw hw'
        · simp only [h, dite_eq_right, not_false_eq_true]; exact fl ⟨w, mem h⟩ hw hw'

open scoped Classical in
/-- **A-only peeling criterion for Erdős 580.** `H` = `k` vertices of degree `≥ k` in a graph on `2k`
vertices; `c` = proper 2-colouring of the tree `T` on at most `k` vertices, `X = c`, `Yc` = nonleaves
of the other class. If `∑_{h∈H} deg_H(h) + (a+b)k < k² + ab`, `|X| ≤ a+1`, `|Yc| ≤ b+1`, then `T ⊑ G`. -/
theorem contained_of_heavy_sum {V : Type} [Fintype V] (G : SimpleGraph V) (k a b : ℕ)
    (hV : Fintype.card V = 2 * k) (H : Finset V) (hH : H.card = k)
    (hdeg : ∀ h ∈ H, k ≤ G.degree h)
    {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (hW : Fintype.card W ≤ k)
    (c : W → Prop) (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v))
    (ha : a ≤ k) (hb : b ≤ k)
    (hX : (univ.filter c).card ≤ a + 1)
    (hY : (univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)).card ≤ b + 1)
    (hS : (∑ h ∈ H, (H.filter (G.Adj h)).card) + (a + b) * k < k * k + a * b) :
    T.IsContained G := by
  have hL : (Hᶜ).card = k := by rw [card_compl, hV, hH]; omega
  have hsplit : ∀ h ∈ H, k ≤ (H.filter (G.Adj h)).card + (Hᶜ.filter (G.Adj h)).card := by
    intro h hh
    refine (hdeg h hh).trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : G.neighborFinset h = H.filter (G.Adj h) ∪ Hᶜ.filter (G.Adj h) := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_compl]; tauto
    rw [this]; exact card_union_le _ _
  have hsum := Finset.sum_le_sum hsplit
  rw [sum_const, hH, smul_eq_mul, sum_add_distrib] at hsum
  obtain ⟨H', hH', L', hL', hne, p1, p2⟩ := peel G a b (k + k) H Hᶜ (by omega) (by omega) (by omega)
    (by rw [hL, hH]; nlinarith)
  obtain ⟨f, finj, fadj, -, -⟩ := embed G a b k H' L'
    (disjoint_of_subset_left hH' (disjoint_of_subset_right hL' disjoint_compl_right)) hne
    (fun h hh => hdeg h (hH' hh)) p1 p2 _ W T c (fun w => ¬ c w ∧ T.degree w = 1) rfl hW hT hc
    (fun w hw => ⟨hw.1, hw.2.le⟩) hX
    (le_trans (card_le_card (by intro w; simp only [mem_filter, mem_univ, true_and]; tauto)) hY)
  exact ⟨⟨⟨f, fun {u v} e => fadj u v e⟩, finj⟩⟩
open scoped Classical in
/-- Degeneracy peeling: `∑ deg > 2r|H| - r(r+1)` yields a nonempty part of minimum degree `> r`. -/
theorem peelDense {V : Type} (G : SimpleGraph V) (r : ℕ) :
    ∀ (n : ℕ) (H : Finset V), H.card = n → r ≤ H.card →
      2 * r * H.card < (∑ h ∈ H, (H.filter (G.Adj h)).card) + r * (r + 1) →
      ∃ H' ⊆ H, H'.Nonempty ∧ ∀ h ∈ H', r < (H'.filter (G.Adj h)).card := by
  intro n
  induction n with
  | zero =>
    intro H hn hr hlt
    have h1 : H = ∅ := card_eq_zero.mp hn
    subst h1
    simp at hr hlt
    simp [hr] at hlt
  | succ n ih =>
    intro H hn hr hlt
    by_cases hH : ∃ v ∈ H, (H.filter (G.Adj v)).card ≤ r
    · obtain ⟨v, hv, hd⟩ := hH
      have hc := card_erase_add_one hv
      have hv0 : ((H.erase v).filter (G.Adj v)).card = (H.filter (G.Adj v)).card := by
        congr 1; ext x; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
      have hsum : ∑ h ∈ H, (H.filter (G.Adj h)).card
          = ∑ h ∈ H.erase v, ((H.erase v).filter (G.Adj h)).card + 2 * (H.filter (G.Adj v)).card := by
        have e1 := Finset.add_sum_erase H (fun h => (H.filter (G.Adj h)).card) hv
        have e2 : ∑ h ∈ H.erase v, (H.filter (G.Adj h)).card
            = ∑ h ∈ H.erase v, ((H.erase v).filter (G.Adj h)).card
              + ((H.erase v).filter (G.Adj v)).card := by
          rw [card_filter (G.Adj v) (H.erase v), ← sum_add_distrib]
          refine sum_congr rfl fun h _ => ?_
          conv_lhs => rw [← insert_erase hv]
          rw [filter_insert]
          by_cases e : G.Adj h v
          · rw [ite_eq_left e, card_insert_of_notMem (by simp), ite_eq_left e.symm]
          · rw [ite_eq_right e, ite_eq_right (fun e' => e e'.symm), add_zero]
        omega
      have hle : ∑ h ∈ H.erase v, ((H.erase v).filter (G.Adj h)).card
          ≤ (H.erase v).card * ((H.erase v).card - 1) := by
        have := Finset.sum_le_card_nsmul (H.erase v)
          (fun h => ((H.erase v).filter (G.Adj h)).card) ((H.erase v).card - 1) (fun x hx => by
            rw [← card_erase_of_mem hx]
            refine card_le_card fun y hy => ?_
            rw [mem_filter] at hy
            exact mem_erase.mpr ⟨hy.2.ne', hy.1⟩)
        simpa using this
      have hne : r ≠ H.card := by
        intro h
        have h3 : (H.filter (G.Adj v)).card ≤ (H.erase v).card := by
          rw [← hv0]; exact card_filter_le _ _
        have h4 : (H.erase v).card = n := by omega
        have h5 : r = n + 1 := by omega
        rw [h4] at hle h3
        rw [hsum, ← h, h5] at hlt
        rcases n with _ | n
        · rw [Nat.zero_mul] at hle
          omega
        · simp only [Nat.add_sub_cancel] at hle
          nlinarith
      obtain ⟨H', hH', x⟩ := ih (H.erase v) (by omega) (by omega) (by nlinarith)
      exact ⟨H', hH'.trans (erase_subset _ _), x⟩
    · push Not at hH
      refine ⟨H, Subset.rfl, ?_, hH⟩
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      simp at hn

open scoped Classical in
/-- Core into `H'` greedily, leaves (`free`) attached last. -/
theorem embedDense {V : Type} [Fintype V] (G : SimpleGraph V) (r k : ℕ) (H' : Finset V)
    (hne : H'.Nonempty) (hdeg : ∀ h ∈ H', k ≤ G.degree h)
    (h1 : ∀ h ∈ H', r < (H'.filter (G.Adj h)).card) :
    ∀ (n : ℕ) (W : Type) [Fintype W] (T : SimpleGraph W) (free : W → Prop),
      Fintype.card W = n → n ≤ k → T.IsTree →
      (∀ w, free w → T.degree w ≤ 1) → (∀ u v, T.Adj u v → free u → ¬ free v) →
      (univ.filter (fun w => ¬ free w)).card ≤ r + 2 →
      ∃ f : W → V, Function.Injective f ∧ (∀ u v, T.Adj u v → G.Adj (f u) (f v)) ∧
        (∀ w, ¬ free w → f w ∈ H') := by
  intro n
  induction n with
  | zero =>
    intro W _ T free hn _ hT
    have := hT.1.nonempty
    exact absurd hn Fintype.card_ne_zero
  | succ n ih =>
    intro W _ T free hn hk hT hfree hff hY
    obtain ⟨h0, hh0⟩ := hne
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨fun _ => h0, Function.injective_of_subsingleton _,
        fun u v e => absurd (Subsingleton.elim u v) e.ne, fun _ _ => hh0⟩
    · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv, hvf⟩ : ∃ v, T.degree v = 1 ∧ (free v ∨ ∀ w, ¬ free w) := by
        by_cases hf : ∃ v, free v
        · obtain ⟨v, hv⟩ := hf
          have := hT.1.preconnected.degree_pos_of_nontrivial v
          exact ⟨v, by have := hfree v hv; omega, Or.inl hv⟩
        · push Not at hf
          obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
          exact ⟨v, hv, Or.inr hf⟩
      obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      have huv : u ≠ v := hu.ne'
      let S : Set W := {v}ᶜ
      have hTS : (T.induce S).IsTree :=
        ⟨hT.1.induce_compl_singleton_of_degree_eq_one hv, hT.2.induce S⟩
      have hcardS : Fintype.card S = n := by
        have h1 : Fintype.card S = (univ.erase v).card :=
          Fintype.card_of_subtype (univ.erase v) (fun x => by simp [S])
        have h2 := card_erase_add_one (mem_univ v)
        rw [card_univ] at h2
        omega
      have hYS : ((univ : Finset S).filter (fun w => ¬ free w.1)).card ≤ r + 2 := by
        refine le_trans ?_ hY
        rw [← card_map (Function.Embedding.subtype _)]
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and] at hx ⊢
        obtain ⟨y, hy, rfl⟩ := hx
        exact hy
      obtain ⟨f, finj, fadj, fl⟩ := ih S (T.induce S) (fun w => free w.1)
        hcardS (by omega) hTS
        (fun w hw => by
          refine le_trans ?_ (hfree _ hw)
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
            ← card_map (Function.Embedding.subtype _)]
          refine card_le_card ?_
          intro x hx
          simp only [mem_map, SimpleGraph.mem_neighborFinset] at hx ⊢
          obtain ⟨y, hy, rfl⟩ := hx
          exact hy)
        (fun x y e => hff _ _ e) hYS
      let u' : S := ⟨u, by simp [S, huv]⟩
      have hfu : f u' ∈ H' := fl u' (hvf.elim (fun h => hff v u hu h) (fun h => h _))
      have key : ∃ x, G.Adj (f u') x ∧ (∀ w, f w ≠ x) ∧ (¬ free v → x ∈ H') := by
        by_cases hfv : free v
        · have : (univ.image f).card < (G.neighborFinset (f u')).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            have := hdeg _ hfu
            have := card_image_le (s := (univ : Finset S)) (f := f)
            rw [card_univ, hcardS] at this
            omega
          obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card this
          exact ⟨x, by simpa using hx, fun w e => hx' (by simp [← e]), fun h => absurd hfv h⟩
        have hnf : ∀ w, ¬ free w := hvf.resolve_left hfv
        have hWr : n + 1 ≤ r + 2 := by
          rw [filter_true_of_mem (fun w _ => hnf w), card_univ, hn] at hY
          exact hY
        have hlt : ((univ.image f).erase (f u')).card < (H'.filter (G.Adj (f u'))).card := by
          have := h1 _ hfu
          have := card_image_le (s := (univ : Finset S)) (f := f)
          rw [card_univ, hcardS] at this
          have := card_erase_add_one (mem_image_of_mem f (mem_univ u'))
          omega
        obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
        rw [mem_filter] at hx
        exact ⟨x, hx.2, fun w e => hx' (mem_erase.mpr ⟨hx.2.ne', by simp [← e]⟩), fun _ => hx.1⟩
      obtain ⟨x, hux, hxnew, hxH⟩ := key
      have mem : ∀ {w : W}, w ≠ v → w ∈ S := fun h => by simp [S, h]
      refine ⟨fun w => if h : w = v then x else f ⟨w, mem h⟩, ?_, ?_, ?_⟩
      · intro s t e
        by_cases hs : s = v <;> by_cases ht : t = v
        · rw [hs, ht]
        · simp only [hs, ht, dite_eq_left, dite_eq_right, not_false_eq_true] at e
          exact absurd e.symm (hxnew _)
        · simp only [hs, ht, dite_eq_left, dite_eq_right, not_false_eq_true] at e
          exact absurd e (hxnew _)
        · simp only [hs, ht, dite_eq_right, not_false_eq_true] at e
          exact congrArg Subtype.val (finj e)
      · intro s t e
        by_cases hs : s = v <;> by_cases ht : t = v
        · exact absurd (hs.trans ht.symm) e.ne
        · subst hs
          have : t = u := huniq t e
          subst this
          simpa [ht] using hux.symm
        · subst ht
          have : s = u := huniq s e.symm
          subst this
          simpa [hs] using hux
        · simp only [hs, ht, dite_eq_right, not_false_eq_true]
          exact fadj ⟨s, mem hs⟩ ⟨t, mem ht⟩ e
      · intro w hw
        by_cases h : w = v
        · subst h; simpa using hxH hw
        · simp only [h, dite_eq_right, not_false_eq_true]; exact fl ⟨w, mem h⟩ hw

open scoped Classical in
/-- Dense side: with `r + 2 ≥` number of nonleaves, `∑ deg_H > 2rk - r(r+1)` forces `T ⊑ G`. -/
theorem contained_of_heavy_sum_large {V : Type} [Fintype V] (G : SimpleGraph V) (k r : ℕ)
    (H : Finset V) (hH : H.card = k) (hdeg : ∀ h ∈ H, k ≤ G.degree h)
    {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (hW : Fintype.card W ≤ k)
    (h3 : 3 ≤ Fintype.card W) (hr : r ≤ k)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card ≤ r + 2)
    (hS : 2 * r * k < (∑ h ∈ H, (H.filter (G.Adj h)).card) + r * (r + 1)) :
    T.IsContained G := by
  obtain ⟨H', hH', hne, p⟩ := peelDense G r k H hH (by omega) (by rw [hH]; exact hS)
  obtain ⟨f, finj, fadj, -⟩ := embedDense G r k H' hne (fun h hh => hdeg h (hH' hh)) p _ W T
    (fun w => T.degree w = 1) rfl hW hT (fun w hw => hw.le) (fun u v e hu hv => by
      -- two adjacent leaves would form a whole component of size two
      obtain ⟨u1, -, hu1⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
      obtain ⟨v1, -, hv1⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      have hreach : ∀ w, T.Reachable u w → w = u ∨ w = v := by
        rintro w ⟨p⟩
        suffices H : ∀ (x y : W), T.Walk x y → (x = u ∨ x = v) → (y = u ∨ y = v) from
          H u w p (Or.inl rfl)
        intro x y q
        induction q with
        | nil => exact id
        | cons a q ih =>
          rintro (rfl | rfl)
          · exact ih (Or.inr ((hu1 _ a).trans (hu1 _ e).symm))
          · exact ih (Or.inl ((hv1 _ a).trans (hv1 _ e.symm).symm))
      have : (univ : Finset W) ⊆ {u, v} := fun w _ => by
        simpa using hreach w (hT.1.preconnected u w)
      have := (card_le_card this).trans card_le_two
      rw [card_univ] at this
      omega) (by convert hC)
  exact ⟨⟨⟨f, fun {u v} e => fadj u v e⟩, finj⟩⟩
open scoped Classical in
/-- **Settled tree families.** Same hypotheses as `erdos_580` at `n = 2k`; the arithmetic condition
`hwin` closes the gap between the two A-only bounds, so every host contains `T`. -/
theorem settled_of_window (k a b r : ℕ) (G : SimpleGraph (Fin (2 * k)))
    (hG : 2 * k ≤ 2 * (univ.filter (fun v => 2 * k ≤ 2 * G.degree v)).card)
    {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (hW : Fintype.card W ≤ k)
    (h3 : 3 ≤ Fintype.card W)
    (c : W → Prop) (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v))
    (ha : a ≤ k) (hb : b ≤ k) (hr : r ≤ k)
    (hX : (univ.filter c).card ≤ a + 1)
    (hY : (univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)).card ≤ b + 1)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card ≤ r + 2)
    (hwin : 2 * r * k + (a + b) * k < k * k + a * b + r * (r + 1)) :
    T.IsContained G := by
  obtain ⟨H, hHs, hH⟩ := exists_subset_card_eq (show k ≤ _ by omega : k ≤
    (univ.filter (fun v => 2 * k ≤ 2 * G.degree v)).card)
  have hdeg : ∀ h ∈ H, k ≤ G.degree h := fun h hh => by
    have := (mem_filter.mp (hHs hh)).2
    omega
  by_cases hS : (∑ h ∈ H, (H.filter (G.Adj h)).card) + (a + b) * k < k * k + a * b
  · exact contained_of_heavy_sum G k a b (by simp) H hH hdeg T hT hW c hc ha hb hX hY hS
  · exact contained_of_heavy_sum_large G k r H hH hdeg T hT hW h3 hr hC (by omega)

open scoped Classical in
/-- `settled_of_window` for every host order `n`, with hypotheses in the exact `erdos_580` form. -/
theorem settled_of_window_all (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k a b r : ℕ) (hk : k = n / 2)
    (c : Fin m → Prop) (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v))
    (ha : a ≤ k) (hb : b ≤ k) (hr : r ≤ k)
    (hX : (univ.filter c).card ≤ a + 1)
    (hY : (univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)).card ≤ b + 1)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card ≤ r + 2)
    (hwin : 2 * r * k + (a + b) * k < k * k + a * b + r * (r + 1)) :
    T.IsContained G := by
  obtain h | h : n = 2 * k ∨ n = 2 * k + 1 := by omega
  · subst h
    exact settled_of_window k a b r G hG T hT (by simp; omega) (by simpa using h3) c hc
      ha hb hr hX hY hC hwin
  subst h
  let e : Fin (2 * k) ↪ Fin (2 * k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph (Fin (2 * k)), ∀ u v, G'.Adj u v ↔ G.Adj (e u) (e v) :=
    ⟨G.comap e, fun _ _ => Iff.rfl⟩
  have hlast : ∀ v : Fin (2 * k + 1), v ≠ Fin.last _ → ∃ u, e u = v := fun v hv =>
    ⟨v.castPred hv, Fin.castSucc_castPred v hv⟩
  have hd : ∀ v, G.degree (e v) ≤ G'.degree v + 1 := by
    intro v
    have : G.neighborFinset (e v) ⊆ insert (Fin.last _) ((G'.neighborFinset v).map e) := by
      intro w hw
      by_cases hwl : w = Fin.last _
      · simp [hwl]
      obtain ⟨u, rfl⟩ := hlast w hwl
      refine mem_insert_of_mem (mem_map_of_mem e ?_)
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact (hG' _ _).2 hw
    have := (card_le_card this).trans (card_insert_le _ _)
    rwa [card_map, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at this
  have hH : univ.filter (fun v => 2 * k + 1 ≤ 2 * G.degree v) ⊆
      insert (Fin.last _) ((univ.filter (fun v => 2 * k ≤ 2 * G'.degree v)).map e) := by
    intro w hw
    by_cases hwl : w = Fin.last _
    · simp [hwl]
    obtain ⟨u, rfl⟩ := hlast w hwl
    have h1 := (mem_filter.1 hw).2
    have h2 := hd u
    exact mem_insert_of_mem (mem_map_of_mem e (mem_filter.2 ⟨mem_univ _, by omega⟩))
  have hcd := (card_le_card hH).trans (card_insert_le _ _)
  rw [card_map] at hcd
  obtain ⟨φ⟩ := settled_of_window k a b r G' (by omega) T hT (by simp; omega) (by simpa using h3)
    c hc ha hb hr hX hY hC hwin
  exact ⟨⟨⟨fun x => e (φ x), fun {a b} hab => (hG' _ _).1 (φ.toHom.map_rel hab)⟩,
    fun a b hab => φ.injective (e.injective hab)⟩⟩

/-- Two failed windows (one per orientation) force a cubic inequality. -/
theorem two_window_arith (k a₁ a₂ b₁ b₂ r : ℤ) (ha : a₁ + a₂ + 2 ≤ k) (hb : b₁ + b₂ ≤ r)
    (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (hr0 : 0 ≤ r) (hr : r ≤ k) (ha1 : a₁ ≤ k)
    (f1 : k * k + a₁ * b₁ + r * (r + 1) ≤ 2 * r * k + (a₁ + b₁) * k)
    (f2 : k * k + a₂ * b₂ + r * (r + 1) ≤ 2 * r * k + (a₂ + b₂) * k) :
    (k + 2) * k * (k - r) ≤ r * (2 * k - r - 1) * (2 * k - r) := by
  set G := r * (2 * k - r - 1) with hG
  have e1 : (k - a₁) * (k - b₁) ≤ G := by rw [hG]; linarith
  have e2 : (k - a₂) * (k - b₂) ≤ G := by rw [hG]; linarith
  -- lower `k - b₁` to `Q`, so that `Q + R = 2k - r`
  obtain ⟨R, hR⟩ : ∃ R, R = k - b₂ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * k - r - R := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by omega
  have hR0 : 0 ≤ R := by omega
  have g1 : (k - a₁) * Q ≤ G :=
    (mul_le_mul_of_nonneg_left (by omega : Q ≤ k - b₁) (by omega)).trans e1
  have g2 : (k - a₂) * R ≤ G := by rw [hR]; exact e2
  have g3 : (k - a₁) * Q * R ≤ G * R := mul_le_mul_of_nonneg_right g1 hR0
  have g4 : (k - a₂) * R * Q ≤ G * Q := mul_le_mul_of_nonneg_right g2 hQ0
  have g5 : k * (k - r) ≤ Q * R := by
    have : 0 ≤ (k - Q) * (k - R) := mul_nonneg (by omega) (by omega)
    have hs : r = 2 * k - Q - R := by omega
    subst hs; linarith
  have g6 : 0 ≤ Q * R := mul_nonneg hQ0 hR0
  have g7 : (k + 2) * (Q * R) ≤ ((k - a₁) + (k - a₂)) * (Q * R) :=
    mul_le_mul_of_nonneg_right (by omega) g6
  have g8 : (k + 2) * (k * (k - r)) ≤ (k + 2) * (Q * R) :=
    mul_le_mul_of_nonneg_left g5 (by omega)
  have hs : 2 * k - r = Q + R := by omega
  rw [hs]; linarith

open scoped Classical in
/-- If one colour class consists of leaves, the other has at most one nonleaf. -/
theorem core_unique {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (c : Fin m → Prop)
    (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v)) (hl : ∀ w, c w → T.degree w = 1)
    (u v : Fin m) (hu : ¬ c u) (hv : ¬ c v) : u = v := by
  have key : ∀ x, T.Reachable u x → x = u ∨ T.Adj u x := by
    intro x hx
    rw [SimpleGraph.reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact Or.inl rfl
    | @tail y z _ e ih =>
      rcases ih with rfl | ih
      · exact Or.inr e
      · have hy : c y := by
          by_contra h
          exact hu ((hc _ _ ih).2 h)
        obtain ⟨w, -, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hl y hy)
        exact Or.inl ((hw z e).trans (hw u ih.symm).symm)
  rcases key v (hT.1.preconnected u v) with h | h
  · exact h.symm
  · exact absurd ((hc _ _ h).2 hv) hu

open scoped Classical in
/-- `settled_of_window_all` with the colour data given by finsets. -/
theorem window_finset (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k a b r : ℕ) (hk : k = n / 2)
    (c : Fin m → Prop) (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v))
    (ha : a ≤ k) (hb : b ≤ k) (hr : r ≤ k) (X Y C : Finset (Fin m))
    (hX : ∀ w, c w → w ∈ X) (hY : ∀ w, ¬ c w → T.degree w ≠ 1 → w ∈ Y)
    (hC : ∀ w, T.degree w ≠ 1 → w ∈ C)
    (hX' : X.card ≤ a + 1) (hY' : Y.card ≤ b + 1) (hC' : C.card ≤ r + 2)
    (hwin : 2 * r * k + (a + b) * k < k * k + a * b + r * (r + 1)) :
    T.IsContained G :=
  settled_of_window_all n G hG m hm T hT h3 k a b r hk c hc ha hb hr
    ((card_le_card fun w hw => hX w (mem_filter.1 hw).2).trans hX')
    ((card_le_card fun w hw => hY w (mem_filter.1 hw).2.1 (mem_filter.1 hw).2.2).trans hY')
    ((card_le_card fun w hw => hC w (mem_filter.1 hw).2).trans hC') hwin

open scoped Classical in
/-- **Uniform few-nonleaves theorem.** With `k = ⌊n/2⌋` and at most `r + 2` nonleaves, the
`erdos_580` conclusion holds whenever `r(2k-r-1)(2k-r) < (k+2)k(k-r)`. -/
theorem erdos_580_cubic (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k r : ℕ) (hk : k = n / 2) (hr : r ≤ k)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card ≤ r + 2)
    (hcub : (r : ℤ) * (2 * k - r - 1) * (2 * k - r) < (k + 2) * k * (k - r)) :
    T.IsContained G := by
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Prop, ∀ u v, T.Adj u v → (c u ↔ ¬ c v) := by
    obtain ⟨col⟩ := hT.colorable_two
    refine ⟨fun v => col v = 0, fun u v h => ?_⟩
    have := col.valid h
    simp only []; omega
  have hc' : ∀ u v, T.Adj u v → (¬ c u ↔ ¬ ¬ c v) := fun u v h => by rw [hc u v h]
  -- both classes are nonempty
  obtain ⟨u, v, huv⟩ : ∃ u v, T.Adj u v := by
    obtain ⟨p⟩ := hT.1.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
    cases p with
    | cons h _ => exact ⟨_, _, h⟩
  obtain ⟨x, hx⟩ : ∃ x, c x := by
    by_cases h : c u
    · exact ⟨u, h⟩
    · exact ⟨v, by by_contra h'; exact h ((hc u v huv).2 h')⟩
  obtain ⟨y, hy⟩ : ∃ y, ¬ c y := by
    by_cases h : c u
    · exact ⟨v, (hc u v huv).1 h⟩
    · exact ⟨u, h⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = univ.filter (fun w => T.degree w ≠ 1) := ⟨_, rfl⟩
  have memC : ∀ w, w ∈ C ↔ T.degree w ≠ 1 := fun w => by simp [hCd]
  rw [← hCd] at hC
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), S = univ.filter c := ⟨_, rfl⟩
  have memS : ∀ w, w ∈ S ↔ c w := fun w => by simp [hS]
  have p1 : 0 < S.card := card_pos.2 ⟨x, (memS x).2 hx⟩
  have p2 : 0 < (Sᶜ).card := card_pos.2 ⟨y, by simp [memS, hy]⟩
  have hsum : S.card + (Sᶜ).card = m := by simpa using card_add_card_compl S
  have hcore : (C ∩ S).card + (C \ S).card = C.card := card_inter_add_card_sdiff C S
  have z1 : (C ∩ S).card = 0 → (C \ S).card ≤ 1 := fun h => by
    refine card_le_one.2 fun u hu v hv => core_unique T hT c hc (fun w hw => ?_) u v ?_ ?_
    · by_contra h'
      have : w ∈ C ∩ S := mem_inter.2 ⟨(memC w).2 h', (memS w).2 hw⟩
      rw [card_eq_zero.1 h] at this
      exact absurd this (notMem_empty w)
    · exact fun h => (mem_sdiff.1 hu).2 ((memS u).2 h)
    · exact fun h => (mem_sdiff.1 hv).2 ((memS v).2 h)
  have z2 : (C \ S).card = 0 → (C ∩ S).card ≤ 1 := fun h => by
    refine card_le_one.2 fun u hu v hv =>
      core_unique T hT (fun w => ¬ c w) hc' (fun w hw => ?_) u v ?_ ?_
    · by_contra h'
      have : w ∈ C \ S := mem_sdiff.2 ⟨(memC w).2 h', fun hs => hw ((memS w).1 hs)⟩
      rw [card_eq_zero.1 h] at this
      exact absurd this (notMem_empty w)
    · exact fun h => h ((memS u).1 (mem_inter.1 hu).2)
    · exact fun h => h ((memS v).1 (mem_inter.1 hv).2)
  obtain ⟨X, hXd⟩ : ∃ X, X = S.card := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = (Sᶜ).card := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = (C ∩ S).card := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (C \ S).card := ⟨_, rfl⟩
  by_cases w1 : 2 * r * k + ((X - 1) + (Q - 1)) * k < k * k + (X - 1) * (Q - 1) + r * (r + 1)
  · exact window_finset n G hG m hm T hT h3 k (X - 1) (Q - 1) r hk c hc
      (by omega) (by omega) hr S (C \ S) C (fun w => (memS w).2)
      (fun w h h' => mem_sdiff.2 ⟨(memC w).2 h', fun hs => h ((memS w).1 hs)⟩)
      (fun w => (memC w).2) (by omega) (by omega) hC w1
  by_cases w2 : 2 * r * k + ((Y - 1) + (P - 1)) * k < k * k + (Y - 1) * (P - 1) + r * (r + 1)
  · exact window_finset n G hG m hm T hT h3 k (Y - 1) (P - 1) r hk (fun w => ¬ c w) hc'
      (by omega) (by omega) hr Sᶜ (C ∩ S) C
      (fun w h => mem_compl.2 fun hs => h ((memS w).1 hs))
      (fun w h h' => mem_inter.2 ⟨(memC w).2 h', (memS w).2 (not_not.1 h)⟩)
      (fun w => (memC w).2) (by omega) (by omega) hC w2
  exfalso
  have := two_window_arith k ((X - 1 : ℕ) : ℤ) ((Y - 1 : ℕ) : ℤ) ((Q - 1 : ℕ) : ℤ)
    ((P - 1 : ℕ) : ℤ) r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by exact_mod_cast not_lt.1 w1) (by exact_mod_cast not_lt.1 w2)
  linarith

open scoped Classical in
/-- Linear corollary, every `n`: `5 * #nonleaves ≤ ⌊n/2⌋ + 12` suffices. -/
theorem erdos_580_five (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (hC : 5 * (univ.filter (fun w => T.degree w ≠ 1)).card ≤ n / 2 + 12) :
    T.IsContained G := by
  obtain ⟨k, hk⟩ : ∃ k, k = n / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (k + 2) / 5 := ⟨_, rfl⟩
  refine erdos_580_cubic n G hG m hm T hT h3 k r hk (by omega) (by omega) ?_
  have h5 : (5 * r : ℤ) ≤ k + 2 := by omega
  have hk3 : (3 : ℤ) ≤ k := by omega
  have hr0 : (0 : ℤ) ≤ r := by omega
  have a1 : (5 * r : ℤ) * ((2 * k - r - 1) * (2 * k - r)) ≤
      (k + 2) * ((2 * k - r - 1) * (2 * k - r)) :=
    mul_le_mul_of_nonneg_right h5 (mul_nonneg (by omega) (by omega))
  have a2 : ((2 * k - r - 1) * (2 * k - r) : ℤ) < 5 * (k * (k - r)) := by
    nlinarith [mul_nonneg hr0 (by omega : (0 : ℤ) ≤ k - r)]
  have a3 := mul_lt_mul_of_pos_left a2 (by omega : (0 : ℤ) < k + 2)
  linarith
end Erdos580B

/-! ## New in iteration 2: rooted peeling with sibling bundles -/

namespace Erdos580R

open Finset SimpleGraph Erdos580
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

omit [Fintype W] in
/-- In a forest, any finite set containing `p` and something else has a vertex other than `p`
with at most one neighbour in the set. -/
theorem forest_peel_ne {T : SimpleGraph W} (hT : T.IsAcyclic) (S : Finset W) (p : W)
    (hp : p ∈ S) (hS : S ≠ {p}) :
    ∃ x ∈ S, x ≠ p ∧ ∀ y ∈ S, ∀ z ∈ S, T.Adj x y → T.Adj x z → y = z := by
  by_contra hc
  push Not at hc
  -- a non-root vertex with one neighbour in `S \ p` exists; it must see `p`
  have hne : (S.erase p).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    exact hS (by rw [← insert_erase hp, h]; rfl)
  let H := T.induce (S : Set W)
  have hH : H.IsAcyclic := hT.induce _
  let p' : (S : Set W) := ⟨p, hp⟩
  have : Nonempty (S : Set W) := ⟨p'⟩
  have h1 := hH.ncard_edgeSet_add_one_le_card
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ v : (S : Set W), v ≠ p' → 2 ≤ H.degree v := by
    rintro ⟨x, hx⟩ hxp
    obtain ⟨y, hy, z, hz, hxy, hxz, hyz⟩ := hc x hx (fun h => hxp (Subtype.ext h))
    rw [← card_neighborFinset_eq_degree]
    have : ({⟨y, hy⟩, ⟨z, hz⟩} : Finset (S : Set W)) ⊆ H.neighborFinset ⟨x, hx⟩ := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [H, hxy, hxz]
    refine le_trans ?_ (card_le_card this)
    rw [card_pair (by simpa using hyz)]
  have h5 : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [Nat.card_eq_fintype_card] at h1
  have h4 : #((univ : Finset (S : Set W)).erase p') * 2 ≤ ∑ v ∈ univ.erase p', H.degree v := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun v hv => h3 v (mem_erase.1 hv).1)
  have h6 := add_sum_erase univ (fun v => H.degree v) (mem_univ p')
  rw [card_erase_of_mem (mem_univ _), card_univ] at h4
  have h7 : H.degree p' = 0 := by omega
  -- `p` is isolated in `S`, so `S \ p` contradicts the unrooted lemma
  obtain ⟨x, hx, hx'⟩ := forest_peel hT _ hne
  obtain ⟨hxp, hxS⟩ := mem_erase.1 hx
  have hnp : ∀ y ∈ S, T.Adj x y → y ≠ p := by
    rintro y hy hxy rfl
    rw [← card_neighborFinset_eq_degree, card_eq_zero] at h7
    have : (⟨x, hxS⟩ : (S : Set W)) ∈ H.neighborFinset p' := by
      simpa [H, p'] using hxy.symm
    rw [h7] at this
    exact notMem_empty _ this
  obtain ⟨y, hy, z, hz, hxy, hxz, hyz⟩ := hc x hxS hxp
  exact hyz (hx' y (mem_erase.2 ⟨hnp y hy hxy, hy⟩) z (mem_erase.2 ⟨hnp z hz hxz, hz⟩) hxy hxz)

/-- **Rooted bundle deletion.**  `K` is a core and `L ⊆ K` a bundle of core vertices whose only
possible neighbour in `K` is `p`.  If `U ⊆ A` has minimum internal degree at least
`#K - #L - 1` and one vertex `v ∈ U` has at least `#K - 1` neighbours in `A`, the forest embeds:
root `K \ L` at `p ↦ v` inside `U`, then put `L` on unused neighbours of `v` in `A`. -/
theorem rooted_bundle_embed (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsAcyclic)
    {K L : Finset W} (hK : IsCore T K) {p : W} (hpK : p ∈ K) (hpL : p ∉ L)
    (hL : L ⊆ K) (hLp : ∀ x ∈ L, ∀ y ∈ K, T.Adj x y → y = p)
    (A U : Finset V) (hUA : U ⊆ A) (hA : #K ≤ #A) (hheavy : ∀ a ∈ A, Fintype.card W ≤ G.degree a + 1)
    (hU : ∀ u ∈ U, #K ≤ #(U.filter (G.Adj u)) + 1 + #L)
    {v : V} (hvU : v ∈ U) (hv : #K ≤ #(A.filter (G.Adj v)) + 1) : T.IsContained G := by
  have hKL : #(K \ L) + #L = #K := card_sdiff_add_card_eq_card hL
  have hpKL : p ∈ K \ L := mem_sdiff.2 ⟨hpK, hpL⟩
  have hlt : ∀ {S E : Finset W} {x}, S ⊆ E → x ∈ E → x ∉ S → #S < #E := fun h hx hxS =>
    card_lt_card ⟨h, fun h' => hxS (h' hx)⟩
  -- Stage 1: `K \ L` inside `U`, rooted
  obtain ⟨f, hf, hfU, hfp⟩ := greedy_extend T G (fun _ => U) {p} (fun _ => v)
    ⟨by simp, by simp⟩ (by simp [hvU]) (K \ L) (by simpa using hpKL)
    (fun S h _ hne => by
      obtain ⟨x, hx, hxp, h'⟩ := forest_peel_ne hT S p (h (mem_singleton_self p)) hne
      exact ⟨x, hx, by simpa using hxp, h'⟩)
    (fun S f x _ hS hx hxS _ _ _ => by
      have h1 := hlt hS hx hxS
      have h2 := hU v hvU
      have h3 : U.filter (G.Adj v) ⊆ U.erase v := fun w hw =>
        mem_erase.2 ⟨(mem_filter.1 hw).2.ne', (mem_filter.1 hw).1⟩
      have h4 := card_le_card h3
      have h5 := card_erase_add_one hvU
      exact exists_fresh (Z := S) (fun y hy _ => hy) (by omega))
    (fun S f x q _ hS hx hxS _ hfD hq _ => by
      have h1 := hlt hS hx hxS
      have h2 := hU _ (hfD q hq)
      have h3 := card_erase_add_one hq
      obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (Z := S.erase q) (f := f)
        (R := U.filter (G.Adj (f q)))
        (fun y hy hyR => mem_erase.2 ⟨by rintro rfl; simp at hyR, hy⟩) (by omega)
      exact ⟨w, (mem_filter.1 hw).1, hw', (mem_filter.1 hw).2⟩)
  have hfp' : f p = v := hfp p (mem_singleton_self p)
  -- Stage 2: the bundle, on unused neighbours of `v` in `A`
  obtain ⟨g, hg, hgA, _⟩ := greedy_extend T G (fun x => if x = p then {v} else A) (K \ L) f hf
    (fun y hy => by
      by_cases h : y = p
      · simp [h, hfp']
      · simp only [h, ite_false]; exact hUA (hfU y hy))
    K sdiff_subset
    (fun S h hS hne => by
      obtain ⟨x, hx, hx0⟩ := exists_of_ssubset (h.ssubset_of_ne hne.symm)
      have hxL : x ∈ L := by
        by_contra h'; exact hx0 (mem_sdiff.2 ⟨hS hx, h'⟩)
      exact ⟨x, hx, hx0, fun y hy z hz hxy hxz =>
        (hLp x hxL y (hS hy) hxy).trans (hLp x hxL z (hS hz) hxz).symm⟩)
    (fun S f x h hS hx hxS _ _ _ => by
      have hxp : x ≠ p := by rintro rfl; exact hxS (h hpKL)
      have h1 := hlt hS hx hxS
      simp only [hxp, ite_false]
      exact exists_fresh (Z := S) (fun y hy _ => hy) (by omega))
    (fun S f x q h hS hx hxS _ hfD hq hxq => by
      have hxp : x ≠ p := by rintro rfl; exact hxS (h hpKL)
      have hxL : x ∈ L := by
        by_contra h'; exact hxS (h (mem_sdiff.2 ⟨hx, h'⟩))
      have hqp : q = p := hLp x hxL q (hS hq) hxq
      have hfq : f q = v := by simpa [hqp] using hfD q hq
      have h1 := hlt hS hx hxS
      have h3 := card_erase_add_one hq
      simp only [hxp, ite_false]
      obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (Z := S.erase q) (f := f)
        (R := A.filter (G.Adj v))
        (fun y hy hyR => mem_erase.2 ⟨by rintro rfl; simp [hfq] at hyR, hy⟩) (by omega)
      exact ⟨w, (mem_filter.1 hw).1, hw', by rw [hfq]; exact (mem_filter.1 hw).2⟩)
  obtain ⟨F, hF, _⟩ := support_core_extend T G hK g hg (fun q hq _ => by
    refine hheavy _ ?_
    have := hgA q hq
    by_cases h : q = p
    · simp only [h, ite_true, mem_singleton] at this
      rw [h, this]; exact hUA hvU
    · simpa [h] using this)
  exact contained_of_good hF

omit [Fintype V] in
theorem sum_erase_identity (G : SimpleGraph V) (U : Finset V) {u : V} (hu : u ∈ U) :
    ∑ h ∈ U, #(U.filter (G.Adj h)) =
      ∑ h ∈ U.erase u, #((U.erase u).filter (G.Adj h)) + 2 * #(U.filter (G.Adj u)) := by
  have h1 : ∀ v ∈ U.erase u, #(U.filter (G.Adj v)) =
      #((U.erase u).filter (G.Adj v)) + if G.Adj u v then 1 else 0 := by
    intro v _
    rw [filter_erase]
    split_ifs with ha
    · rw [card_erase_add_one]; simp [hu, ha.symm]
    · rw [erase_eq_of_notMem]; · rfl
      simp [show ¬ G.Adj v u from fun h => ha h.symm]
  have h2 : ∑ v ∈ U.erase u, (if G.Adj u v then 1 else 0) = #(U.filter (G.Adj u)) := by
    rw [← card_filter]
    congr 1; ext v
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  rw [← add_sum_erase _ _ hu, sum_congr rfl h1, sum_add_distrib, h2]
  omega

omit [Fintype V] in
/-- **Volume bound.**  If every `U ⊆ A` of minimum internal degree `> s` has all `A`-degrees at
most `r`, then `∑_{U} deg_U ≤ r (r + 1) + M n` for `#U = r + 1 + n`, where `M = max r (2 s)`. -/
theorem volume (G : SimpleGraph V) (A : Finset V) (r s M : ℕ) (h1 : r ≤ M) (h2 : 2 * s ≤ M)
    (hdich : ∀ U ⊆ A, (∀ u ∈ U, s < #(U.filter (G.Adj u))) →
      ∀ u ∈ U, #(A.filter (G.Adj u)) ≤ r) :
    ∀ n, ∀ U ⊆ A, #U = r + 1 + n → ∑ u ∈ U, #(U.filter (G.Adj u)) ≤ r * (r + 1) + M * n := by
  intro n
  induction n with
  | zero =>
    intro U _ hn
    have : ∀ u ∈ U, #(U.filter (G.Adj u)) ≤ r := fun u hu => by
      have h3 : U.filter (G.Adj u) ⊆ U.erase u := fun w hw =>
        mem_erase.2 ⟨(mem_filter.1 hw).2.ne', (mem_filter.1 hw).1⟩
      have h4 := card_le_card h3
      have h5 := card_erase_add_one hu
      omega
    have := sum_le_card_nsmul U _ r this
    rw [hn, smul_eq_mul] at this
    linarith
  | succ n ih =>
    intro U hU hn
    by_cases hlow : ∃ u ∈ U, #(U.filter (G.Adj u)) ≤ s
    · obtain ⟨u, hu, hd⟩ := hlow
      have h5 := card_erase_add_one hu
      have h6 := ih (U.erase u) ((erase_subset _ _).trans hU) (by omega)
      rw [sum_erase_identity G U hu]
      have : M * (n + 1) = M * n + M := by ring
      omega
    · push Not at hlow
      have h3 : ∀ u ∈ U, #(U.filter (G.Adj u)) ≤ r := fun u hu =>
        (card_le_card (filter_subset_filter _ hU)).trans (hdich U hU hlow u hu)
      have h4 := sum_le_card_nsmul U _ r h3
      rw [hn, smul_eq_mul] at h4
      have h5 : r * (n + 1) ≤ M * (n + 1) := Nat.mul_le_mul_right _ h1
      nlinarith

/-- Rooted obstruction turned into a volume bound on any heavy set in a host avoiding `T`. -/
theorem volume_of_not_contained (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsAcyclic)
    {K L : Finset W} (hK : IsCore T K) {p : W} (hpK : p ∈ K) (hpL : p ∉ L)
    (hL : L ⊆ K) (hLp : ∀ x ∈ L, ∀ y ∈ K, T.Adj x y → y = p)
    (A : Finset V) (hheavy : ∀ a ∈ A, Fintype.card W ≤ G.degree a + 1)
    (r M : ℕ) (hKr : #K = r + 2) (hAr : r + 2 ≤ #A) (h1 : r ≤ M) (h2 : 2 * (r - #L) ≤ M)
    (hno : ¬ T.IsContained G) :
    ∑ a ∈ A, #(A.filter (G.Adj a)) ≤ r * (r + 1) + M * (#A - (r + 1)) := by
  refine volume G A r (r - #L) M h1 h2 ?_ _ A subset_rfl (by omega)
  intro U hU hmin u hu
  by_contra h
  exact hno (rooted_bundle_embed T G hT hK hpK hpL hL hLp A U hU (by omega) hheavy
    (fun w hw => by have := hmin w hw; omega) hu (by omega))

/-- Two failed orientations against an arbitrary volume bound `B` give a cubic inequality. -/
theorem two_window_volume (k a₁ a₂ b₁ b₂ r B : ℤ) (ha : a₁ + a₂ + 2 ≤ k) (hb : b₁ + b₂ ≤ r)
    (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (hr : r ≤ k) (ha1 : a₁ ≤ k)
    (e1 : (k - a₁) * (k - b₁) ≤ B) (e2 : (k - a₂) * (k - b₂) ≤ B) :
    (k + 2) * k * (k - r) ≤ B * (2 * k - r) := by
  have hk : 0 ≤ k - a₂ ∨ k - a₂ < 0 := le_or_gt _ _
  obtain ⟨R, hR⟩ : ∃ R, R = k - b₂ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * k - r - R := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by omega
  have hR0 : 0 ≤ R := by omega
  have g1 : (k - a₁) * Q ≤ B :=
    (mul_le_mul_of_nonneg_left (by omega : Q ≤ k - b₁) (by omega)).trans e1
  have g2 : (k - a₂) * R ≤ B := by rw [hR]; exact e2
  have g3 : (k - a₁) * Q * R ≤ B * R := mul_le_mul_of_nonneg_right g1 hR0
  have g4 : (k - a₂) * R * Q ≤ B * Q := mul_le_mul_of_nonneg_right g2 hQ0
  have g5 : k * (k - r) ≤ Q * R := by
    have : 0 ≤ (k - Q) * (k - R) := mul_nonneg (by omega) (by omega)
    have hs : r = 2 * k - Q - R := by omega
    subst hs; linarith
  have g7 : (k + 2) * (Q * R) ≤ ((k - a₁) + (k - a₂)) * (Q * R) :=
    mul_le_mul_of_nonneg_right (by omega) (mul_nonneg hQ0 hR0)
  have g8 : (k + 2) * (k * (k - r)) ≤ (k + 2) * (Q * R) := by
    by_cases h : 0 ≤ k + 2
    · exact mul_le_mul_of_nonneg_left g5 h
    · omega
  have hs : 2 * k - r = Q + R := by omega
  rw [hs]; linarith

omit [Fintype W] in
/-- Per-tree transfer from order `2k` to any order `n` with `n / 2 = k`. -/
theorem transfer {k : ℕ} (T : SimpleGraph W)
    (h : ∀ G : SimpleGraph (Fin (2 * k)),
      2 * k ≤ 2 * #(univ.filter (fun v => 2 * k ≤ 2 * G.degree v)) → T.IsContained G)
    (n : ℕ) (hn : n / 2 = k) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * #(univ.filter (fun v => n ≤ 2 * G.degree v))) : T.IsContained G := by
  obtain rfl | rfl : n = 2 * k ∨ n = 2 * k + 1 := by omega
  · exact h G hG
  let e : Fin (2 * k) ↪ Fin (2 * k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph (Fin (2 * k)), ∀ u v, G'.Adj u v ↔ G.Adj (e u) (e v) :=
    ⟨G.comap e, fun _ _ => Iff.rfl⟩
  have hlast : ∀ v : Fin (2 * k + 1), v ≠ Fin.last _ → ∃ u, e u = v := fun v hv =>
    ⟨v.castPred hv, Fin.castSucc_castPred v hv⟩
  have hd : ∀ v, G.degree (e v) ≤ G'.degree v + 1 := by
    intro v
    have : G.neighborFinset (e v) ⊆ insert (Fin.last _) ((G'.neighborFinset v).map e) := by
      intro w hw
      by_cases hwl : w = Fin.last _
      · simp [hwl]
      obtain ⟨u, rfl⟩ := hlast w hwl
      refine mem_insert_of_mem (mem_map_of_mem e ?_)
      rw [mem_neighborFinset] at hw ⊢
      exact (hG' _ _).2 hw
    have := (card_le_card this).trans (card_insert_le _ _)
    rwa [card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at this
  have hH : univ.filter (fun v => 2 * k + 1 ≤ 2 * G.degree v) ⊆
      insert (Fin.last _) ((univ.filter (fun v => 2 * k ≤ 2 * G'.degree v)).map e) := by
    intro w hw
    by_cases hwl : w = Fin.last _
    · simp [hwl]
    obtain ⟨u, rfl⟩ := hlast w hwl
    have h1 := (mem_filter.1 hw).2
    have h2 := hd u
    exact mem_insert_of_mem (mem_map_of_mem e (mem_filter.2 ⟨mem_univ _, by omega⟩))
  have hc := (card_le_card hH).trans (card_insert_le _ _)
  rw [card_map] at hc
  obtain ⟨φ⟩ := h G' (by omega)
  exact ⟨⟨⟨fun x => e (φ x), fun {a b} hab => (hG' _ _).1 (φ.toHom.map_rel hab)⟩,
    fun a b hab => φ.injective (e.injective hab)⟩⟩

/-- Colour-class data of a tree in both orientations. -/
theorem orientations {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m) (r : ℕ)
    (hC : #(univ.filter (fun w => T.degree w ≠ 1)) ≤ r + 2) :
    ∃ (c : Fin m → Prop) (a₁ a₂ b₁ b₂ : ℕ), (∀ u v, T.Adj u v → (c u ↔ ¬ c v)) ∧
      #(univ.filter c) ≤ a₁ + 1 ∧ #(univ.filter (fun w => ¬ c w)) ≤ a₂ + 1 ∧
      #(univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)) ≤ b₁ + 1 ∧
      #(univ.filter (fun w => ¬ ¬ c w ∧ T.degree w ≠ 1)) ≤ b₂ + 1 ∧
      a₁ + a₂ + 2 ≤ m ∧ b₁ + b₂ ≤ r := by
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Prop, ∀ u v, T.Adj u v → (c u ↔ ¬ c v) := by
    obtain ⟨col⟩ := hT.colorable_two
    refine ⟨fun v => col v = 0, fun u v h => ?_⟩
    have := col.valid h
    simp only []; omega
  have hc' : ∀ u v, T.Adj u v → (¬ c u ↔ ¬ ¬ c v) := fun u v h => by rw [hc u v h]
  obtain ⟨u, v, huv⟩ : ∃ u v, T.Adj u v := by
    obtain ⟨p⟩ := hT.1.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
    cases p with
    | cons h _ => exact ⟨_, _, h⟩
  have hcu := hc u v huv
  have p1 : 0 < #(univ.filter c) := by
    by_cases h : c u
    · exact card_pos.2 ⟨u, by simp [h]⟩
    · exact card_pos.2 ⟨v, by simp only [mem_filter, mem_univ, true_and]; tauto⟩
  have p2 : 0 < #(univ.filter (fun w => ¬ c w)) := by
    by_cases h : c u
    · exact card_pos.2 ⟨v, by simp only [mem_filter, mem_univ, true_and]; tauto⟩
    · exact card_pos.2 ⟨u, by simp [h]⟩
  have hs1 : #(univ.filter c) + #(univ.filter (fun w => ¬ c w)) = m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) c
    simpa using this
  have hs2 : #(univ.filter (fun w => ¬ ¬ c w ∧ T.degree w ≠ 1)) +
      #(univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)) =
      #(univ.filter (fun w => T.degree w ≠ 1)) := by
    rw [← card_union_of_disjoint]
    · congr 1; ext w; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · exact disjoint_left.2 fun w h h' => by
        simp only [mem_filter, mem_univ, true_and] at h h'; tauto
  have z1 : #(univ.filter (fun w => ¬ ¬ c w ∧ T.degree w ≠ 1)) = 0 →
      #(univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)) ≤ 1 := fun h => by
    refine card_le_one.2 fun x hx y hy => Erdos580B.core_unique T hT c hc (fun w hw => ?_) x y
      (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1
    by_contra h'
    have : w ∈ univ.filter (fun w => ¬ ¬ c w ∧ T.degree w ≠ 1) := by
      simp only [mem_filter, mem_univ, true_and]; tauto
    rw [card_eq_zero.1 h] at this
    exact notMem_empty w this
  have z2 : #(univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)) = 0 →
      #(univ.filter (fun w => ¬ ¬ c w ∧ T.degree w ≠ 1)) ≤ 1 := fun h => by
    refine card_le_one.2 fun x hx y hy => Erdos580B.core_unique T hT (fun w => ¬ c w) hc'
      (fun w hw => ?_) x y (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1
    by_contra h'
    have : w ∈ univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1) := by
      simp only [mem_filter, mem_univ, true_and]; tauto
    rw [card_eq_zero.1 h] at this
    exact notMem_empty w this
  exact ⟨c, #(univ.filter c) - 1, #(univ.filter (fun w => ¬ c w)) - 1,
    #(univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)) - 1,
    #(univ.filter (fun w => ¬ ¬ c w ∧ T.degree w ≠ 1)) - 1, hc,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A tree on `m ≥ 3` vertices has at least two leaves. -/
theorem nonleaves_add_two_le {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m) :
    #(univ.filter (fun w => T.degree w ≠ 1)) + 2 ≤ m := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  have h1 : ({u, v} : Finset (Fin m)) ⊆ univ.filter (fun w => ¬ T.degree w ≠ 1) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    simp only [mem_filter, mem_univ, true_and, not_not]
    rcases hw with rfl | rfl
    · convert hu
    · convert hv
  have h2 := card_le_card h1
  rw [card_pair huv] at h2
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun w => T.degree w ≠ 1)
  rw [card_univ, Fintype.card_fin] at h4
  omega

/-- **Parameterized theorem.**  `T` has `r + 2` non-leaves, among them a bundle `L` whose only
non-leaf neighbour is `p`.  With `k = ⌊n/2⌋` and `M ≥ r, 2 (r - #L)`, the strict cubic inequality
implies the `erdos_580` conclusion. -/
theorem erdos_580_bundle (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k r M : ℕ) (hk : k = n / 2)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card = r + 2)
    (p : Fin m) (L : Finset (Fin m)) (hp : T.degree p ≠ 1) (hpL : p ∉ L)
    (hL : ∀ x ∈ L, T.degree x ≠ 1) (hLp : ∀ x ∈ L, ∀ y, T.degree y ≠ 1 → T.Adj x y → y = p)
    (h1 : r ≤ M) (h2 : 2 * (r - #L) ≤ M)
    (hcub : (r * (r + 1) + M * (k - (r + 1)) : ℤ) * (2 * k - r) < (k + 2) * k * (k - r)) :
    T.IsContained G := by
  have hm2 := nonleaves_add_two_le T hT h3
  refine transfer (k := k) T (fun G hG => ?_) n hk.symm G hG
  by_contra hno
  obtain ⟨A, hAs, hA⟩ := exists_subset_card_eq (show k ≤ _ by omega : k ≤
    #(univ.filter (fun v => 2 * k ≤ 2 * G.degree v)))
  have hdeg : ∀ h ∈ A, k ≤ G.degree h := fun h hh => by
    have := (mem_filter.mp (hAs hh)).2
    omega
  have hvol := volume_of_not_contained T G hT.2 (isCore_nonleaves T hT (by simpa using h3))
    (p := p) (L := L) (by simp [hp]) hpL (fun x hx => by simp [hL x hx])
    (fun x hx y hy hxy => hLp x hx y (mem_filter.1 hy).2 hxy) A
    (fun a ha => by have := hdeg a ha; rw [Fintype.card_fin]; omega) r M hC (by omega) h1 h2 hno
  obtain ⟨c, a₁, a₂, b₁, b₂, hc, hX, hY, hP, hQ, ha, hb⟩ := orientations T hT h3 r hC.le
  have hc' : ∀ u v, T.Adj u v → (¬ c u ↔ ¬ ¬ c v) := fun u v h => by rw [hc u v h]
  have w1 := fun h => hno (Erdos580B.contained_of_heavy_sum G k a₁ b₁ (by simp) A hA hdeg T hT
    (by simp; omega) c hc (by omega) (by omega) hX hP h)
  have w2 := fun h => hno (Erdos580B.contained_of_heavy_sum G k a₂ b₂ (by simp) A hA hdeg T hT
    (by simp; omega) (fun w => ¬ c w) hc' (by omega) (by omega) (by convert hY) (by convert hQ) h)
  replace w1 := not_lt.1 w1
  replace w2 := not_lt.1 w2
  rw [hA] at hvol
  have w1' := w1.trans (Nat.add_le_add_right hvol _)
  have w2' := w2.trans (Nat.add_le_add_right hvol _)
  obtain ⟨t, ht⟩ : ∃ t, k = r + 1 + t := ⟨k - (r + 1), by omega⟩
  have ht' : k - (r + 1) = t := by omega
  rw [ht'] at w1' w2'
  have hB : (k - (r + 1) : ℤ) = t := by omega
  rw [hB] at hcub
  zify at w1' w2'
  have := two_window_volume k a₁ a₂ b₁ b₂ r (r * (r + 1) + M * t) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by linarith) (by linarith)
  linarith

/-- **Improved uniform cubic theorem**: exactly `r + 2 ≥ 4` non-leaves and
`((r-1)(2k-r)+2)(2k-r) < (k+2)k(k-r)`. -/
theorem erdos_580_rooted_cubic (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k r : ℕ) (hk : k = n / 2) (hr : 2 ≤ r)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card = r + 2)
    (hcub : ((r - 1) * (2 * k - r) + 2 : ℤ) * (2 * k - r) < (k + 2) * k * (k - r)) :
    T.IsContained G := by
  obtain ⟨K, hKd⟩ : ∃ K, K = univ.filter (fun w => T.degree w ≠ 1) := ⟨_, rfl⟩
  have memK : ∀ w, w ∈ K ↔ T.degree w ≠ 1 := fun w => by simp [hKd]
  have hKc : #K = r + 2 := by rw [hKd]; exact hC
  obtain ⟨x, hx, hx'⟩ := forest_peel hT.2 K (card_pos.1 (by omega))
  obtain ⟨p, hpK, hpx, hxp⟩ : ∃ p ∈ K, p ≠ x ∧ ∀ y ∈ K, T.Adj x y → y = p := by
    by_cases h : ∃ p ∈ K, T.Adj x p
    · obtain ⟨p, hp, hxp⟩ := h
      exact ⟨p, hp, hxp.ne', fun y hy hxy => hx' y hy p hp hxy hxp⟩
    · push Not at h
      obtain ⟨p, hp, hpx⟩ := exists_mem_ne (show 1 < #K by omega) x
      exact ⟨p, hp, hpx, fun y hy hxy => absurd hxy (h y hy)⟩
  refine erdos_580_bundle n G hG m hm T hT h3 k r (2 * (r - 1)) hk hC p {x} ((memK p).1 hpK)
    (by simpa using hpx) (fun y hy => by rw [mem_singleton.1 hy]; exact (memK x).1 hx)
    (fun y hy z hz hyz => ?_) (by omega) (by simp) ?_
  · rw [mem_singleton.1 hy] at hyz
    exact hxp z ((memK z).2 hz) hyz
  · have : ((2 * (r - 1) : ℕ) : ℤ) = 2 * (r - 1) := by omega
    rw [this]
    calc _ = ((r - 1) * (2 * k - r) + 2 : ℤ) * (2 * k - r) := by ring
      _ < _ := hcub

/-- The trees on one or two vertices. -/
theorem tiny_trees (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (hm0 : 0 < m) (hm2 : m ≤ 2) (T : SimpleGraph (Fin m)) :
    T.IsContained G := by
  obtain ⟨v, hv⟩ : (univ.filter (fun v => n ≤ 2 * G.degree v)).Nonempty := card_pos.1 (by omega)
  have hd := (mem_filter.1 hv).2
  obtain ⟨w, hw⟩ : (G.neighborFinset v).Nonempty := card_pos.1 (by
    rw [card_neighborFinset_eq_degree]; omega)
  have hvw : G.Adj v w := by simpa using hw
  have key : ∀ x y : Fin m, x ≠ y → (x.val = 0 ∧ y.val ≠ 0) ∨ (x.val ≠ 0 ∧ y.val = 0) := by
    intro x y h; rw [Ne, Fin.ext_iff] at h; omega
  refine ⟨⟨⟨fun x => if x.val = 0 then v else w, fun {x y} h => ?_⟩, fun x y h => ?_⟩⟩
  · rcases key x y h.ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ite_true, ite_false]; exact hvw
    · simp only [h1, h2, ite_true, ite_false]; exact hvw.symm
  · by_contra hne
    rcases key x y hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2] at h; exact hvw.ne h
    · simp [h1, h2] at h; exact hvw.ne h.symm

/-- Arithmetic for the slope-`6/25` corollary. -/
theorem arith_slope (k r : ℤ) (hr : 2 ≤ r) (hk : r + 4 ≤ k) (h : 25 * r ≤ 6 * k + 32) :
    ((r - 1) * (2 * k - r) + 2) * (2 * k - r) < (k + 2) * k * (k - r) := by
  obtain rfl | hr3 : r = 2 ∨ 3 ≤ r := by omega
  · have : 0 < k * k * (k - 4) := by
      have : 0 < k - 4 := by omega
      have : 0 < k := by omega
      positivity
    linarith
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 3 := ⟨r - 3, by ring⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 6 * k - 25 * x - 43 := ⟨_, rfl⟩
  have hx : 0 ≤ x := by omega
  have hz0 : 0 ≤ z := by omega
  have id1 : 216 * ((k + 2) * k * (k - (x + 3)) -
      ((x + 3 - 1) * (2 * k - (x + 3)) + 2) * (2 * k - (x + 3))) =
      z ^ 3 + (45 * x + 75) * z ^ 2 + (519 * x ^ 2 + 1818 * x + 1407) * z +
        259 * x ^ 3 + 3039 * x ^ 2 + 3465 * x - 1259 := by
    subst hz; ring
  have hpos : 1259 < 1407 * z + 3465 * x := by
    obtain rfl | hx1 : x = 0 ∨ 1 ≤ x := by omega
    · have : 5 ≤ z := by omega
      omega
    · omega
  have t1 : 0 ≤ z ^ 3 + (45 * x + 75) * z ^ 2 + (519 * x ^ 2 + 1818 * x) * z +
      259 * x ^ 3 + 3039 * x ^ 2 := by positivity
  linarith

/-- **Headline.**  Every `n`, every tree with `c` non-leaves where `25 c ≤ 6 ⌊n/2⌋ + 82`.
Hypotheses are those of `erdos_580` plus the last one. -/
theorem erdos_580_slope (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hC : 25 * (univ.filter (fun w => T.degree w ≠ 1)).card ≤ 6 * (n / 2) + 82) :
    T.IsContained G := by
  have hm0 : 0 < m := by
    obtain ⟨v⟩ := hT.1.nonempty; exact v.pos
  by_cases h3 : 3 ≤ m
  swap
  · exact tiny_trees n G hG m hm hm0 (by omega) T
  by_cases h4 : 4 ≤ (univ.filter (fun w => T.degree w ≠ 1)).card
  swap
  · exact Erdos580B.erdos_580_five n G hG m hm T hT h3 (by omega)
  have hm2 := nonleaves_add_two_le T hT h3
  obtain ⟨r, hr⟩ : ∃ r, (univ.filter (fun w => T.degree w ≠ 1)).card = r + 2 :=
    ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [hr] at hC h4 hm2
  refine erdos_580_rooted_cubic n G hG m hm T hT h3 (n / 2) r rfl (by omega) hr ?_
  exact arith_slope _ _ (by omega) (by omega) (by omega)

/-- `5 c ≤ ⌊n/2⌋ + 17` suffices. -/
theorem erdos_580_five_seventeen (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hC : 5 * (univ.filter (fun w => T.degree w ≠ 1)).card ≤ n / 2 + 17) :
    T.IsContained G := by
  have hm0 : 0 < m := by
    obtain ⟨v⟩ := hT.1.nonempty; exact v.pos
  by_cases h3 : 3 ≤ m
  · exact erdos_580_slope n G hG m hm T hT (by omega)
  · exact tiny_trees n G hG m hm hm0 (by omega) T

/-- Arithmetic for trees with a large sibling bundle. -/
theorem arith_half (k r : ℤ) (hr : 1 ≤ r) (hk : r + 4 ≤ k) (h : 8 * r ≤ 3 * k + 4) :
    (r * (r + 1) + r * (k - (r + 1))) * (2 * k - r) < (k + 2) * k * (k - r) := by
  have key : 0 < (k + 2) * (k - r) - r * (2 * k - r) := by
    obtain rfl | rfl | hr3 : r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
    · nlinarith
    · nlinarith
    nlinarith [mul_nonneg (by omega : 0 ≤ 3 * k + 4 - 8 * r) (by omega : 0 ≤ k),
      mul_nonneg (by omega : 0 ≤ 3 * k + 4 - 8 * r) (by omega : 0 ≤ r - 3)]
  have := mul_pos (by omega : 0 < k) key
  linarith

/-- **Large bundles.**  If at least half of `r` of the `r + 2` non-leaves form a bundle (their
only non-leaf neighbour is `p`), then `8 (r + 2) ≤ 3 ⌊n/2⌋ + 20` suffices. -/
theorem erdos_580_large_bundle (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (r : ℕ) (hr : 1 ≤ r) (hC : (univ.filter (fun w => T.degree w ≠ 1)).card = r + 2)
    (p : Fin m) (L : Finset (Fin m)) (hp : T.degree p ≠ 1) (hpL : p ∉ L)
    (hL : ∀ x ∈ L, T.degree x ≠ 1) (hLp : ∀ x ∈ L, ∀ y, T.degree y ≠ 1 → T.Adj x y → y = p)
    (hb : r ≤ 2 * #L) (hsize : 8 * (r + 2) ≤ 3 * (n / 2) + 20) :
    T.IsContained G := by
  have hm2 := nonleaves_add_two_le T hT h3
  exact erdos_580_bundle n G hG m hm T hT h3 (n / 2) r r rfl hC p L hp hpL hL hLp le_rfl
    (by omega) (arith_half _ _ (by omega) (by omega) (by omega))

end Erdos580R
