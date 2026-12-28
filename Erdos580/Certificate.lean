import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Erdős 580: trees with few non-leaf vertices, and reusable embedding lemmas
See `AUDIT_BRIDGE.md`.  No external theorem beyond Mathlib is used.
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

/-! ## 3. Degeneracy and double counting in the host -/

/-- Handshake bound for `d`-degenerate induced subgraphs. -/
theorem degenerate_sum (G : SimpleGraph V) (d : ℕ) (A : Finset V)
    (h : ∀ U ⊆ A, U.Nonempty → ∃ u ∈ U, #(G.neighborFinset u ∩ U) ≤ d) :
    ∑ a ∈ A, #(G.neighborFinset a ∩ A) ≤ 2 * d * #A := by
  suffices H : ∀ n, ∀ U ⊆ A, #U = n → ∑ a ∈ U, #(G.neighborFinset a ∩ U) ≤ 2 * d * n from
    H _ A subset_rfl rfl
  intro n
  induction n with
  | zero => intro U _ hU; rw [card_eq_zero.1 hU]; simp
  | succ n ih =>
    intro U hU hn
    obtain ⟨u, hu, hd⟩ := h U hU (card_pos.1 (by omega))
    have hI := ih (U.erase u) ((erase_subset _ _).trans hU) (by rw [card_erase_of_mem hu]; omega)
    have h1 : ∀ v ∈ U.erase u, #(G.neighborFinset v ∩ U) =
        #(G.neighborFinset v ∩ U.erase u) + if G.Adj u v then 1 else 0 := by
      intro v _
      rw [inter_erase]
      split_ifs with ha
      · rw [card_erase_add_one]; simp [hu, ha.symm]
      · rw [erase_eq_of_notMem]; · rfl
        simp [show ¬ G.Adj v u from fun h => ha h.symm]
    have h2 : ∑ v ∈ U.erase u, (if G.Adj u v then 1 else 0) = #(G.neighborFinset u ∩ U) := by
      rw [← card_filter]
      congr 1; ext v
      simp only [mem_filter, mem_erase, mem_inter, mem_neighborFinset]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne', h.2⟩, h.1⟩⟩
    rw [← add_sum_erase _ _ hu, sum_congr rfl h1, sum_add_distrib, h2]
    nlinarith

theorem miss_le (G : SimpleGraph V) (A : Finset V) (a : V) (h : #Aᶜ ≤ G.degree a) :
    #(Aᶜ \ G.neighborFinset a) ≤ #(G.neighborFinset a ∩ A) := by
  have h1 := card_sdiff_add_card_inter Aᶜ (G.neighborFinset a)
  have h2 := card_sdiff_add_card_inter (G.neighborFinset a) A
  have h3 : G.neighborFinset a \ A = Aᶜ ∩ G.neighborFinset a := by
    ext; simp [and_comm]
  rw [h3, card_neighborFinset_eq_degree] at h2
  omega

theorem swap_miss (G : SimpleGraph V) (A B : Finset V) :
    ∑ a ∈ A, #(B \ G.neighborFinset a) = ∑ b ∈ B, #(A \ G.neighborFinset b) := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B)
    (fun a b => ¬ G.Adj a b)
  convert this using 2 with a _ b _
  · congr 1; ext; simp [bipartiteAbove]
  · congr 1; ext; simp [bipartiteBelow, G.adj_comm]

/-- The arithmetic heart of the few-nonleaves theorem. -/
theorem arith_core {k d P Q α β g b : ℕ} (hk : 0 < k) (hb : k ≤ b) (hgb : g + β = b)
    (hcount : 2 * (α * (g + 1 - Q)) + β * k ≤ 4 * d * k) (hsize : 4 * d + 2 * P + Q ≤ k) :
    Q ≤ g ∧ 2 * α + 2 * P ≤ k := by
  have hβ : β ≤ 4 * d := by
    by_contra h; push Not at h
    have : (4 * d + 1) * k ≤ β * k := Nat.mul_le_mul_right k h
    nlinarith
  refine ⟨by omega, ?_⟩
  by_contra h; push Not at h
  obtain ⟨X, hX⟩ : ∃ X, g + 1 - Q = X := ⟨_, rfl⟩
  rw [hX] at hcount
  have hX' : k + 1 ≤ X + β + Q := by omega
  zify at *
  have e1 : (k + 1 - 2 * P : ℤ) * X ≤ 2 * α * X :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e2 : (k + 1 - 2 * P : ℤ) * (k + 1 - β - Q) ≤ (k + 1 - 2 * P : ℤ) * X :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : (0 : ℤ) ≤ P * Q := by positivity
  have e4 : (0 : ℤ) ≤ P * β := by positivity
  have e5 : (k : ℤ) * (4 * d + 2 * P + Q) ≤ k * k :=
    mul_le_mul_of_nonneg_left hsize (by positivity)
  nlinarith

/-! ## 4. Host-independent embedding theorem -/

/-- Dense side: if `U` spans minimum degree at least `|C| - 1` and consists of heavy vertices,
then every forest with core `C` embeds. -/
theorem embed_of_dense (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsAcyclic)
    {C : Finset W} (hC : IsCore T C) (U : Finset V) (hU : U.Nonempty)
    (hdeg : ∀ u ∈ U, #C ≤ #(G.neighborFinset u ∩ U) + 1)
    (hheavy : ∀ u ∈ U, Fintype.card W ≤ G.degree u + 1) : T.IsContained G := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hcU : #C ≤ #U := by
    have : G.neighborFinset u₀ ∩ U ⊆ U.erase u₀ := fun v hv => by
      simp only [mem_inter, mem_neighborFinset] at hv
      exact mem_erase.2 ⟨hv.1.ne', hv.2⟩
    have h1 := card_le_card this
    rw [card_erase_of_mem hu₀] at h1
    have h2 := hdeg u₀ hu₀
    have h3 : 0 < #U := card_pos.2 ⟨u₀, hu₀⟩
    omega
  have hlt : ∀ {S : Finset W} {x}, S ⊆ C → x ∈ C → x ∉ S → #S < #C := fun h hx hxS =>
    card_lt_card ⟨h, fun h' => hxS (h' hx)⟩
  obtain ⟨f, hf, hfU, _⟩ := greedy_extend T G (fun _ => U) ∅ (fun _ => u₀)
    ⟨by simp, by simp⟩ (by simp) C (empty_subset _)
    (fun S _ _ hne => by
      obtain ⟨x, hx, h⟩ := forest_peel hT S (ne_empty_iff_nonempty.1 hne)
      exact ⟨x, hx, by simp, h⟩)
    (fun S f x _ hS hx hxS _ _ _ =>
      exists_fresh (Z := S) (fun y hy _ => hy) ((hlt hS hx hxS).trans_le hcU))
    (fun S f x p _ hS hx hxS _ hfD hp _ => by
      have h1 := hlt hS hx hxS
      have h2 := hdeg _ (hfD p hp)
      have h3 : 0 < #S := card_pos.2 ⟨p, hp⟩
      obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (Z := S.erase p) (f := f)
        (R := G.neighborFinset (f p) ∩ U)
        (fun y hy hyR => mem_erase.2 ⟨by rintro rfl; simp at hyR, hy⟩)
        (by rw [card_erase_of_mem hp]; omega)
      simp only [mem_inter, mem_neighborFinset] at hw
      exact ⟨w, hw.2, hw', hw.1⟩)
  obtain ⟨g, hg, _⟩ := support_core_extend T G hC f hf
    (fun p hp _ => hheavy _ (hfU p hp))
  exact contained_of_good hg

/-- Sparse side: `A'`, `B'` are the good vertices of the two host sides. -/
theorem embed_of_bipartite (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsAcyclic)
    {C : Finset W} (hC : IsCore T C) (c : W → Bool) (hc : ∀ x y, T.Adj x y → c x ≠ c y)
    (A A' B' : Finset V) (hA' : A' ⊆ A) (hdisj : Disjoint A B') [Nonempty V]
    (hAc : #(C.filter (fun x => c x = true)) ≤ #A')
    (hBc : #(C.filter (fun x => c x = false)) ≤ #B')
    (hBA' : ∀ b ∈ B', #(C.filter (fun x => c x = true)) ≤ #(G.neighborFinset b ∩ A'))
    (hAB' : ∀ a ∈ A', #(C.filter (fun x => c x = false)) ≤ #(G.neighborFinset a ∩ B'))
    (hBA : ∀ b ∈ B', #(univ.filter (fun x => c x = true)) ≤ #(G.neighborFinset b ∩ A))
    (hheavy : ∀ a ∈ A, Fintype.card W ≤ G.degree a + 1) : T.IsContained G := by
  have hnot : ∀ {v}, v ∈ A → v ∉ B' := fun h h' => (disjoint_left.1 hdisj) h h'
  -- counting used vertices of one colour
  have hcnt : ∀ (S E : Finset W) (x : W) (i : Bool), S ⊆ E → x ∈ E → x ∉ S → c x = i →
      #(S.filter (fun y => c y = i)) < #(E.filter (fun y => c y = i)) := by
    intro S E x i hSE hx hxS hi
    refine card_lt_card ⟨filter_subset_filter _ hSE, fun h => hxS ?_⟩
    exact (mem_filter.1 (h (mem_filter.2 ⟨hx, hi⟩))).1
  -- Stage 1: the core
  obtain ⟨f, hf, hfD, _⟩ := greedy_extend T G (fun x => if c x = true then A' else B') ∅
    (fun _ => Classical.arbitrary V) ⟨by simp, by simp⟩ (by simp) C (empty_subset _)
    (fun S _ _ hne => by
      obtain ⟨x, hx, h⟩ := forest_peel hT S (ne_empty_iff_nonempty.1 hne)
      exact ⟨x, hx, by simp, h⟩)
    (fun S f x _ hS hx hxS _ hfD _ => by
      cases hcx : c x
      · simp only [Bool.false_eq_true, ite_false]
        refine exists_fresh (Z := S.filter (fun y => c y = false)) (fun y hy hyR => ?_)
          ((hcnt S C x false hS hx hxS hcx).trans_le hBc)
        refine mem_filter.2 ⟨hy, ?_⟩
        by_contra h
        have := hfD y hy
        simp only [Bool.not_eq_false] at h
        rw [ite_eq_left h] at this
        exact hnot (hA' this) hyR
      · simp only [ite_true]
        refine exists_fresh (Z := S.filter (fun y => c y = true)) (fun y hy hyR => ?_)
          ((hcnt S C x true hS hx hxS hcx).trans_le hAc)
        refine mem_filter.2 ⟨hy, ?_⟩
        by_contra h
        have := hfD y hy
        rw [ite_eq_right h] at this
        exact hnot (hA' hyR) this)
    (fun S f x p _ hS hx hxS _ hfD hp hxp => by
      have hne := hc x p hxp
      have hp' := hfD p hp
      cases hcx : c x
      · have hcp : c p = true := by rw [hcx] at hne; simpa using hne.symm
        rw [ite_eq_left hcp] at hp'
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (f := f) (R := G.neighborFinset (f p) ∩ B')
          (Z := S.filter (fun y => c y = false)) (fun y hy hyR => by
            refine mem_filter.2 ⟨hy, ?_⟩
            by_contra h
            have := hfD y hy
            simp only [Bool.not_eq_false] at h
            rw [ite_eq_left h] at this
            exact hnot (hA' this) (mem_inter.1 hyR).2)
          ((hcnt S C x false hS hx hxS hcx).trans_le (hAB' _ hp'))
        simp only [mem_inter, mem_neighborFinset] at hw
        exact ⟨w, hw.2, hw', hw.1⟩
      · have hcp : ¬ c p = true := by rw [hcx] at hne; exact fun h => hne h.symm
        rw [ite_eq_right hcp] at hp'
        simp only [ite_true]
        obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (f := f) (R := G.neighborFinset (f p) ∩ A')
          (Z := S.filter (fun y => c y = true)) (fun y hy hyR => by
            refine mem_filter.2 ⟨hy, ?_⟩
            by_contra h
            have := hfD y hy
            rw [ite_eq_right h] at this
            exact hnot (hA' (mem_inter.1 hyR).2) this)
          ((hcnt S C x true hS hx hxS hcx).trans_le (hBA' _ hp'))
        simp only [mem_inter, mem_neighborFinset] at hw
        exact ⟨w, hw.2, hw', hw.1⟩)
  -- Stage 2: leaves of colour `true` go into `A`
  obtain ⟨g, hg, hgD, _⟩ := greedy_extend T G (fun x => if c x = true then A else B') C f hf
    (fun y hy => by
      have := hfD y hy
      split_ifs at this ⊢ with h
      · exact hA' this
      · exact this)
    (C ∪ univ.filter (fun x => c x = true)) subset_union_left
    (fun S h _ hne => hC.peel subset_rfl h hne)
    (fun S f x hCS _ _ hxS _ _ hno => by
      obtain ⟨p, hp, hp'⟩ := hC x (fun h => hxS (hCS h))
      exact absurd ((hp' p).2 rfl) (hno p (hCS hp)))
    (fun S f x p hCS hS hx hxS _ hfD hp hxp => by
      have hcx : c x = true := by
        rcases mem_union.1 hx with h | h
        · exact absurd (hCS h) hxS
        · exact (mem_filter.1 h).2
      have hne := hc x p hxp
      have hcp : ¬ c p = true := by rw [hcx] at hne; exact fun h => hne h.symm
      have hp' := hfD p hp
      rw [ite_eq_right hcp] at hp'
      rw [ite_eq_left hcx]
      obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (f := f) (R := G.neighborFinset (f p) ∩ A)
        (Z := S.filter (fun y => c y = true)) (fun y hy hyR => by
          refine mem_filter.2 ⟨hy, ?_⟩
          by_contra h
          have := hfD y hy
          rw [ite_eq_right h] at this
          exact hnot (mem_inter.1 hyR).2 this)
        ((hcnt S univ x true (subset_univ _) (mem_univ _) hxS hcx).trans_le (hBA _ hp'))
      simp only [mem_inter, mem_neighborFinset] at hw
      exact ⟨w, hw.2, hw', hw.1⟩)
  -- Stage 3: the remaining leaves hang from heavy vertices
  obtain ⟨F, hF, _⟩ := support_core_extend T G
    (C := C ∪ univ.filter (fun x => c x = true))
    (fun x hx => by
      obtain ⟨p, hp, h⟩ := hC x (fun h => hx (mem_union_left _ h))
      exact ⟨p, mem_union_left _ hp, h⟩) g hg
    (fun p hp ⟨x, hx, hxp⟩ => by
      have hcx : ¬ c x = true := fun h => hx (mem_union_right _ (by simp [h]))
      have hcp : c p = true := by
        have := hc x p hxp
        cases h1 : c x <;> cases h2 : c p <;> simp_all
      have := hgD p hp
      rw [ite_eq_left hcp] at this
      exact hheavy _ this)
  exact contained_of_good hF

/-- **Main host theorem.**  `A` is a set of `k` vertices of degree at least `|V \ A| ≥ k`.
A forest on at most `k` vertices, with core `C` having `P` vertices in the smaller colour class
and `Q` in the other, embeds as soon as `4 (P + Q) + 2 P + Q ≤ k + 8`. -/
theorem embed_few_core (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsAcyclic)
    {C : Finset W} (hC : IsCore T C)
    (c : W → Bool) (hc : ∀ x y, T.Adj x y → c x ≠ c y)
    (A : Finset V) (hA : A.Nonempty) (hAB : #A ≤ #Aᶜ) (hdeg : ∀ a ∈ A, #Aᶜ ≤ G.degree a)
    (hW : Fintype.card W ≤ #A)
    (hsmall : 2 * #(univ.filter (fun x => c x = true)) ≤ #A)
    (hsize : 4 * #C + 2 * #(C.filter (fun x => c x = true)) +
      #(C.filter (fun x => c x = false)) ≤ #A + 8) : T.IsContained G := by
  have hheavy : ∀ a ∈ A, Fintype.card W ≤ G.degree a + 1 := fun a ha => by
    have := hdeg a ha; omega
  by_cases hcase : ∃ U ⊆ A, U.Nonempty ∧ ∀ u ∈ U, #C ≤ #(G.neighborFinset u ∩ U) + 1
  · obtain ⟨U, hUA, hU, h⟩ := hcase
    exact embed_of_dense T G hT hC U hU h (fun u hu => hheavy u (hUA hu))
  push Not at hcase
  have hC2 : 2 ≤ #C := by
    obtain ⟨u, _, h⟩ := hcase A subset_rfl hA; omega
  obtain ⟨d, hd⟩ : ∃ d, #C = d + 2 := ⟨#C - 2, by omega⟩
  have hsum := degenerate_sum G d A (fun U hU hne => by
    obtain ⟨u, hu, h⟩ := hcase U hU hne; exact ⟨u, hu, by omega⟩)
  have hmiss : ∑ a ∈ A, #(Aᶜ \ G.neighborFinset a) ≤ 2 * d * #A :=
    (sum_le_sum (fun a ha => miss_le G A a (hdeg a ha))).trans hsum
  have : Nonempty V := ⟨hA.choose⟩
  set k := #A with hk
  set P := #(C.filter (fun x => c x = true)) with hP
  set Q := #(C.filter (fun x => c x = false)) with hQ
  set Bg := Aᶜ.filter (fun b => k ≤ 2 * #(G.neighborFinset b ∩ A)) with hBg
  set Bb := Aᶜ.filter (fun b => ¬ k ≤ 2 * #(G.neighborFinset b ∩ A)) with hBb
  set Ag := A.filter (fun a => Q ≤ #(G.neighborFinset a ∩ Bg)) with hAg
  set Ab := A.filter (fun a => ¬ Q ≤ #(G.neighborFinset a ∩ Bg)) with hAb
  have hBcard : #Bg + #Bb = #Aᶜ := card_filter_add_card_filter_not _
  have hAcard : #Ag + #Ab = k := card_filter_add_card_filter_not _
  have hsplit : ∀ a, #(Aᶜ \ G.neighborFinset a) =
      #(Bg \ G.neighborFinset a) + #(Bb \ G.neighborFinset a) := by
    intro a
    rw [← card_union_of_disjoint, ← union_sdiff_distrib, filter_union_filter_not_eq]
    exact (disjoint_filter_filter_not _ _ _).mono sdiff_subset sdiff_subset
  have h1 : #Ab * (#Bg + 1 - Q) ≤ ∑ a ∈ A, #(Bg \ G.neighborFinset a) := by
    refine le_trans ?_ (sum_le_sum_of_subset (filter_subset _ _ : Ab ⊆ A))
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ (fun a ha => ?_)
    have e1 := (mem_filter.1 ha).2
    have e2 := card_sdiff_add_card_inter Bg (G.neighborFinset a)
    rw [inter_comm] at e2
    omega
  have h2 : #Bb * k ≤ 2 * ∑ a ∈ A, #(Bb \ G.neighborFinset a) := by
    rw [swap_miss, mul_sum, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ (fun b hb => ?_)
    have e1 := (mem_filter.1 hb).2
    have e2 := card_sdiff_add_card_inter A (G.neighborFinset b)
    rw [inter_comm] at e2
    omega
  simp only [hsplit, sum_add_distrib] at hmiss
  have hPQ : P + Q = #C := by
    have := card_filter_add_card_filter_not (s := C) (fun x => c x = true)
    simpa [hP, hQ] using this
  obtain ⟨hQg, hα⟩ := arith_core (k := k) (d := d) (P := P) (Q := Q) (α := #Ab) (β := #Bb)
    (g := #Bg) (b := #Aᶜ) (card_pos.2 hA) hAB hBcard (by nlinarith) (by omega)
  refine embed_of_bipartite T G hT hC c hc A Ag Bg (filter_subset _ _)
    (disjoint_left.2 fun a ha h => (mem_compl.1 (mem_filter.1 h).1) ha)
    (by omega) hQg ?_ (fun a ha => (mem_filter.1 ha).2) ?_ hheavy
  · intro b hb
    have e1 := (mem_filter.1 hb).2
    have e2 : G.neighborFinset b ∩ A ⊆ (G.neighborFinset b ∩ Ag) ∪ Ab := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
      by_cases hvg : Q ≤ #(G.neighborFinset v ∩ Bg)
      · exact mem_union_left _ (mem_inter.2 ⟨hv1, mem_filter.2 ⟨hv2, hvg⟩⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hv2, hvg⟩)
    have e3 := (card_le_card e2).trans (card_union_le _ _)
    omega
  · intro b hb
    have e1 := (mem_filter.1 hb).2
    omega

/-! ## 5. The literal target for trees with few non-leaf vertices -/

theorem compl_card (A : Finset V) : #Aᶜ = Fintype.card V - #A := card_compl A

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

/-- **Erdős 580 holds, for every `n`, for every tree with at most `(⌊n/2⌋ + 8) / 6` non-leaf
vertices.**  Hypotheses are verbatim those of `Erdos580.erdos_580`, plus the last one. -/
theorem erdos_580_few_nonleaves : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
      ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree →
        6 * (Finset.univ.filter (fun v => T.degree v ≠ 1)).card ≤ n / 2 + 8 →
        T.IsContained G := by
  intro n G hG m hm T hT hs
  have hm0 : 0 < m := by
    obtain ⟨v⟩ := hT.1.nonempty; exact v.pos
  obtain ⟨A, hAH, hAk⟩ := exists_subset_card_eq
    (s := univ.filter (fun v => n ≤ 2 * G.degree v)) (n := n / 2) (by omega)
  have hdeg : ∀ a ∈ A, n - n / 2 ≤ G.degree a := fun a ha => by
    have := (mem_filter.1 (hAH ha)).2; omega
  -- a core of the right size
  obtain ⟨C, hC, hCs⟩ : ∃ C : Finset (Fin m), IsCore T C ∧ 6 * #C ≤ n / 2 + 8 := by
    by_cases h3 : 3 ≤ m
    · exact ⟨_, isCore_nonleaves T hT (by simpa using h3), hs⟩
    · refine ⟨{⟨0, hm0⟩}, fun x hx => ⟨⟨0, hm0⟩, by simp, fun y => ?_⟩, by rw [card_singleton]; omega⟩
      have hx0 : x.val ≠ 0 := fun h => hx (by simp [Fin.ext_iff, h])
      have : Nontrivial (Fin m) := ⟨⟨x, ⟨0, hm0⟩, by simpa [Fin.ext_iff] using hx0⟩⟩
      have huniq : ∀ y, T.Adj x y → y = ⟨0, hm0⟩ := fun y hy => by
        have := hy.ne
        rw [Ne, Fin.ext_iff] at this
        apply Fin.ext; simp only; omega
      refine ⟨huniq y, ?_⟩
      rintro rfl
      obtain ⟨z, hz⟩ := hT.1.preconnected.exists_adj_of_nontrivial x
      exact huniq z hz ▸ hz
  -- a proper two-colouring whose `true` class is the smaller one
  obtain ⟨c, hc, hsm⟩ : ∃ c : Fin m → Bool, (∀ x y, T.Adj x y → c x ≠ c y) ∧
      2 * #(univ.filter (fun x => c x = true)) ≤ #A := by
    obtain ⟨c₀⟩ := hT.colorable_two
    let c : Fin m → Bool := fun x => decide (c₀ x = 0)
    have hc : ∀ x y, T.Adj x y → c x ≠ c y := fun x y h => by
      have h1 := c₀.valid h
      have h2 := (c₀ x).isLt; have h3 := (c₀ y).isLt
      simp only [c, ne_eq, decide_eq_decide, Fin.ext_iff] at h1 ⊢
      simp only [Fin.isValue, Fin.val_zero]; omega
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun x => c x = true)
    rw [card_univ, Fintype.card_fin] at hsum
    by_cases h : 2 * #(univ.filter (fun x => c x = true)) ≤ #A
    · exact ⟨c, hc, h⟩
    · refine ⟨fun x => !c x, fun x y hxy h => hc x y hxy (by simpa using h), ?_⟩
      have : (univ.filter (fun x => (!c x) = true)) = univ.filter (fun x => ¬ c x = true) := by
        ext; simp
      rw [this]; omega
  have hPQ := card_filter_add_card_filter_not (s := C) (fun x => c x = true)
  simp only [Bool.not_eq_true] at hPQ
  exact embed_few_core T G hT.2 hC c hc A (card_pos.1 (by omega))
    (by rw [compl_card, Fintype.card_fin]; omega)
    (fun a ha => by rw [compl_card, Fintype.card_fin, hAk]; exact hdeg a ha)
    (by rw [Fintype.card_fin]; omega) hsm (by omega)

/-- Unconditional corollary: every tree with at most two non-leaf vertices
(stars and double stars), for every `n`. -/
theorem erdos_580_double_stars (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (h4 : 4 ≤ m) (h2 : (Finset.univ.filter (fun v => T.degree v ≠ 1)).card ≤ 2) :
    T.IsContained G :=
  erdos_580_few_nonleaves n G hG m hm T hT (by omega)

/-- Necessary condition on a counterexample: it has more than `(⌊n/2⌋ + 8) / 6` non-leaves. -/
theorem counterexample_many_nonleaves (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hno : ¬ T.IsContained G) :
    n / 2 + 8 < 6 * (Finset.univ.filter (fun v => T.degree v ≠ 1)).card := by
  by_contra h
  exact hno (erdos_580_few_nonleaves n G hG m hm T hT (by omega))

/-! ## 6. Rank form of Hall's condition and the pinned extension -/

omit [Fintype V] [Fintype W] in
/-- Bottleneck rank criterion for distinct representatives avoiding forbidden sets. -/
theorem rank_sdr (Y : Finset W) (B : Finset V) (F : W → Finset V) (w : W → ℕ)
    (hF : ∀ y ∈ Y, #(F y) ≤ w y)
    (hrank : ∀ S ⊆ Y, S.Nonempty → ∃ y ∈ S, w y + #S ≤ #B) :
    ∃ g : Y → V, Function.Injective g ∧ ∀ y, g y ∈ B ∧ g y ∉ F y := by
  have := (all_card_le_biUnion_card_iff_exists_injective (fun y : Y => B \ F y)).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨y, hy, h⟩ := hrank (s.map (Function.Embedding.subtype _))
      (fun a ha => by obtain ⟨b, _, rfl⟩ := mem_map.1 ha; exact b.2) (by simpa using hs)
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    rw [card_map] at h
    have h1 := card_le_card (subset_biUnion_of_mem (fun y : Y => B \ F y) hb)
    have h2 := le_card_sdiff (F b) B
    have h3 := hF b b.2
    simp only [Function.Embedding.subtype_apply] at h
    omega)
  obtain ⟨g, hg, h⟩ := this
  exact ⟨g, hg, fun y => mem_sdiff.1 (h y)⟩

/-- Total omission cost of the neighbourhood of `y`. -/
noncomputable def cost (T : SimpleGraph W) (G : SimpleGraph V) (X : Finset W) (B : Finset V)
    (f : W → V) (y : W) : ℕ :=
  ∑ x ∈ X.filter (fun x => T.Adj y x), #(B \ G.neighborFinset (f x))

/-- Integrated pinned extension: an independent set `Y` of non-support core vertices is placed
in `B`, the rest of the core is embedded by `f` outside `B`, and leaves are added greedily. -/
theorem pinned_core_extend (T : SimpleGraph W) (G : SimpleGraph V) {C Y : Finset W}
    (hC : IsCore T C) (hind : ∀ x ∈ Y, ∀ y ∈ Y, ¬ T.Adj x y)
    (B : Finset V) (f : W → V) (hf : Good T G (C \ Y) f) (hfB : ∀ x ∈ C \ Y, f x ∉ B)
    (hleaf : ∀ p ∈ C, (∃ x ∉ C, T.Adj x p) → p ∉ Y ∧ Fintype.card W ≤ G.degree (f p) + 1)
    (hrank : ∀ S ⊆ Y, S.Nonempty → ∃ y ∈ S, cost T G (C \ Y) B f y + #S ≤ #B) :
    T.IsContained G := by
  obtain ⟨g, hg, hgB⟩ := rank_sdr Y B
    (fun y => ((C \ Y).filter (fun x => T.Adj y x)).biUnion (fun x => B \ G.neighborFinset (f x)))
    (cost T G (C \ Y) B f) (fun y _ => card_biUnion_le) hrank
  let F : W → V := fun x => if h : x ∈ Y then g ⟨x, h⟩ else f x
  have F1 : ∀ x (h : x ∈ Y), F x = g ⟨x, h⟩ := fun x h => by simp [F, h]
  have F2 : ∀ x, x ∉ Y → F x = f x := fun x h => by simp [F, h]
  have cross : ∀ y ∈ Y, ∀ x ∈ C, x ∉ Y → T.Adj y x → G.Adj (F y) (F x) := by
    intro y hy x hx hxY hyx
    rw [F1 y hy, F2 x hxY]
    have h := (hgB ⟨y, hy⟩).2
    by_contra hn
    refine h (mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_sdiff.2 ⟨hx, hxY⟩, hyx⟩, ?_⟩)
    exact mem_sdiff.2 ⟨(hgB _).1, fun h' => hn ((mem_neighborFinset _ _ _).1 h').symm⟩
  have hF : Good T G C F := by
    constructor
    · intro a ha b hb hab
      by_cases h1 : a ∈ Y <;> by_cases h2 : b ∈ Y
      · rw [F1 a h1, F1 b h2] at hab
        simpa using hg hab
      · rw [F1 a h1, F2 b h2] at hab
        exact absurd (hab ▸ (hgB _).1) (hfB b (mem_sdiff.2 ⟨hb, h2⟩))
      · rw [F2 a h1, F1 b h2] at hab
        exact absurd (hab ▸ (hgB _).1) (hfB a (mem_sdiff.2 ⟨ha, h1⟩))
      · rw [F2 a h1, F2 b h2] at hab
        exact hf.1 (mem_coe.2 (mem_sdiff.2 ⟨ha, h1⟩)) (mem_coe.2 (mem_sdiff.2 ⟨hb, h2⟩)) hab
    · intro a ha b hb hab
      by_cases h1 : a ∈ Y <;> by_cases h2 : b ∈ Y
      · exact absurd hab (hind a h1 b h2)
      · exact cross a h1 b hb h2 hab
      · exact (cross b h2 a ha h1 hab.symm).symm
      · rw [F2 a h1, F2 b h2]
        exact hf.2 a (mem_sdiff.2 ⟨ha, h1⟩) b (mem_sdiff.2 ⟨hb, h2⟩) hab
  obtain ⟨F', hF', _⟩ := support_core_extend T G hC F hF (fun p hp hx => by
    obtain ⟨h1, h2⟩ := hleaf p hp hx
    rwa [F2 p h1])
  exact contained_of_good hF'

/-- Weighted incidence obstruction carried by every surviving host. -/
theorem pinned_obstruction (T : SimpleGraph W) (G : SimpleGraph V) {C Y : Finset W}
    (hC : IsCore T C) (hind : ∀ x ∈ Y, ∀ y ∈ Y, ¬ T.Adj x y)
    (B : Finset V) (f : W → V) (hf : Good T G (C \ Y) f) (hfB : ∀ x ∈ C \ Y, f x ∉ B)
    (hleaf : ∀ p ∈ C, (∃ x ∉ C, T.Adj x p) → p ∉ Y ∧ Fintype.card W ≤ G.degree (f p) + 1)
    (hno : ¬ T.IsContained G) :
    ∃ S ⊆ Y, S.Nonempty ∧ (∀ y ∈ S, #B < cost T G (C \ Y) B f y + #S) ∧
      #S * (#B + 1 - #S) ≤
        ∑ x ∈ C \ Y, #(S.filter (fun y => T.Adj y x)) * #(B \ G.neighborFinset (f x)) := by
  by_contra hc
  refine hno (pinned_core_extend T G hC hind B f hf hfB hleaf fun S hS hne => ?_)
  by_contra h
  push Not at h
  refine hc ⟨S, hS, hne, h, ?_⟩
  have h1 : #S * (#B + 1 - #S) ≤ ∑ y ∈ S, cost T G (C \ Y) B f y := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun y hy => by have := h y hy; omega)
  refine h1.trans (le_of_eq ?_)
  simp only [cost, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]

/-! ## 7. Reductions of the target -/

/-- The target at a fixed order `n`. -/
def TargetAt (n : ℕ) : Prop := ∀ G : SimpleGraph (Fin n),
  n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
    ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree → T.IsContained G

/-- Order `2k` implies order `2k+1` (delete any vertex, here the last). -/
theorem targetAt_odd {k : ℕ} (h : TargetAt (2 * k)) : TargetAt (2 * k + 1) := by
  intro G hG m hm T hT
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
  obtain ⟨φ⟩ := h G' (by omega) m (by omega) T hT
  exact ⟨⟨⟨fun x => e (φ x), fun {a b} hab => (hG' _ _).1 (φ.toHom.map_rel hab)⟩,
    fun a b hab => φ.injective (e.injective hab)⟩⟩

/-- It suffices to prove the target at even orders. -/
theorem target_of_even (h : ∀ k, TargetAt (2 * k)) (n : ℕ) : TargetAt n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact h k
  · exact targetAt_odd (h k)

/-- Lossless normal form at order `2k`: below any host there is a host in which the heavy side
`A` has size `k` and exact degrees `k`, `Aᶜ` is independent, and `G[A]` is unchanged. -/
theorem normal_form {k : ℕ} (G : SimpleGraph V) (A : Finset V) (hA : #A = k)
    (hdeg : ∀ a ∈ A, k ≤ G.degree a) :
    ∃ H ≤ G, (∀ a ∈ A, H.degree a = k) ∧ (∀ u ∉ A, ∀ v ∉ A, ¬ H.Adj u v) ∧
      ∀ u ∈ A, ∀ v ∈ A, (H.Adj u v ↔ G.Adj u v) := by
  have hR : ∀ a, ∃ R : Finset V, a ∈ A →
      R ⊆ G.neighborFinset a \ A ∧ #R = k - #(G.neighborFinset a ∩ A) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 := card_sdiff_add_card_inter (G.neighborFinset a) A
      rw [card_neighborFinset_eq_degree] at h1
      have h2 := hdeg a ha
      obtain ⟨R, hR⟩ := exists_subset_card_eq (s := G.neighborFinset a \ A)
        (n := k - #(G.neighborFinset a ∩ A)) (by omega)
      exact ⟨R, fun _ => hR⟩
    · exact ⟨∅, fun h => absurd h ha⟩
  choose R hR using hR
  obtain ⟨H, hHadj⟩ : ∃ H : SimpleGraph V, ∀ u v, H.Adj u v ↔
      G.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ A ∧ v ∉ A ∧ v ∈ R u) ∨
        (v ∈ A ∧ u ∉ A ∧ u ∈ R v)) :=
    ⟨{ Adj := fun u v => G.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ A ∧ v ∉ A ∧ v ∈ R u) ∨
        (v ∈ A ∧ u ∉ A ∧ u ∈ R v))
       symm := ⟨fun u v h => ⟨h.1.symm, by tauto⟩⟩
       loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }, fun _ _ => Iff.rfl⟩
  refine ⟨H, fun u v h => ((hHadj u v).1 h).1, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2⟩ := hR a ha
    have hN : H.neighborFinset a = (G.neighborFinset a ∩ A) ∪ R a := by
      ext v
      simp only [mem_neighborFinset, hHadj, mem_union, mem_inter]
      constructor
      · tauto
      · rintro (h | h)
        · tauto
        · have := mem_sdiff.1 (h1 h)
          rw [mem_neighborFinset] at this
          tauto
    have h3 : #(G.neighborFinset a ∩ A) ≤ k := hA ▸ card_le_card inter_subset_right
    rw [← card_neighborFinset_eq_degree, hN, card_union_of_disjoint, h2]
    · omega
    · exact disjoint_left.2 fun v hv hv' =>
        (mem_sdiff.1 (h1 hv')).2 (mem_inter.1 hv).2
  · intro u hu v hv h
    rw [hHadj] at h; tauto
  · intro u hu v hv
    rw [hHadj]; tauto

end Erdos580
