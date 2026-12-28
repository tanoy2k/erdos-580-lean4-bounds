import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Permutation
import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic


/-! Ported to Lean 4.37.1 from https://github.com/tadamcz/erdos548 (commit 4d1fc53, Apache-2.0;
Copyright 2026 Tom Adamczewski / Epoch AI; proof written by GPT-6 Astra; see `external_e548/`).
Changes: surgical imports, `IsTree` field renames, `symm` constructor, `Nat.cast_id`, induction
case name, `isBridge_iff` form. No mathematical change. -/

/-!
# Erdős Problem 548

*Reference:* [erdosproblems.com/548](https://www.erdosproblems.com/548)

## Proof outline

For each permutation word of the host vertices, distinguish its first vertex
as a root image. Count the prefixes of its remaining word which end at a
neighbor of that root image and support a rooted copy of the target tree.

Two reversible word operations provide the induction:
* Rotating the first qualifying prefix past the rest of a prefix gives the
  branch-gluing inequality (`marked_word_gluing_count`).
* Reversing both blocks at a cut moves the root to a newly attached leaf,
  losing at most one state per full word (`rooted_word_leaf_move_count`).

Splitting at a nonleaf root, or deleting a leaf root, then proves
`rooted_word_tree_bound`: the number of all adjacency-marked states is at most
the rooted-copy count plus `(t - 2) * n!` for a target of order `t ≥ 2`.
The marked-state count is exactly `2 * |E(G)| * (n - 1)!`. If the target is
absent, cancellation yields `2 * |E(G)| ≤ (t - 2) * n`, contradicting the
stated density. All counts and injections below are finite and exact.
-/

open SimpleGraph

/- Reversible prefix-block rotation for finite marked-word counting.
No graph-density statement is assumed in this file. -/
namespace Erdos548

/-- A nonempty marked last letter. -/
def MarkedEnd {α : Type*} (N : α → Prop) (l : List α) : Prop :=
  ∃ a, l.getLast? = some a ∧ N a

lemma markedEnd_not_nil {α : Type*} {N : α → Prop} {l : List α}
    (h : MarkedEnd N l) : l ≠ [] := by
  rintro rfl
  obtain ⟨a,ha,_⟩ := h
  simp at ha

lemma markedEnd_append_right {α : Type*} {N : α → Prop} {r x : List α}
    (h : MarkedEnd N (r++x)) (hx : x ≠ []) : MarkedEnd N x := by
  obtain ⟨a,ha,hN⟩ := h
  have hn : x.getLast? ≠ none := fun he => hx (List.getLast?_eq_none_iff.mp he)
  cases he : x.getLast? with
  | none => exact (hn he).elim
  | some b =>
    rw [List.getLast?_append,he] at ha
    change some b = some a at ha
    have hba := Option.some.inj ha
    subst b
    exact ⟨a,he,hN⟩

/-- The displayed word is the first qualifying prefix of any extension. -/
def FirstPrefix {α : Type*} (P : List α → Prop) (r : List α) : Prop :=
  P r ∧ ∀ j < r.length, ¬P (r.take j)

lemma firstPrefix_unique {α : Type*} {P : List α → Prop} {r y r' y' : List α}
    (hr : FirstPrefix P r) (hr' : FirstPrefix P r') (he : r++y=r'++y') :
    r=r' ∧ y=y' := by
  have hlen : r.length=r'.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hh := congrArg (List.take r.length) he
      rw [List.take_left,List.take_append_of_le_length h.le] at hh
      exact hr'.2 r.length h (hh ▸ hr.1)
    · have hh := congrArg (List.take r'.length) he
      rw [List.take_append_of_le_length h.le,List.take_left] at hh
      exact hr.2 r'.length h (hh.symm ▸ hr'.1)
  exact ⟨List.append_inj_left he hlen,List.append_inj_right he hlen⟩

lemma firstPrefix_rotation_injective {α : Type*} {P : List α → Prop}
    {r x y r' x' y' : List α} (hr : FirstPrefix P r) (hr' : FirstPrefix P r')
    (he : (x++(r++y),x.length)=(x'++(r'++y'),x'.length)) :
    ((r++x)++y,r.length+x.length)=((r'++x')++y',r'.length+x'.length) := by
  have hword := congrArg Prod.fst he
  have hlen := congrArg Prod.snd he
  have hx : x=x' := List.append_inj_left hword hlen
  have hs : r++y=r'++y' := List.append_inj_right hword hlen
  obtain ⟨hrEq,hyEq⟩ := firstPrefix_unique hr hr' hs
  subst x'
  subst r'
  subst y'
  rfl

/-- Cut at the first qualifying marked prefix and rotate it past the rest of
an input prefix. Its new prefix is a disjoint difference and hence cannot
belong to the second family. -/
lemma marked_prefix_rotation_exists {α : Type*} [DecidableEq α]
    (N : α → Prop) (A B C : Finset α → Prop)
    (hglue : ∀ R X, Disjoint R X → A R → B X → C (R ∪ X))
    (l : List α) (hl : l.Nodup) (k : ℕ) (hk : k ≤ l.length)
    (hm : MarkedEnd N (l.take k)) (hA : A (l.take k).toFinset)
    (hC : ¬C (l.take k).toFinset) :
    ∃ r x y : List α,
      l=(r++x)++y ∧ k=r.length+x.length ∧
      FirstPrefix (fun q => MarkedEnd N q ∧ A q.toFinset ∧ ¬C q.toFinset) r ∧
      (x=[] ∨ MarkedEnd N x) ∧ ¬B x.toFinset := by
  classical
  let P : List α → Prop := fun q => MarkedEnd N q ∧ A q.toFinset ∧ ¬C q.toFinset
  have hex : ∃ j, j ≤ k ∧ P (l.take j) := ⟨k,le_rfl,hm,hA,hC⟩
  let j := Nat.find hex
  have hjk : j ≤ k := (Nat.find_spec hex).1
  have hjP : P (l.take j) := (Nat.find_spec hex).2
  let r := l.take j
  let x := (l.drop j).take (k-j)
  let y := l.drop k
  have hrlen : r.length=j := by simp only [r,List.length_take]; omega
  have hxlen : x.length=k-j := by
    simp only [x,List.length_take,List.length_drop]
    omega
  have hrx : r++x=l.take k := by
    dsimp only [r,x]
    rw [← List.take_add]
    congr 1
    omega
  have hword : (r++x)++y=l := by
    rw [hrx]
    exact List.take_append_drop k l
  refine ⟨r,x,y,hword.symm,by omega,⟨hjP,?_⟩,?_,?_⟩
  · intro i hi hPi
    have hij : i < j := by omega
    have hp : P (l.take i) := by
      simpa only [r,List.take_take,Nat.min_eq_left hij.le] using hPi
    exact Nat.find_min hex hij ⟨by omega,hp⟩
  · by_cases hx : x=[]
    · exact Or.inl hx
    · exact Or.inr (markedEnd_append_right (hrx.symm ▸ hm) hx)
  · intro hB
    have hnr : (r++x).Nodup := hrx.symm ▸ hl.sublist (List.take_sublist k l)
    have hd : Disjoint r.toFinset x.toFinset := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (List.disjoint_left.mp hnr.disjoint) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    have hh := hglue r.toFinset x.toFinset hd hjP.2.1 hB
    apply hC
    rwa [← List.toFinset_append,hrx] at hh

/-- The relation records the reversible block rotation, without choosing a
particular implementation of the first-prefix search. -/
def PrefixRotation {α : Type*} (P : List α → Prop)
    (u v : List α × ℕ) : Prop :=
  ∃ r x y : List α, u=((r++x)++y,r.length+x.length) ∧
    v=(x++(r++y),x.length) ∧ FirstPrefix P r

lemma prefixRotation_left_unique {α : Type*} {P : List α → Prop}
    {u u' v : List α × ℕ} (h : PrefixRotation P u v) (h' : PrefixRotation P u' v) : u=u' := by
  obtain ⟨r,x,y,rfl,hv,hr⟩ := h
  obtain ⟨r',x',y',rfl,hv',hr'⟩ := h'
  exact firstPrefix_rotation_injective hr hr' (hv.symm.trans hv')

noncomputable def allowedWordCuts {α : Type*} (W : Finset (List α)) (m : ℕ)
    (N : α → Prop) : Finset (List α × ℕ) := by
  classical
  exact (W ×ˢ Finset.range (m+1)).filter (fun p => p.2=0 ∨ MarkedEnd N (p.1.take p.2))

noncomputable def goodWordCuts {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A : Finset α → Prop) :
    Finset (List α × ℕ) := by
  classical
  exact (W ×ˢ Finset.range (m+1)).filter
    (fun p => MarkedEnd N (p.1.take p.2) ∧ A (p.1.take p.2).toFinset)

lemma goodWordCuts_subset_allowed {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A : Finset α → Prop) :
    goodWordCuts W m N A ⊆ allowedWordCuts W m N := by
  classical
  intro p hp
  obtain ⟨hp,hm,_⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,Or.inr hm⟩

lemma goodWordCuts_mono {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A C : Finset α → Prop)
    (hCA : ∀ X, C X → A X) : goodWordCuts W m N C ⊆ goodWordCuts W m N A := by
  classical
  intro p hp
  obtain ⟨hp,hm,hC⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,hm,hCA _ hC⟩

/-- The exact finite marked-word gluing inequality. The ambient word family
must be closed under permutation; every word is repetition-free. -/
lemma marked_word_gluing_count {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A B C : Finset α → Prop)
    (hlen : ∀ l ∈ W, l.length=m) (hnodup : ∀ l ∈ W, l.Nodup)
    (hperm : ∀ l ∈ W, ∀ l', l'.Perm l → l' ∈ W)
    (hCA : ∀ X, C X → A X)
    (hglue : ∀ R X, Disjoint R X → A R → B X → C (R ∪ X)) :
    (goodWordCuts W m N A).card + (goodWordCuts W m N B).card ≤
      (allowedWordCuts W m N).card + (goodWordCuts W m N C).card := by
  classical
  let D := goodWordCuts W m N A \ goodWordCuts W m N C
  let E := allowedWordCuts W m N \ goodWordCuts W m N B
  let P : List α → Prop := fun q => MarkedEnd N q ∧ A q.toFinset ∧ ¬C q.toFinset
  have hex : ∀ u : ↥D, ∃ v : ↥E, PrefixRotation P u.val v.val := by
    rintro ⟨⟨l,k⟩,hu⟩
    obtain ⟨huA,huC⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hbase,hm,hA⟩ := Finset.mem_filter.mp huA
    obtain ⟨hlW,hkr⟩ := Finset.mem_product.mp hbase
    have hlm := hlen l hlW
    have hk : k ≤ l.length := by have := Finset.mem_range.mp hkr; omega
    have hC : ¬C (l.take k).toFinset := by
      intro hc
      exact huC (Finset.mem_filter.mpr ⟨hbase,hm,hc⟩)
    obtain ⟨r,x,y,hword,hcut,hr,hx,hBx⟩ :=
      marked_prefix_rotation_exists N A B C hglue l (hnodup l hlW) k hk hm hA hC
    let q := x++(r++y)
    have hqperm : q.Perm l := by
      rw [hword]
      simpa only [q,List.append_assoc] using
        (List.perm_append_comm (l₁:=x) (l₂:=r)).append_right y
    have hqW : q ∈ W := hperm l hlW q hqperm
    have hqLen : q.length=m := (List.Perm.length_eq hqperm).trans hlm
    have hxle : x.length ≤ m := by simp only [q,List.length_append] at hqLen; omega
    have htake : q.take x.length=x := List.take_left
    have hqBase : (q,x.length) ∈ W ×ˢ Finset.range (m+1) :=
      Finset.mem_product.mpr ⟨hqW,Finset.mem_range.mpr (by omega)⟩
    have hqAllowed : (q,x.length) ∈ allowedWordCuts W m N := by
      apply Finset.mem_filter.mpr
      refine ⟨hqBase,?_⟩
      rcases hx with hx | hx
      · exact Or.inl (hx ▸ rfl)
      · exact Or.inr (htake.symm ▸ hx)
    have hqNot : (q,x.length) ∉ goodWordCuts W m N B := by
      intro hh
      have hb := (Finset.mem_filter.mp hh).2.2
      rw [htake] at hb
      exact hBx hb
    refine ⟨⟨(q,x.length),Finset.mem_sdiff.mpr ⟨hqAllowed,hqNot⟩⟩,r,x,y,?_,rfl,hr⟩
    exact Prod.ext hword hcut
  choose f hf using hex
  have hi : Function.Injective f := by
    intro u u' he
    apply Subtype.ext
    apply prefixRotation_left_unique (hf u)
    rw [he]
    exact hf u'
  have hcard : D.card ≤ E.card := Finset.card_le_card_of_injective hi
  have hAC := Finset.card_sdiff_add_card_eq_card (goodWordCuts_mono W m N A C hCA)
  have hBE := Finset.card_sdiff_add_card_eq_card (goodWordCuts_subset_allowed W m N B)
  change (goodWordCuts W m N A \ goodWordCuts W m N C).card ≤
    (allowedWordCuts W m N \ goodWordCuts W m N B).card at hcard
  omega

end Erdos548

/- Exact cardinalities of permutation words and marked prefixes. -/
namespace Erdos548
attribute [local instance] Classical.propDecidable

noncomputable def permutationWords {α : Type*} [DecidableEq α] (l : List α) :
    Finset (List α) := l.permutations.toFinset

lemma mem_permutationWords {α : Type*} [DecidableEq α] (l q : List α) :
    q ∈ permutationWords l ↔ q.Perm l := by
  simp only [permutationWords,List.mem_toFinset,List.mem_permutations]

lemma permutationWords_card {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) :
    (permutationWords l).card=l.length.factorial := by
  rw [permutationWords,List.toFinset_card_of_nodup (List.nodup_permutations l hl),
    List.length_permutations]

lemma markedEnd_take_succ {α : Type*} (N : α → Prop) (l : List α) (i : ℕ)
    (hi : i < l.length) : MarkedEnd N (l.take (i+1)) ↔ N l[i] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [MarkedEnd,List.getLast?_concat,Option.some.injEq]
  constructor
  · rintro ⟨a,he,ha⟩
    exact he.symm ▸ ha
  · intro h
    exact ⟨l[i],rfl,h⟩

lemma markedEnd_take_pos {α : Type*} {N : α → Prop} {l : List α} {k : ℕ}
    (h : MarkedEnd N (l.take k)) : 0 < k := by
  by_contra hn
  have hk : k=0 := by omega
  rw [hk,List.take_zero] at h
  exact markedEnd_not_nil h rfl

lemma markedEnd_take_iff {α : Type*} (N : α → Prop) (l : List α) (k : ℕ)
    (hk : k ≤ l.length) :
    MarkedEnd N (l.take k) ↔ ∃ h : 0<k, N (l[k-1]'(by omega)) := by
  constructor
  · intro h
    have hp := markedEnd_take_pos h
    refine ⟨hp,?_⟩
    have hh := (markedEnd_take_succ N l (k-1) (by omega)).mp
      (show MarkedEnd N (l.take ((k-1)+1)) from by simpa only [Nat.sub_add_cancel hp] using h)
    exact hh
  · rintro ⟨hp,h⟩
    have hh := (markedEnd_take_succ N l (k-1) (by omega)).mpr h
    simpa only [Nat.sub_add_cancel hp] using hh

lemma marked_prefix_card {α : Type*} [DecidableEq α] (N : α → Prop)
    (l : List α) (hl : l.Nodup) :
    (Finset.filter (fun k => MarkedEnd N (l.take k)) (Finset.range (l.length+1))).card =
      (l.toFinset.filter N).card := by
  classical
  let F := Finset.filter (fun k => MarkedEnd N (l.take k)) (Finset.range (l.length+1))
  have hk : ∀ k ∈ F, k ≤ l.length := by
    intro k hk
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hp : ∀ k ∈ F, 0 < k := fun k hk => markedEnd_take_pos (Finset.mem_filter.mp hk).2
  let f : (k : ℕ) → k ∈ F → α := fun k h => l[k-1]'(by have := hk k h; have := hp k h; omega)
  apply Finset.card_bij f
  · intro k h
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    exact ((markedEnd_take_iff N l k (hk k h)).mp (Finset.mem_filter.mp h).2).2
  · intro k h j hj he
    have hh : k-1=j-1 := hl.getElem_inj_iff.mp he
    have := hp k h
    have := hp j hj
    omega
  · intro a ha
    obtain ⟨haL,haN⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,hi,hia⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp haL)
    have hm : MarkedEnd N (l.take (i+1)) := (markedEnd_take_succ N l i hi).mpr (hia.symm ▸ haN)
    have hF : i+1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hm⟩
    refine ⟨i+1,hF,?_⟩
    simpa only [f,Nat.add_sub_cancel] using hia

lemma goodWordCuts_true_card {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop)
    (hlen : ∀ l ∈ W, l.length=m) (hnodup : ∀ l ∈ W, l.Nodup) :
    (goodWordCuts W m N (fun _ => True)).card =
      ∑ l ∈ W, (l.toFinset.filter N).card := by
  classical
  unfold goodWordCuts
  rw [Finset.card_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [and_true]
  rw [← Finset.card_filter,← hlen l hl,marked_prefix_card N l (hnodup l hl)]

lemma allowedWordCuts_card {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) :
    (allowedWordCuts W m N).card = W.card+(goodWordCuts W m N (fun _ => True)).card := by
  classical
  let E := W.image (fun l => (l,0))
  have hdis : Disjoint E (goodWordCuts W m N (fun _ => True)) := by
    apply Finset.disjoint_left.mpr
    rintro p hp hgood
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hp
    simp only [goodWordCuts,Finset.mem_filter] at hgood
    have hm := hgood.2.1
    simp only [List.take_zero] at hm
    exact markedEnd_not_nil hm rfl
  have he : allowedWordCuts W m N = E ∪ goodWordCuts W m N (fun _ => True) := by
    ext p
    simp only [allowedWordCuts,goodWordCuts,Finset.mem_filter,Finset.mem_product,
      Finset.mem_range,Finset.mem_union,and_true]
    constructor
    · rintro ⟨⟨hl,hk⟩,he | hm⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨p.1,hl,Prod.ext rfl he.symm⟩)
      · exact Or.inr ⟨⟨hl,hk⟩,hm⟩
    · rintro (hp | hp)
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
        exact ⟨⟨hl,by omega⟩,Or.inl rfl⟩
      · exact ⟨hp.1,Or.inr hp.2⟩
  rw [he,Finset.card_union_of_disjoint hdis]
  congr 1
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

end Erdos548

/- Full permutation words, grouped by their first letter. -/
namespace Erdos548
attribute [local instance] Classical.propDecidable

/-- The first letter is a distinguished root, and a marked cut is taken in
the remaining word. The family is allowed to depend on that root. -/
def FullWordQualifies {α : Type*} [DecidableEq α]
    (N : α → α → Prop) (A : α → Finset α → Prop) (l : List α) (k : ℕ) : Prop :=
  ∃ b q, l=b::q ∧ MarkedEnd (N b) (q.take k) ∧ A b (q.take k).toFinset

lemma fullWordQualifies_cons {α : Type*} [DecidableEq α]
    (N : α → α → Prop) (A : α → Finset α → Prop) (b : α) (q : List α) (k : ℕ) :
    FullWordQualifies N A (b::q) k ↔
      MarkedEnd (N b) (q.take k) ∧ A b (q.take k).toFinset := by
  constructor
  · rintro ⟨b',q',he,hm,hA⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨hm,hA⟩
  · rintro ⟨hm,hA⟩
    exact ⟨b,q,rfl,hm,hA⟩

noncomputable def fullGoodWordCuts {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) : Finset (List α × ℕ) :=
  (permutationWords l₀ ×ˢ Finset.range l₀.length).filter
    (fun p => FullWordQualifies N A p.1 p.2)

noncomputable def fullWordCount {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) : ℕ :=
  (fullGoodWordCuts l₀ N A).card

lemma mem_fullGoodWordCuts {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) (l : List α) (k : ℕ) :
    (l,k) ∈ fullGoodWordCuts l₀ N A ↔ l.Perm l₀ ∧ k<l₀.length ∧ FullWordQualifies N A l k := by
  simp only [fullGoodWordCuts,Finset.mem_filter,Finset.mem_product,mem_permutationWords,
    Finset.mem_range,and_assoc]

lemma fullWordCount_eq_sum {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) :
    fullWordCount l₀ N A = ∑ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (A b)).card := by
  classical
  let F := fun b => goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (A b)
  let E := fun b => (F b).image (fun p => (b::p.1,p.2))
  have he : fullGoodWordCuts l₀ N A = l₀.toFinset.biUnion E := by
    ext p
    rcases p with ⟨l,k⟩
    rw [mem_fullGoodWordCuts,Finset.mem_biUnion]
    constructor
    · rintro ⟨hl,hk,b,q,rfl,hm,hA⟩
      obtain ⟨hb,hq⟩ := List.cons_perm_iff_perm_erase.mp hl
      refine ⟨b,List.mem_toFinset.mpr hb,Finset.mem_image.mpr ⟨(q,k),?_,rfl⟩⟩
      have hn : 0 < l₀.length := by have := List.length_pos_of_mem hb; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(mem_permutationWords _ _).mpr hq,Finset.mem_range.mpr (by omega)⟩,hm,hA⟩
    · rintro ⟨b,hb,hp⟩
      obtain ⟨⟨q,j⟩,hq,heq⟩ := Finset.mem_image.mp hp
      have hword : b::q=l := congrArg Prod.fst heq
      have hj : j=k := congrArg Prod.snd heq
      subst l
      subst j
      obtain ⟨hbase,hm,hA⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hk⟩ := Finset.mem_product.mp hbase
      have hbL := List.mem_toFinset.mp hb
      have hn := List.length_pos_of_mem hbL
      refine ⟨List.cons_perm_iff_perm_erase.mpr ⟨hbL,(mem_permutationWords _ _).mp hq⟩,
        by have := Finset.mem_range.mp hk; omega,b,q,rfl,hm,hA⟩
  have hd : (l₀.toFinset : Set α).PairwiseDisjoint E := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨⟨q,k⟩,_,he₁⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨r,j⟩,_,he₂⟩ := Finset.mem_image.mp hq
    have hword := congrArg Prod.fst (he₁.trans he₂.symm)
    exact hbc (List.cons.inj hword).1
  unfold fullWordCount
  rw [he,Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.card_image_of_injective
  rintro ⟨q,k⟩ ⟨r,j⟩ h
  have hq := (List.cons.inj (congrArg Prod.fst h)).2
  have hk : k=j := congrArg Prod.snd h
  exact Prod.ext hq hk

/-- Sum of the numbers of outer words: exactly one full word for every
choice of its head and its outer permutation. -/
lemma sum_outer_words_card {α : Type*} [DecidableEq α] (l₀ : List α) (hl : l₀.Nodup)
    (hne : l₀ ≠ []) :
    (∑ b ∈ l₀.toFinset, (permutationWords (l₀.erase b)).card) = (permutationWords l₀).card := by
  classical
  have hn : 0 < l₀.length := List.length_pos_iff.mpr hne
  have he : ∀ b ∈ l₀.toFinset,
      (permutationWords (l₀.erase b)).card=(l₀.length-1).factorial := by
    intro b hb
    rw [permutationWords_card _ (hl.erase b),List.length_erase_of_mem (List.mem_toFinset.mp hb)]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup hl,permutationWords_card l₀ hl]
  simpa only [Nat.sub_add_cancel hn, Nat.cast_id] using (Nat.factorial_succ (l₀.length-1)).symm

/-- Root-dependent gluing, summed over ALL full permutation words. -/
lemma full_word_gluing_count {α : Type*} [DecidableEq α]
    (l₀ : List α) (hl : l₀.Nodup) (hne : l₀ ≠ [])
    (N : α → α → Prop) (A B C : α → Finset α → Prop)
    (hCA : ∀ b X, C b X → A b X)
    (hglue : ∀ b R X, Disjoint R X → A b R → B b X → C b (R ∪ X)) :
    fullWordCount l₀ N A + fullWordCount l₀ N B ≤
      fullWordCount l₀ N (fun _ _ => True) + (permutationWords l₀).card + fullWordCount l₀ N C := by
  classical
  have hh : ∀ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (A b)).card +
        (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (B b)).card ≤
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (fun _ => True)).card +
        (permutationWords (l₀.erase b)).card +
        (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (C b)).card := by
    intro b hb
    have he := marked_word_gluing_count (permutationWords (l₀.erase b)) (l₀.length-1) (N b)
      (A b) (B b) (C b)
      (fun q hq => ((mem_permutationWords _ _).mp hq).length_eq.trans
        (List.length_erase_of_mem (List.mem_toFinset.mp hb)))
      (fun q hq => ((mem_permutationWords _ _).mp hq).nodup_iff.mpr (hl.erase b))
      (fun q hq q' hp => (mem_permutationWords _ _).mpr
        (hp.trans ((mem_permutationWords _ _).mp hq))) (hCA b) (hglue b)
    rw [allowedWordCuts_card] at he
    omega
  have hs := Finset.sum_le_sum hh
  simp only [Finset.sum_add_distrib] at hs
  rw [sum_outer_words_card l₀ hl hne] at hs
  simpa only [fullWordCount_eq_sum] using hs

end Erdos548

/- An involution on permutation words: reverse the initial block through a
cut and also reverse the remaining block. -/
namespace Erdos548

def reverseWordAt {α : Type*} (l : List α) (c : ℕ) : List α :=
  (l.take c).reverse ++ (l.drop c).reverse

lemma reverseWordAt_perm {α : Type*} (l : List α) (c : ℕ) : (reverseWordAt l c).Perm l := by
  have h := (List.reverse_perm (l.take c)).append (List.reverse_perm (l.drop c))
  simpa only [reverseWordAt,List.take_append_drop] using h

lemma reverseWordAt_involutive {α : Type*} (l : List α) (c : ℕ) :
    reverseWordAt (reverseWordAt l c) c=l := by
  by_cases hc : c ≤ l.length
  · have hrlen : (l.take c).reverse.length=c := by simp only [List.length_reverse,List.length_take]; omega
    have ht : (reverseWordAt l c).take c=(l.take c).reverse := by
      simpa only [reverseWordAt,hrlen] using
        (List.take_left (l₁:=(l.take c).reverse) (l₂:=(l.drop c).reverse))
    have hd : (reverseWordAt l c).drop c=(l.drop c).reverse := by
      simpa only [reverseWordAt,hrlen] using
        (List.drop_left (l₁:=(l.take c).reverse) (l₂:=(l.drop c).reverse))
    rw [reverseWordAt,ht,hd,List.reverse_reverse,List.reverse_reverse,List.take_append_drop]
  · have hlc : l.length ≤ c := by omega
    have he : reverseWordAt l c=l.reverse := by
      simp [reverseWordAt,List.take_of_length_le hlc,List.drop_eq_nil_of_le hlc]
    have hrc : l.reverse.length ≤ c := by simpa using hlc
    rw [he]
    simp [reverseWordAt,List.take_of_length_le hrc,List.drop_eq_nil_of_le hrc]

def reverseCutPair {α : Type*} (p : List α × ℕ) : List α × ℕ :=
  (reverseWordAt p.1 (p.2+1),p.2)

lemma reverseCutPair_involutive {α : Type*} : Function.Involutive (@reverseCutPair α) := by
  rintro ⟨l,k⟩
  exact Prod.ext (reverseWordAt_involutive l (k+1)) rfl

lemma reverseCutPair_injective {α : Type*} : Function.Injective (@reverseCutPair α) :=
  reverseCutPair_involutive.injective

lemma reverseWordAt_decomposition {α : Type*} (b w : α) (p q : List α) :
    reverseWordAt (b::(p++w::q)) (p.length+2) = w::(p.reverse++b::q.reverse) := by
  have he : b::(p++w::q) = (b::(p++[w]))++q := by simp only [List.cons_append,List.append_assoc,List.nil_append]
  have hlen : (b::(p++[w])).length=p.length+2 := by simp
  rw [he,← hlen,reverseWordAt,List.take_left,List.drop_left]
  simp only [List.reverse_cons,List.reverse_append,List.cons_append,
    List.nil_append,List.append_assoc,List.reverse_nil]

/-- A first-state loss of at most one per full word, followed by the cut
reversal involution. This is purely finite counting. -/
lemma full_word_transfer_count {α : Type*} [DecidableEq α]
    (l₀ : List α) (N N' : α → α → Prop) (A B : α → Finset α → Prop)
    (hstep : ∀ l, l.Perm l₀ → ∀ k, k<l₀.length → FullWordQualifies N A l k →
      ∀ j, j<k → FullWordQualifies N A l j →
        FullWordQualifies N' B (reverseWordAt l (k+1)) k) :
    fullWordCount l₀ N A ≤ fullWordCount l₀ N' B + (permutationWords l₀).card := by
  classical
  let D := fullGoodWordCuts l₀ N A
  let M := D.filter (fun p => ∃ j, j<p.2 ∧ FullWordQualifies N A p.1 j)
  have hMD : M ⊆ D := Finset.filter_subset _ _
  have hfirst : (D \ M).card ≤ (permutationWords l₀).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have hpD := (Finset.mem_sdiff.mp hp).1
      exact (mem_permutationWords _ _).mpr ((mem_fullGoodWordCuts l₀ N A p.1 p.2).mp hpD).1
    · intro p hp q hq he
      have hpD := (mem_fullGoodWordCuts l₀ N A p.1 p.2).mp (Finset.mem_sdiff.mp hp).1
      have hqD := (mem_fullGoodWordCuts l₀ N A q.1 q.2).mp (Finset.mem_sdiff.mp hq).1
      apply Prod.ext he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · apply (Finset.mem_sdiff.mp hq).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,
          p.2,h,he ▸ hpD.2.2⟩
      · apply (Finset.mem_sdiff.mp hp).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,
          q.2,h,he.symm ▸ hqD.2.2⟩
  have hmove : M.card ≤ (fullGoodWordCuts l₀ N' B).card := by
    apply Finset.card_le_card_of_injOn reverseCutPair
    · rintro ⟨l,k⟩ hp
      obtain ⟨hpD,j,hjk,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hk,hs⟩ := (mem_fullGoodWordCuts l₀ N A l k).mp hpD
      exact (mem_fullGoodWordCuts l₀ N' B _ _).mpr
        ⟨(reverseWordAt_perm l (k+1)).trans hl,hk,hstep l hl k hk hs j hjk hj⟩
    · exact fun _ _ _ _ h => reverseCutPair_injective h
  have he := Finset.card_sdiff_add_card_eq_card hMD
  change D.card ≤ (fullGoodWordCuts l₀ N' B).card + (permutationWords l₀).card
  omega

end Erdos548

namespace Erdos548

/-- Attach a set of new leaves to a fixed vertex. -/
def attachLeaves {V : Type*} (S : SimpleGraph V) (r : V) (s : ℕ) :
    SimpleGraph (V ⊕ Fin s) where
  Adj
    | .inl a, .inl b => S.Adj a b
    | .inl a, .inr _ => a = r
    | .inr _, .inl b => b = r
    | .inr _, .inr _ => False
  symm := by constructor; rintro (a | a) (b | b) h <;> first | exact h.symm | exact h
  loopless := by constructor; rintro (a | a) <;> simp

end Erdos548

namespace Erdos548

lemma attach_single_leaf_copy {U V : Type*} (S : SimpleGraph U) (G : SimpleGraph V)
    (r : U) (f : S.Copy G) (w : V) (hw : G.Adj (f r) w) (hfree : w ∉ Set.range f) :
    ∃ F : (attachLeaves S r 1).Copy G,
      (∀ x, F (Sum.inl x) = f x) ∧ F (Sum.inr 0) = w := by
  classical
  let F : U ⊕ Fin 1 → V := Sum.elim f (fun _ => w)
  have hadj : ∀ x y, (attachLeaves S r 1).Adj x y → G.Adj (F x) (F y) := by
    rintro (x | x) (y | y) h
    · exact f.toHom.map_adj h
    · have he : x = r := h
      subst x
      exact hw
    · have he : y = r := h
      subst y
      exact hw.symm
    · exact h.elim
  have hinj : Function.Injective F := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (hfree ⟨x,h⟩).elim
    · exact (hfree ⟨y,h.symm⟩).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  exact ⟨⟨⟨F,fun {x y} h => hadj x y h⟩,hinj⟩,fun _ => rfl,rfl⟩


end Erdos548

/- Rooted graph copies in permutation-word prefixes, and a verified leaf-root
extension by an involution on the full words. -/
open SimpleGraph
namespace Erdos548

/-- A rooted copy supported on the root image and the displayed outer set. -/
def RootedWordFamily {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (b : V) (X : Finset V) : Prop :=
  ∃ f : S.Copy G, f r=b ∧ ∀ x, f x ∈ insert b X

noncomputable def rootedWordCount {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (l₀ : List V) : ℕ :=
  fullWordCount l₀ G.Adj (RootedWordFamily S r G)

lemma rootedWordFamily_mono {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (b : V) {X Y : Finset V}
    (hXY : X ⊆ Y) : RootedWordFamily S r G b X → RootedWordFamily S r G b Y := by
  rintro ⟨f,hfr,hspan⟩
  exact ⟨f,hfr,fun x => (Finset.insert_subset_insert _ hXY) (hspan x)⟩

lemma rooted_word_leaf_move_step {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (l : List V) (hl : l.Nodup)
    (k : ℕ) (hk : k<l.length)
    (hs : FullWordQualifies G.Adj (RootedWordFamily S r G) l k)
    (j : ℕ) (hjk : j<k)
    (hj : FullWordQualifies G.Adj (RootedWordFamily S r G) l j) :
    FullWordQualifies G.Adj (RootedWordFamily (attachLeaves S r 1) (Sum.inr 0) G)
      (reverseWordAt l (k+1)) k := by
  classical
  obtain ⟨b,q,rfl,hm,_⟩ := hs
  have hkq : k ≤ q.length := by simpa only [List.length_cons,Nat.lt_add_one_iff] using hk
  have hj' := (fullWordQualifies_cons G.Adj (RootedWordFamily S r G) b q j).mp hj
  obtain ⟨f,hfr,hspan⟩ := hj'.2
  obtain ⟨w,hw,hbw⟩ := hm
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hw
  let z := q.drop k
  have hq : q=p++w::z := by
    have he := List.take_append_drop k q
    rw [hp] at he
    simpa only [List.append_assoc,List.singleton_append] using he.symm
  have hpk : p.length+1=k := by
    have he := congrArg List.length hp
    simp only [List.length_take,List.length_append,List.length_singleton] at he
    omega
  have hjp : j ≤ p.length := by omega
  have htakej : q.take j=p.take j := by
    rw [hq,List.take_append_of_le_length hjp]
  have hnq : q.Nodup := (List.nodup_cons.mp hl).2
  have hnd : (p++w::z).Nodup := hq ▸ hnq
  have hwP : w ∉ p := by
    intro hh
    exact (List.disjoint_left.mp hnd.disjoint) hh List.mem_cons_self
  have hfree : w ∉ Set.range f := by
    rintro ⟨x,hx⟩
    have hh := hspan x
    rw [hx] at hh
    rcases Finset.mem_insert.mp hh with he | he
    · exact hbw.ne he.symm
    · rw [htakej] at he
      exact hwP (List.mem_of_mem_take (List.mem_toFinset.mp he))
  obtain ⟨F,hF,hFw⟩ := attach_single_leaf_copy S G r f w (by rw [hfr]; exact hbw) hfree
  have hrev : reverseWordAt (b::q) (k+1)=w::(p.reverse++b::z.reverse) := by
    rw [hq,← hpk]
    simpa only [Nat.add_assoc] using reverseWordAt_decomposition b w p z
  have hnewtake : (p.reverse++b::z.reverse).take k=p.reverse++[b] := by
    have he : p.reverse++b::z.reverse=(p.reverse++[b])++z.reverse := by
      simp only [List.append_assoc,List.singleton_append]
    have hlen : (p.reverse++[b]).length=k := by
      simp only [List.length_append,List.length_reverse,List.length_singleton]
      exact hpk
    rw [he,← hlen,List.take_left]
  rw [hrev]
  apply (fullWordQualifies_cons G.Adj _ _ _ _).mpr
  constructor
  · rw [hnewtake]
    exact ⟨b,List.getLast?_concat,hbw.symm⟩
  · refine ⟨F,hFw,?_⟩
    rintro (x | x)
    · rw [hF x,hnewtake]
      apply Finset.mem_insert_of_mem
      have hh := hspan x
      rcases Finset.mem_insert.mp hh with hx | hx
      · rw [hx]
        exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _))
      · rw [htakej] at hx
        apply List.mem_toFinset.mpr
        apply List.mem_append_left
        exact List.mem_reverse.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    · have hx : x=0 := Subsingleton.elim _ _
      subst x
      rw [hFw]
      exact Finset.mem_insert_self _ _

lemma rooted_word_leaf_move_count {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (l₀ : List V) (hl : l₀.Nodup) :
    rootedWordCount S r G l₀ ≤
      rootedWordCount (attachLeaves S r 1) (Sum.inr 0) G l₀ + (permutationWords l₀).card := by
  apply full_word_transfer_count
  intro l hlp k hk hs j hjk hj
  exact rooted_word_leaf_move_step S r G l (hlp.nodup_iff.mpr hl) k
    (by rwa [hlp.length_eq]) hs j hjk hj

end Erdos548

/- Rooted copies on two branches meeting at one root, and the corresponding
exact permutation-word counting inequality. -/
open SimpleGraph
namespace Erdos548

lemma rootedWordFamily_iso_iff {U W V : Type*} [DecidableEq V]
    {S : SimpleGraph U} {T : SimpleGraph W} (e : S ≃g T) (r : U)
    (G : SimpleGraph V) (b : V) (X : Finset V) :
    RootedWordFamily T (e r) G b X ↔ RootedWordFamily S r G b X := by
  constructor
  · rintro ⟨f,hfr,hspan⟩
    exact ⟨f.comp e.toCopy,hfr,fun x => hspan (e x)⟩
  · rintro ⟨f,hfr,hspan⟩
    refine ⟨f.comp e.symm.toCopy,?_,fun x => hspan (e.symm x)⟩
    simpa using hfr

lemma rootedWordCount_iso {U W V : Type*} [DecidableEq V]
    {S : SimpleGraph U} {T : SimpleGraph W} (e : S ≃g T) (r : U)
    (G : SimpleGraph V) (l₀ : List V) :
    rootedWordCount T (e r) G l₀=rootedWordCount S r G l₀ := by
  have he : RootedWordFamily T (e r) G=RootedWordFamily S r G := by
    funext b X
    exact propext (rootedWordFamily_iso_iff e r G b X)
  unfold rootedWordCount
  rw [he]

lemma rootedWordFamily_restrict {U V : Type*} [DecidableEq V]
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (b : V) (X : Finset V) : RootedWordFamily T r G b X →
      RootedWordFamily (T.induce A) ⟨r,hr⟩ G b X := by
  rintro ⟨f,hfr,hspan⟩
  exact ⟨f.comp (Copy.induce T A),hfr,fun x => hspan x.val⟩

/-- Two copies agree at the root. Disjoint outer supporting sets ensure that
no other images collide. -/
lemma rootedWordFamily_glue {U V : Type*} [DecidableEq V]
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (b : V) (R X : Finset V) (hd : Disjoint R X)
    (hf : RootedWordFamily (T.induce A) ⟨r,hr⟩ G b R)
    (hg : RootedWordFamily (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ G b X) :
    RootedWordFamily T r G b (R ∪ X) := by
  classical
  obtain ⟨f,hfr,hfspan⟩ := hf
  obtain ⟨g,hgr,hgspan⟩ := hg
  let F : U → V := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else g ⟨x,Or.inl hx⟩
  have hcross : ∀ x : A, ∀ y : (Aᶜ ∪ {r} : Set U), y.val ∉ A → f x ≠ g y := by
    intro x y hy he
    have hgneq : g y ≠ b := by
      intro hb
      have hy' : y=⟨r,Or.inr rfl⟩ := g.injective (hb.trans hgr.symm)
      exact hy (by simpa only [hy'] using hr)
    have hfR : f x ∈ R := (Finset.mem_insert.mp (hfspan x)).resolve_left (fun hh => hgneq (he.symm.trans hh))
    have hgX : g y ∈ X := (Finset.mem_insert.mp (hgspan y)).resolve_left hgneq
    exact Finset.disjoint_left.mp hd hfR (he.symm ▸ hgX)
  have hmap : ∀ {x y}, T.Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa only [F,dif_pos hx,dif_pos hy] using
        (show G.Adj (f ⟨x,hx⟩) (f ⟨y,hy⟩) from f.toHom.map_adj hxy)
    · have hxr := hsep x hx y hy hxy
      subst x
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨r,Or.inr rfl⟩ ⟨y,Or.inl hy⟩ from hxy)
      change G.Adj (g ⟨r,Or.inr rfl⟩) (g ⟨y,Or.inl hy⟩) at he
      simpa only [F,dif_pos hr,dif_neg hy,hfr,hgr] using he
    · have hyr := hsep y hy x hx hxy.symm
      subst y
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨x,Or.inl hx⟩ ⟨r,Or.inr rfl⟩ from hxy)
      change G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨r,Or.inr rfl⟩) at he
      simpa only [F,dif_neg hx,dif_pos hr,hfr,hgr] using he
    · simpa only [F,dif_neg hx,dif_neg hy] using
        (show G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨y,Or.inl hy⟩) from g.toHom.map_adj hxy)
  have hinj : Function.Injective F := by
    intro x y he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have he' : f ⟨x,hx⟩=f ⟨y,hy⟩ := by simpa only [F,dif_pos hx,dif_pos hy] using he
      exact congrArg Subtype.val (f.injective he')
    · exact (hcross ⟨x,hx⟩ ⟨y,Or.inl hy⟩ hy (by simpa only [F,dif_pos hx,dif_neg hy] using he)).elim
    · exact (hcross ⟨y,hy⟩ ⟨x,Or.inl hx⟩ hx (by simpa only [F,dif_neg hx,dif_pos hy] using he.symm)).elim
    · have he' : g ⟨x,Or.inl hx⟩=g ⟨y,Or.inl hy⟩ := by simpa only [F,dif_neg hx,dif_neg hy] using he
      exact congrArg Subtype.val (g.injective he')
  refine ⟨⟨⟨F,hmap⟩,hinj⟩,?_,?_⟩
  · change F r = b
    simpa only [F,dif_pos hr] using hfr
  · intro x
    by_cases hx : x ∈ A
    · change F x ∈ _
      rw [show F x=f ⟨x,hx⟩ by simp only [F,dif_pos hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_left (hfspan ⟨x,hx⟩)
    · change F x ∈ _
      rw [show F x=g ⟨x,Or.inl hx⟩ by simp only [F,dif_neg hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_right (hgspan ⟨x,Or.inl hx⟩)

lemma rooted_word_branch_gluing_count {U V : Type*} [DecidableEq V]
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (l₀ : List V) (hl : l₀.Nodup) (hne : l₀ ≠ []) :
    rootedWordCount (T.induce A) ⟨r,hr⟩ G l₀ +
      rootedWordCount (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ G l₀ ≤
      fullWordCount l₀ G.Adj (fun _ _ => True)+(permutationWords l₀).card+rootedWordCount T r G l₀ := by
  apply full_word_gluing_count l₀ hl hne
  · exact rootedWordFamily_restrict T G A r hr
  · exact rootedWordFamily_glue T G A r hr hsep

end Erdos548

namespace Erdos548

lemma tree_edge_partition {U : Type} (T : SimpleGraph U) (hT : T.IsTree)
    (r s : U) (hrs : T.Adj r s) :
    ∃ A : Set U, r ∈ A ∧ s ∉ A ∧ (T.induce A).IsTree ∧ (T.induce Aᶜ).IsTree ∧
      ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r ∧ y=s := by
  classical
  let D := T \ fromEdgeSet {s(r,s)}
  have hno : ¬D.Reachable r s :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hrs)
  have hdeleted : ∀ {x y}, T.Adj x y → ¬D.Adj x y →
      (x=r ∧ y=s) ∨ (x=s ∧ y=r) := by
    intro x y hxy hn
    have he : s(x,y)=s(r,s) := by
      by_contra he
      apply hn
      exact ⟨hxy,by simp [fromEdgeSet_adj,he]⟩
    exact Sym2.eq_iff.mp he
  have hwalk : ∀ {x y} (p : T.Walk x y),
      (D.Reachable r y ∨ D.Reachable s y) → (D.Reachable r x ∨ D.Reachable s x) := by
    intro x y p
    induction p with
    | nil => exact fun h => h
    | @cons x y z hxy p ih =>
      intro h
      have hy := ih h
      by_cases he : D.Adj x y
      · exact hy.elim (fun h => Or.inl (h.trans he.symm.reachable))
          (fun h => Or.inr (h.trans he.symm.reachable))
      · rcases hdeleted hxy he with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact Or.inl Reachable.rfl
        · exact Or.inr Reachable.rfl
  have hcover : ∀ x, D.Reachable r x ∨ D.Reachable s x := by
    intro x
    obtain ⟨p⟩ := hT.connected.preconnected x r
    exact hwalk p (Or.inl Reachable.rfl)
  let A := (D.connectedComponentMk r).supp
  have hmem : ∀ x, x ∈ A ↔ D.Reachable r x := by
    intro x
    simp only [A,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq,D.reachable_comm]
  have hrA : r ∈ A := (hmem r).mpr Reachable.rfl
  have hsA : s ∉ A := fun h => hno ((hmem s).mp h)
  have hAc : Aᶜ=(D.connectedComponentMk s).supp := by
    ext x
    simp only [Set.mem_compl_iff,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
    constructor
    · intro hx
      exact ((hcover x).resolve_left (fun h => hx ((hmem x).mpr h))).symm
    · intro hx hxa
      exact hno (((hmem x).mp hxa).trans hx)
  have hAconn : (T.induce A).Connected :=
    Connected.mono (show D.induce A ≤ T.induce A from fun _ _ h => h.1)
      (D.connectedComponentMk r).connected_toSimpleGraph
  have hAcconn : (T.induce Aᶜ).Connected := by
    rw [hAc]
    exact Connected.mono (show D.induce (D.connectedComponentMk s).supp ≤
      T.induce (D.connectedComponentMk s).supp from fun _ _ h => h.1)
      (D.connectedComponentMk s).connected_toSimpleGraph
  refine ⟨A,hrA,hsA,⟨hAconn,hT.isAcyclic.induce A⟩,
    ⟨hAcconn,hT.isAcyclic.induce Aᶜ⟩,?_⟩
  intro x hx y hy hxy
  have hn : ¬D.Adj x y := by
    intro h
    exact hy ((hmem y).mpr (((hmem x).mp hx).trans h.reachable))
  rcases hdeleted hxy hn with h | ⟨rfl,rfl⟩
  · exact h
  · exact (hsA hx).elim

end Erdos548

/- A nonleaf root splits a finite tree into two smaller rooted trees. -/
open SimpleGraph
namespace Erdos548

lemma tree_root_partition {U : Type} [Finite U] (T : SimpleGraph U) (hT : T.IsTree)
    (r s z : U) (hrs : T.Adj r s) (hrz : T.Adj r z) (hsz : s ≠ z) :
    ∃ A : Set U, ∃ _hr : r ∈ A,
      (T.induce A).IsTree ∧ (T.induce (Aᶜ ∪ {r})).IsTree ∧
      2 ≤ Nat.card A ∧ 2 ≤ Nat.card (Aᶜ ∪ {r} : Set U) ∧
      Nat.card A < Nat.card U ∧ Nat.card (Aᶜ ∪ {r} : Set U) < Nat.card U ∧
      Nat.card A + Nat.card (Aᶜ ∪ {r} : Set U) = Nat.card U + 1 ∧
      ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r := by
  classical
  obtain ⟨A,hr,hs,hA,hAc,hcut⟩ := tree_edge_partition T hT r s hrs
  have hz : z ∈ A := by
    by_contra hz
    exact hsz (hcut r hr z hz hrz).2.symm
  have hB : (T.induce (Aᶜ ∪ {r})).IsTree := by
    exact ⟨connected_induce_union hAc.connected.preconnected
      Preconnected.of_subsingleton hs (Set.mem_singleton r) hrs.symm,
      hT.isAcyclic.induce _⟩
  have hA2 : 2 ≤ A.ncard := by
    have hh : ({r,z} : Set U) ⊆ A := by simpa only [Set.insert_subset_iff,Set.singleton_subset_iff] using And.intro hr hz
    simpa only [Set.ncard_pair hrz.ne] using Set.ncard_le_ncard hh
  have hB2 : 2 ≤ (Aᶜ ∪ {r}).ncard := by
    have hh : ({s,r} : Set U) ⊆ Aᶜ ∪ {r} := by
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,Set.mem_union,Set.mem_compl_iff,Set.mem_singleton_iff]
      exact ⟨Or.inl hs,Or.inr trivial⟩
    simpa only [Set.ncard_pair hrs.ne.symm] using Set.ncard_le_ncard hh
  have hAlt : A.ncard < Nat.card U := Set.ncard_lt_card (by
    intro he
    exact hs (he ▸ Set.mem_univ s))
  have hBlt : (Aᶜ ∪ {r}).ncard < Nat.card U := Set.ncard_lt_card (by
    intro he
    have hm : z ∈ Aᶜ ∪ {r} := he ▸ Set.mem_univ z
    exact hm.elim (fun hh => hh hz) hrz.ne.symm)
  have hcard : A.ncard + (Aᶜ ∪ {r}).ncard = Nat.card U+1 := by
    rw [Set.union_singleton,Set.ncard_insert_of_notMem (by simpa using hr)]
    rw [← Nat.add_assoc,Set.ncard_add_ncard_compl]
  exact ⟨A,hr,hA,hB,hA2,hB2,hAlt,hBlt,hcard,fun x hx y hy hxy => (hcut x hx y hy hxy).1⟩

end Erdos548

/- Every marked word cut supports any rooted graph of order two. -/
open SimpleGraph
namespace Erdos548

lemma rootedWordFamily_of_card_two {U V : Type*} [Fintype U] [DecidableEq V]
    (T : SimpleGraph U) (r : U) (ht : Fintype.card U = 2)
    (G : SimpleGraph V) (b w : V) (hbw : G.Adj b w) (X : Finset V) (hw : w ∈ X) :
    RootedWordFamily T r G b X := by
  classical
  have hc : Fintype.card ({r}ᶜ : Set U) ≤ 1 := by
    rw [Fintype.card_compl_set,ht]
    simp
  haveI : Subsingleton ({r}ᶜ : Set U) := Fintype.card_le_one_iff_subsingleton.mp hc
  have hnonroot : ∀ x y : U, x ≠ r → y ≠ r → x=y := by
    intro x y hx hy
    exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : ({r}ᶜ : Set U)) ⟨y,hy⟩)
  let F : U → V := fun x => if x=r then b else w
  have hinj : Function.Injective F := by
    intro x y he
    by_cases hx : x=r <;> by_cases hy : y=r
    · exact hx.trans hy.symm
    · exact (hbw.ne (by simpa only [F,if_pos hx,if_neg hy] using he)).elim
    · exact (hbw.ne.symm (by simpa only [F,if_neg hx,if_pos hy] using he)).elim
    · exact hnonroot x y hx hy
  have hadj : ∀ {x y}, T.Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    by_cases hx : x=r <;> by_cases hy : y=r
    · exact (hxy.ne (hx.trans hy.symm)).elim
    · simpa only [F,if_pos hx,if_neg hy] using hbw
    · simpa only [F,if_neg hx,if_pos hy] using hbw.symm
    · exact (hxy.ne (hnonroot x y hx hy)).elim
  refine ⟨⟨⟨F,hadj⟩,hinj⟩,?_,?_⟩
  · change F r=b
    simp only [F,if_pos rfl]
  · intro x
    change F x ∈ _
    by_cases hx : x=r
    · simp only [F,if_pos hx,Finset.mem_insert_self]
    · simpa only [F,if_neg hx] using Finset.mem_insert_of_mem hw

lemma rooted_word_count_base {U V : Type*} [Fintype U] [DecidableEq V]
    (T : SimpleGraph U) (r : U) (ht : Fintype.card U = 2)
    (G : SimpleGraph V) (l₀ : List V) :
    fullWordCount l₀ G.Adj (fun _ _ => True) ≤ rootedWordCount T r G l₀ := by
  classical
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hl,hk,b,q,he,hm,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
  obtain ⟨w,hw,hbw⟩ := hm
  refine (mem_fullGoodWordCuts _ _ _ _ _).mpr ⟨hl,hk,b,q,he,⟨w,hw,hbw⟩,?_⟩
  apply rootedWordFamily_of_card_two T r ht G b w hbw
  exact List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by simpa only [hw] using (show w ∈ some w from rfl)))

end Erdos548

namespace Erdos548

noncomputable def leafRestoreIso {U : Type} (T : SimpleGraph U) (l p : U)
    (hlp : T.Adj l p) (honly : ∀ x, T.Adj l x → x = p) :
    attachLeaves (T.induce {l}ᶜ) ⟨p,hlp.ne.symm⟩ 1 ≃g T := by
  classical
  let f : ({l}ᶜ : Set U) ⊕ Fin 1 → U := Sum.elim Subtype.val (fun _ => l)
  let g : U → ({l}ᶜ : Set U) ⊕ Fin 1 := fun x => if hx : x = l then Sum.inr 0 else Sum.inl ⟨x,hx⟩
  have hfg : Function.RightInverse g f := by
    intro x
    by_cases hx : x = l <;> simp [f,g,hx]
  have hgf : Function.LeftInverse g f := by
    rintro (x | x)
    · have hx : x.val ≠ l := x.property
      simp only [f,Sum.elim_inl,g,dif_neg hx,Subtype.coe_eta]
    · have hx : x = 0 := Subsingleton.elim _ _
      subst x
      simp only [f,Sum.elim_inr,g,dif_pos rfl]
  refine ⟨⟨f,g,hgf,hfg⟩,?_⟩
  rintro (x | x) (y | y)
  · rfl
  · change T.Adj x.val l ↔ x = ⟨p,hlp.ne.symm⟩
    constructor
    · exact fun h => Subtype.ext (honly x.val h.symm)
    · intro h
      rw [h]
      exact hlp.symm
  · change T.Adj l y.val ↔ y = ⟨p,hlp.ne.symm⟩
    constructor
    · exact fun h => Subtype.ext (honly y.val h)
    · intro h
      rw [h]
      exact hlp
  · change T.Adj l l ↔ False
    simp

@[simp] lemma leafRestoreIso_inl {U : Type} (T : SimpleGraph U) (l p : U)
    (hlp : T.Adj l p) (honly : ∀ x, T.Adj l x → x = p) (x : ({l}ᶜ : Set U)) :
    leafRestoreIso T l p hlp honly (Sum.inl x) = x.val := rfl

@[simp] lemma leafRestoreIso_inr {U : Type} (T : SimpleGraph U) (l p : U)
    (hlp : T.Adj l p) (honly : ∀ x, T.Adj l x → x = p) :
    leafRestoreIso T l p hlp honly (Sum.inr 0) = l := rfl

end Erdos548

/- The rooted word-count bound for every finite tree. -/
open SimpleGraph
namespace Erdos548
set_option maxHeartbeats 1000000

lemma rooted_word_tree_bound_aux (t : ℕ) :
    ∀ (U V : Type) [Fintype U] [DecidableEq V]
      (T : SimpleGraph U) (r : U) (_hT : T.IsTree) (_ht : Fintype.card U=t) (_ht2 : 2 ≤ t)
      (G : SimpleGraph V) (l₀ : List V) (_hl : l₀.Nodup) (_hne : l₀ ≠ []),
      fullWordCount l₀ G.Adj (fun _ _ => True) ≤
        rootedWordCount T r G l₀ + (t-2)*(permutationWords l₀).card := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro U V _ _ T r hT ht ht2 G l₀ hl hne
    classical
    by_cases htbase : t=2
    · have hcard2 : Fintype.card U=2 := ht.trans htbase
      simpa only [htbase,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using rooted_word_count_base T r hcard2 G l₀
    have ht3 : 3 ≤ t := by omega
    haveI : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨s,hrs⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    by_cases hleaf : ∀ z, T.Adj r z → z=s
    · have hdeg : T.degree r=1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨s,hrs,hleaf⟩
      let A : Set U := {r}ᶜ
      let a : A := ⟨s,hrs.ne.symm⟩
      have hTA : (T.induce A).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,hT.isAcyclic.induce A⟩
      have hcard : Fintype.card A=t-1 := by
        simp only [A,Fintype.card_compl_set,Fintype.card_unique,ht]
      have hsmall : Fintype.card A<t := by omega
      have htwo : 2 ≤ Fintype.card A := by omega
      have hbound := ih (Fintype.card A) hsmall A V (T.induce A) a hTA rfl htwo G l₀ hl hne
      have hmove := rooted_word_leaf_move_count (T.induce A) a G l₀ hl
      have hiso := rootedWordCount_iso (leafRestoreIso T r s hrs hleaf) (Sum.inr 0) G l₀
      rw [leafRestoreIso_inr] at hiso
      change rootedWordCount T r G l₀ = rootedWordCount (attachLeaves (T.induce A) a 1) (Sum.inr 0) G l₀ at hiso
      rw [← hiso] at hmove
      have hcoeff : Fintype.card A-2+1=t-2 := by omega
      have hcost := congrArg (fun j => j*(permutationWords l₀).card) hcoeff
      simp only [Nat.add_mul,Nat.one_mul] at hcost
      omega
    · push_neg at hleaf
      obtain ⟨z,hrz,hzs⟩ := hleaf
      obtain ⟨A,hr,hA,hB,hA2,hB2,hAlt,hBlt,hcard,hsep⟩ :=
        tree_root_partition T hT r s z hrs hrz hzs.symm
      simp only [Nat.card_eq_fintype_card,ht] at hAlt hBlt hcard
      simp only [Nat.card_eq_fintype_card] at hA2 hB2
      have hboundA := ih (Fintype.card A) hAlt A V (T.induce A) ⟨r,hr⟩ hA rfl hA2 G l₀ hl hne
      have hboundB := ih (Fintype.card (Aᶜ ∪ {r} : Set U)) hBlt (Aᶜ ∪ {r} : Set U) V
        (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ hB rfl hB2 G l₀ hl hne
      have hglue := rooted_word_branch_gluing_count T G A r hr hsep l₀ hl hne
      have hcoeff : (Fintype.card A-2)+(Fintype.card (Aᶜ ∪ {r} : Set U)-2)+1=t-2 := by omega
      have hcost := congrArg (fun j => j*(permutationWords l₀).card) hcoeff
      simp only [Nat.add_mul,Nat.one_mul] at hcost
      omega

lemma rooted_word_tree_bound {U V : Type} [Fintype U] [DecidableEq V]
    (T : SimpleGraph U) (r : U) (hT : T.IsTree) (ht2 : 2 ≤ Fintype.card U)
    (G : SimpleGraph V) (l₀ : List V) (hl : l₀.Nodup) (hne : l₀ ≠ []) :
    fullWordCount l₀ G.Adj (fun _ _ => True) ≤
      rootedWordCount T r G l₀ + (Fintype.card U-2)*(permutationWords l₀).card :=
  rooted_word_tree_bound_aux (Fintype.card U) U V T r hT rfl ht2 G l₀ hl hne

end Erdos548

/- Exact host counts for a word containing every vertex once. -/
open SimpleGraph
namespace Erdos548

lemma full_word_base_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (l₀ : List V) (hl : l₀.Nodup) (hall : ∀ b, b ∈ l₀) :
    fullWordCount l₀ G.Adj (fun _ _ => True) =
      (l₀.length-1).factorial * (2*G.edgeSet.ncard) := by
  classical
  have hset : l₀.toFinset=Finset.univ := by
    ext b
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact hall b
  have hfiber : ∀ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (G.Adj b) (fun _ => True)).card =
        (l₀.length-1).factorial * G.degree b := by
    intro b hb
    have hlen : ∀ q ∈ permutationWords (l₀.erase b), q.length=l₀.length-1 := by
      intro q hq
      rw [((mem_permutationWords _ _).mp hq).length_eq,List.length_erase_of_mem (hall b)]
    have hnodup : ∀ q ∈ permutationWords (l₀.erase b), q.Nodup := by
      intro q hq
      exact ((mem_permutationWords _ _).mp hq).nodup_iff.mpr (hl.erase b)
    rw [goodWordCuts_true_card _ _ _ hlen hnodup]
    have hterm : ∀ q ∈ permutationWords (l₀.erase b), (q.toFinset.filter (G.Adj b)).card=G.degree b := by
      intro q hq
      have hp : (b::q).Perm l₀ := List.cons_perm_iff_perm_erase.mpr
        ⟨hall b,(mem_permutationWords _ _).mp hq⟩
      have he : q.toFinset.filter (G.Adj b)=G.neighborFinset b := by
        ext v
        simp only [Finset.mem_filter,List.mem_toFinset,G.mem_neighborFinset]
        constructor
        · exact And.right
        · intro hv
          constructor
          · have hm : v ∈ b::q := hp.mem_iff.mpr (hall v)
            exact (List.mem_cons.mp hm).resolve_left (fun hh => hv.ne hh.symm)
          · exact hv
      rw [he,G.card_neighborFinset_eq_degree]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_const,nsmul_eq_mul,permutationWords_card _ (hl.erase b),
      List.length_erase_of_mem (hall b),Nat.cast_id]
  rw [fullWordCount_eq_sum,Finset.sum_congr rfl hfiber,← Finset.mul_sum,hset,
    G.sum_degrees_eq_twice_card_edges]
  congr 2
  rw [edgeFinset_card,← Nat.card_eq_fintype_card]
  rfl

lemma rooted_word_count_zero_of_not_contained {U V : Type*} [DecidableEq V]
    (T : SimpleGraph U) (r : U) (G : SimpleGraph V) (h : ¬T.IsContained G) (l₀ : List V) :
    rootedWordCount T r G l₀=0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨l,k⟩ hp
  obtain ⟨_,_,b,q,_,_,f,_,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
  exact h ⟨f⟩

lemma tree_free_edge_bound {U V : Type} [Fintype U] [Fintype V]
    (T : SimpleGraph U) (hT : T.IsTree) (ht : 2 ≤ Fintype.card U)
    (G : SimpleGraph V) (hn : 0 < Fintype.card V) (hfree : ¬T.IsContained G) :
    2*G.edgeSet.ncard ≤ (Fintype.card U-2)*Fintype.card V := by
  classical
  let l₀ : List V := Finset.univ.toList
  have hl : l₀.Nodup := Finset.nodup_toList _
  have hlen : l₀.length=Fintype.card V := by simp only [l₀,Finset.length_toList,Finset.card_univ]
  have hne : l₀ ≠ [] := by
    intro he
    have : l₀.length=0 := by rw [he]; rfl
    omega
  have hall : ∀ b, b ∈ l₀ := by intro b; simp only [l₀,Finset.mem_toList,Finset.mem_univ]
  obtain ⟨r⟩ := hT.connected.nonempty
  have hb := rooted_word_tree_bound T r hT ht G l₀ hl hne
  rw [rooted_word_count_zero_of_not_contained T r G hfree l₀,Nat.zero_add,
    full_word_base_count G l₀ hl hall,permutationWords_card l₀ hl,hlen] at hb
  have hfact : (Fintype.card V).factorial=Fintype.card V*(Fintype.card V-1).factorial := by
    have he := Nat.factorial_succ (Fintype.card V-1)
    simpa only [Nat.sub_add_cancel hn] using he
  rw [hfact] at hb
  apply Nat.le_of_mul_le_mul_right (c := (Fintype.card V-1).factorial) _ (Nat.factorial_pos _)
  nlinarith only [hb]

end Erdos548

namespace Erdos548

/--
Let $n\geq k+1$. Every graph on $n$ vertices with at least $\frac{k-1}{2}n+1$ edges contains every tree on $k+1$ vertices.
-/
theorem erdos_548 :
    ∀ (n k : ℕ), k + 1 ≤ n → ∀ G : SimpleGraph (Fin n),
      ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ) →
        ∀ T : SimpleGraph (Fin (k + 1)), T.IsTree → T.IsContained G := by
  intro n k hnk G hd T hT
  classical
  have hn : 0<n := by omega
  by_cases hk : k=0
  · subst k
    haveI : Subsingleton (Fin (0+1)) := by change Subsingleton (Fin 1); infer_instance
    let f : Fin (0+1) → Fin n := fun _ => ⟨0,hn⟩
    have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
    have ha : ∀ {x y}, T.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      exact (hxy.ne (Subsingleton.elim _ _)).elim
    exact ⟨⟨⟨f,ha⟩,hf⟩⟩
  · by_contra hfree
    have hb := tree_free_edge_bound T hT (by simp only [Fintype.card_fin]; omega) G
      (by simpa only [Fintype.card_fin] using hn) hfree
    simp only [Fintype.card_fin] at hb
    have he : k+1-2=k-1 := by omega
    rw [he] at hb
    have hbq : (2:ℚ)*G.edgeSet.ncard ≤ ((k:ℚ)-1)*n := by
      have hh : (k:ℚ)-1=((k-1:ℕ):ℚ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hh]
      exact_mod_cast hb
    nlinarith

end Erdos548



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



namespace Erdos580B
open Finset
open scoped Classical in
/-- The nonleaves of a tree on at least three vertices induce a tree. -/
theorem core_isTree {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m) (C : Finset (Fin m))
    (hCd : C = univ.filter (fun w => T.degree w ≠ 1)) :
    (T.induce (C : Set (Fin m))).IsTree := by
  have hcore : Erdos580.IsCore T C := by
    rw [hCd]; convert Erdos580.isCore_nonleaves T hT (by simpa using h3)
  choose p hpC hp using hcore
  let ρ : Fin m → (C : Set (Fin m)) := fun x =>
    if h : x ∈ C then ⟨x, h⟩ else ⟨p x h, hpC x h⟩
  have hρ : ∀ x y, T.Adj x y → (T.induce (C : Set (Fin m))).Reachable (ρ x) (ρ y) := by
    intro x y hxy
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [ρ, hx, hy, dite_true]
      exact SimpleGraph.Adj.reachable (by simpa using hxy)
    · have := (hp y hy x).1 hxy.symm
      simp only [ρ, hx, hy, dite_true, dite_false]
      subst this; exact SimpleGraph.Reachable.refl _
    · have := (hp x hx y).1 hxy
      simp only [ρ, hx, hy, dite_true, dite_false]
      subst this; exact SimpleGraph.Reachable.refl _
    · have := (hp x hx y).1 hxy
      exact absurd (this ▸ hpC x hx) hy
  have hreach : ∀ x y, T.Reachable x y → (T.induce (C : Set (Fin m))).Reachable (ρ x) (ρ y) := by
    intro x y h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ e ih => exact ih.trans (hρ _ _ e)
  have hid : ∀ x : (C : Set (Fin m)), ρ x = x := fun x => by
    have hx : (x : Fin m) ∈ C := x.2
    simp [ρ, hx]
  refine ⟨?_, hT.isAcyclic.induce _⟩
  haveI : Nonempty (C : Set (Fin m)) := ⟨ρ ⟨0, by omega⟩⟩
  exact ⟨fun x y => by have := hreach x y (hT.1.preconnected x y); rwa [hid, hid] at this⟩

open scoped Classical in
/-- If the core of `T` sits on heavy vertices, `T` embeds. -/
theorem contained_of_heavy_core {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (H : Finset V)
    (hdeg : ∀ h ∈ H, k ≤ G.degree h) {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (h3 : 3 ≤ m) (hm : m ≤ k) (C : Finset (Fin m))
    (hCd : C = univ.filter (fun w => T.degree w ≠ 1))
    (hc : (T.induce (C : Set (Fin m))).IsContained (G.induce (H : Set V))) : T.IsContained G := by
  have hcore : Erdos580.IsCore T C := by
    rw [hCd]; convert Erdos580.isCore_nonleaves T hT (by simpa using h3)
  obtain ⟨g⟩ := hc
  obtain ⟨c0⟩ := (core_isTree T hT h3 C hCd).1.nonempty
  let f₀ : Fin m → V := fun w => if h : w ∈ C then (g ⟨w, h⟩ : V) else (g c0 : V)
  have hf : ∀ w (h : w ∈ C), f₀ w = (g ⟨w, h⟩ : V) := fun w h => by simp [f₀, h]
  have good : Erdos580.Good T G C f₀ := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · rw [hf x hx, hf y hy] at hxy
      have := g.injective (Subtype.ext hxy)
      simpa using this
    · rw [hf x hx, hf y hy]
      have := g.toHom.map_rel (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (by simpa using hxy)
      simpa using this
  obtain ⟨f, h1, -⟩ := Erdos580.support_core_extend T G hcore f₀ good (fun p hp _ => by
    have := hdeg _ (g ⟨p, hp⟩).2
    rw [hf p hp, Fintype.card_fin]
    convert (show m ≤ G.degree (g ⟨p, hp⟩ : V) + 1 by omega))
  exact Erdos580.contained_of_good h1

open scoped Classical in
/-- Erdős–Sós volume cap: without `T`, the heavy degree sum is at most `(c-2)|H|`. -/
theorem heavy_sum_le {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (H : Finset V)
    (hne : H.Nonempty)
    (hdeg : ∀ h ∈ H, k ≤ G.degree h) {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (h3 : 3 ≤ m) (hm : m ≤ k) (C : Finset (Fin m))
    (hCd : C = univ.filter (fun w => T.degree w ≠ 1)) (h2 : 2 ≤ C.card)
    (hno : ¬ T.IsContained G) :
    ∑ h ∈ H, (H.filter (G.Adj h)).card ≤ (C.card - 2) * H.card := by
  have hfree : ¬ (T.induce (C : Set (Fin m))).IsContained (G.induce (H : Set V)) :=
    fun h => hno (contained_of_heavy_core G k H hdeg T hT h3 hm C hCd h)
  have key := Erdos548.tree_free_edge_bound _ (core_isTree T hT h3 C hCd) (by simpa using h2)
    (G.induce (H : Set V)) (by simpa using hne) hfree
  have hs := (G.induce (H : Set V)).sum_degrees_eq_twice_card_edges
  have he : (G.induce (H : Set V)).edgeSet.ncard = (G.induce (H : Set V)).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he, ← hs] at key
  have hd : ∀ x : (H : Set V), (G.induce (H : Set V)).degree x = (H.filter (G.Adj x)).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => (y : V)) ?_ ?_ ?_
    · intro y hy
      have hy' : G.Adj x y := by simpa using hy
      exact mem_filter.2 ⟨y.2, hy'⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb
      exact ⟨⟨b, (mem_filter.1 hb).1⟩, by simpa using (mem_filter.1 hb).2, rfl⟩
  have hsum : ∑ x : (H : Set V), (G.induce (H : Set V)).degree x =
      ∑ h ∈ H, (H.filter (G.Adj h)).card := by
    simp only [hd]
    exact sum_coe_sort H (fun h => (H.filter (G.Adj h)).card)
  rw [hsum] at key
  simpa using key

open scoped Classical in
/-- Per-tree reduction from order `n` to order `2⌊n/2⌋`. -/
theorem even_transfer (n k : ℕ) (hk : k = n / 2) {m : ℕ} (T : SimpleGraph (Fin m))
    (h : ∀ G : SimpleGraph (Fin (2 * k)),
      2 * k ≤ 2 * (univ.filter (fun v => 2 * k ≤ 2 * G.degree v)).card → T.IsContained G)
    (G : SimpleGraph (Fin n)) (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card) :
    T.IsContained G := by
  obtain h' | h' : n = 2 * k ∨ n = 2 * k + 1 := by omega
  · subst h'; exact h G hG
  subst h'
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
  obtain ⟨φ⟩ := h G' (by omega)
  exact ⟨⟨⟨fun x => e (φ x), fun {a b} hab => (hG' _ _).1 (φ.toHom.map_rel hab)⟩,
    fun a b hab => φ.injective (e.injective hab)⟩⟩

open scoped Classical in
/-- **Window criterion with the Erdős–Sós cap**, every `n`:
`(k-a)(k-b) > r k` suffices, where `c ≤ r + 2`. -/
theorem settled_es (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k a b r : ℕ) (hk : k = n / 2)
    (c : Fin m → Prop) (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v))
    (ha : a ≤ k) (hb : b ≤ k)
    (h2 : 2 ≤ (univ.filter (fun w => T.degree w ≠ 1)).card)
    (hX : (univ.filter c).card ≤ a + 1)
    (hY : (univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)).card ≤ b + 1)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card ≤ r + 2)
    (hwin : r * k + (a + b) * k < k * k + a * b) : T.IsContained G := by
  refine even_transfer n k hk T (fun G hG => ?_) G hG
  obtain ⟨H, hHs, hH⟩ := exists_subset_card_eq (show k ≤ _ by omega : k ≤
    (univ.filter (fun v => 2 * k ≤ 2 * G.degree v)).card)
  have hdeg : ∀ h ∈ H, k ≤ G.degree h := fun h hh => by
    have := (mem_filter.mp (hHs hh)).2
    omega
  by_contra hno
  have h1 := heavy_sum_le G k H (card_pos.1 (by omega)) hdeg T hT h3 (by omega) _ rfl h2 hno
  have h4 : ((univ.filter (fun w => T.degree w ≠ 1)).card - 2) * H.card ≤ r * k := by
    rw [hH]; exact Nat.mul_le_mul_right _ (by omega)
  exact hno (contained_of_heavy_sum G k a b (by simp) H hH hdeg T hT (by simp; omega) c hc ha hb
    hX hY (by omega))

open scoped Classical in
/-- `settled_es` with the colour data given by finsets. -/
theorem settled_es_finset (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k a b r : ℕ) (hk : k = n / 2)
    (c : Fin m → Prop) (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v))
    (ha : a ≤ k) (hb : b ≤ k) (X Y : Finset (Fin m))
    (h2 : 2 ≤ (univ.filter (fun w => T.degree w ≠ 1)).card)
    (hX : ∀ w, c w → w ∈ X) (hY : ∀ w, ¬ c w → T.degree w ≠ 1 → w ∈ Y)
    (hX' : X.card ≤ a + 1) (hY' : Y.card ≤ b + 1)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card ≤ r + 2)
    (hwin : r * k + (a + b) * k < k * k + a * b) : T.IsContained G :=
  settled_es n G hG m hm T hT h3 k a b r hk c hc ha hb h2
    ((card_le_card fun w hw => hX w (mem_filter.1 hw).2).trans hX')
    ((card_le_card fun w hw => hY w (mem_filter.1 hw).2.1 (mem_filter.1 hw).2.2).trans hY') hC hwin

/-- Two failed windows against a common cap `M`. -/
theorem two_window_cap (k a₁ a₂ b₁ b₂ r G : ℤ) (ha : a₁ + a₂ + 2 ≤ k) (hb : b₁ + b₂ ≤ r)
    (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (hr0 : 0 ≤ r) (hr : r ≤ k) (ha1 : a₁ ≤ k)
    (e1 : (k - a₁) * (k - b₁) ≤ G) (e2 : (k - a₂) * (k - b₂) ≤ G) :
    (k + 2) * k * (k - r) ≤ G * (2 * k - r) := by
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
/-- **Uniform theorem.** With `k = ⌊n/2⌋` and between 2 and `r + 2` nonleaves, the `erdos_580`
conclusion holds whenever `r(2k-r) < (k+2)(k-r)`. -/
theorem erdos_580_es_uniform (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k r : ℕ) (hk : k = n / 2) (hr : r ≤ k)
    (h2 : 2 ≤ (univ.filter (fun w => T.degree w ≠ 1)).card)
    (hC : (univ.filter (fun w => T.degree w ≠ 1)).card ≤ r + 2)
    (hq : (r : ℤ) * (2 * k - r) < (k + 2) * (k - r)) :
    T.IsContained G := by
  have hC0 := hC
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
  by_cases w1 : r * k + ((X - 1) + (Q - 1)) * k < k * k + (X - 1) * (Q - 1)
  · exact settled_es_finset n G hG m hm T hT h3 k (X - 1) (Q - 1) r hk c hc
      (by omega) (by omega) S (C \ S) h2 (fun w => (memS w).2)
      (fun w h h' => mem_sdiff.2 ⟨(memC w).2 h', fun hs => h ((memS w).1 hs)⟩)
      (by omega) (by omega) hC0 w1
  by_cases w2 : r * k + ((Y - 1) + (P - 1)) * k < k * k + (Y - 1) * (P - 1)
  · exact settled_es_finset n G hG m hm T hT h3 k (Y - 1) (P - 1) r hk (fun w => ¬ c w) hc'
      (by omega) (by omega) Sᶜ (C ∩ S) h2 (fun w h => mem_compl.2 fun hs => h ((memS w).1 hs))
      (fun w h h' => mem_inter.2 ⟨(memC w).2 h', (memS w).2 (not_not.1 h)⟩)
      (by omega) (by omega) hC0 w2
  exfalso
  have f1 : (k : ℤ) * k + ((X - 1 : ℕ) : ℤ) * ((Q - 1 : ℕ) : ℤ) ≤
      r * k + (((X - 1 : ℕ) : ℤ) + ((Q - 1 : ℕ) : ℤ)) * k := by exact_mod_cast not_lt.1 w1
  have f2 : (k : ℤ) * k + ((Y - 1 : ℕ) : ℤ) * ((P - 1 : ℕ) : ℤ) ≤
      r * k + (((Y - 1 : ℕ) : ℤ) + ((P - 1 : ℕ) : ℤ)) * k := by exact_mod_cast not_lt.1 w2
  have key := two_window_cap k ((X - 1 : ℕ) : ℤ) ((Y - 1 : ℕ) : ℤ) ((Q - 1 : ℕ) : ℤ)
    ((P - 1 : ℕ) : ℤ) r (r * k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by linarith) (by linarith)
  have hk0 : (0 : ℤ) < k := by omega
  have := mul_lt_mul_of_pos_right hq hk0
  linarith

open scoped Classical in
/-- Linear corollary, every `n`: `8 * #nonleaves ≤ 3 * ⌊n/2⌋ + 19` suffices. -/
theorem erdos_580_three_eighths (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (hC : 8 * (univ.filter (fun w => T.degree w ≠ 1)).card ≤ 3 * (n / 2) + 19) :
    T.IsContained G := by
  by_cases h2 : 2 ≤ (univ.filter (fun w => T.degree w ≠ 1)).card
  · obtain ⟨k, hk⟩ : ∃ k, k = n / 2 := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (3 * k + 3) / 8 := ⟨_, rfl⟩
    refine erdos_580_es_uniform n G hG m hm T hT h3 k r hk (by omega) h2 (by omega) ?_
    have h5 : (8 * r : ℤ) ≤ 3 * k + 3 := by omega
    have hk3 : (3 : ℤ) ≤ k := by omega
    have hr0 : (0 : ℤ) ≤ r := by omega
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 3 * k + 3 - 8 * r)
      (by linarith : (0 : ℤ) ≤ 21 * k + 13 - 8 * r)]
  · exact erdos_580_five n G hG m hm T hT h3 (by omega)
end Erdos580B


/-! ## New in iteration 3: augmented heavy core -/

namespace Erdos580A

open Finset SimpleGraph Erdos580
open scoped Classical

/-! ### Structural lemmas -/

section Structure
variable {V W : Type*} [Fintype V] [Fintype W]

/-- **Light-supported leaf extension.**  A good embedding `f₀` of the core `C` into `H ∪ D`
extends to all of `T` if every vertex of `H` is heavy, every vertex of `D` has at least `#C + Q`
neighbours in `H`, and the core vertices `R` mapped outside `H` support at most `#R + Q` leaves. -/
theorem light_extend (T : SimpleGraph W) (G : SimpleGraph V) {C : Finset W} (hC : IsCore T C)
    (H D : Finset V) (hHD : Disjoint H D) (Q : ℕ) (f₀ : W → V) (h₀ : Good T G C f₀)
    (himg : ∀ x ∈ C, f₀ x ∈ H ∪ D)
    (hleaf : ∑ v ∈ C.filter (fun v => f₀ v ∈ D), #(Cᶜ.filter (T.Adj v)) ≤
      #(C.filter (fun v => f₀ v ∈ D)) + Q)
    (hD : ∀ d ∈ D, #C + Q ≤ #(H.filter (G.Adj d)))
    (hH : ∀ h ∈ H, Fintype.card W ≤ G.degree h + 1) : T.IsContained G := by
  obtain ⟨R, hR⟩ : ∃ R, R = C.filter (fun v => f₀ v ∈ D) := ⟨_, rfl⟩
  have memR : ∀ v, v ∈ R ↔ v ∈ C ∧ f₀ v ∈ D := fun v => by simp [hR]
  rw [← hR] at hleaf
  have hRC : R ⊆ C := fun v hv => ((memR v).1 hv).1
  obtain ⟨A, hA⟩ : ∃ A, A = Cᶜ.filter (fun x => ∃ v ∈ R, T.Adj v x) := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∉ C ∧ ∃ v ∈ R, T.Adj v x := fun x => by simp [hA]
  have hAcard : #A ≤ #R + Q := by
    refine le_trans (card_le_card ?_) ((card_biUnion_le (s := R)
      (t := fun v => Cᶜ.filter (T.Adj v))).trans hleaf)
    intro x hx
    obtain ⟨hxC, v, hv, hvx⟩ := (memA x).1 hx
    exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_compl.2 hxC, hvx⟩⟩
  -- Phase 1: leaves supported on light vertices go into `H`
  obtain ⟨g, hg, _, hg0⟩ := greedy_extend T G (fun x => if x ∈ C then {f₀ x} else H) C f₀ h₀
    (fun y hy => by simp [hy]) (C ∪ A) subset_union_left
    (fun S h _ hne => hC.peel subset_rfl h hne)
    (fun S f x hCS _ _ hxS _ _ hno => by
      obtain ⟨p, hp, hp'⟩ := hC x (fun h => hxS (hCS h))
      exact absurd ((hp' p).2 rfl) (hno p (hCS hp)))
    (fun S f x p hCS hS hx hxS _ hfD hpS hxp => by
      have hxC : x ∉ C := fun h => hxS (hCS h)
      have hxA : x ∈ A := (mem_union.1 hx).resolve_left hxC
      obtain ⟨-, v, hv, hvx⟩ := (memA x).1 hxA
      obtain ⟨q, _, hq'⟩ := hC x hxC
      have hpv : p = v := ((hq' p).1 hxp).trans ((hq' v).1 hvx.symm).symm
      have hval : ∀ y ∈ C, f y = f₀ y := fun y hy => by simpa [hy] using hfD y (hCS hy)
      have hfp : f p ∈ D := by
        rw [hpv, hval v (hRC hv)]; exact ((memR v).1 hv).2
      have hcount : #((C \ R) ∪ A.erase x) < #(H.filter (G.Adj (f p))) := by
        have e1 := card_union_le (C \ R) (A.erase x)
        have e2 := card_sdiff_add_card_eq_card hRC
        have e3 := card_erase_add_one hxA
        have e4 := hD _ hfp
        omega
      obtain ⟨w, hw, hw'⟩ := exists_fresh (S := S) (f := f) (R := H.filter (G.Adj (f p)))
        (Z := (C \ R) ∪ A.erase x) (fun y hy hyR => by
          by_cases hyC : y ∈ C
          · refine mem_union_left _ (mem_sdiff.2 ⟨hyC, fun hyR' => ?_⟩)
            have h1 := (mem_filter.1 hyR).1
            rw [hval y hyC] at h1
            exact disjoint_left.1 hHD h1 ((memR y).1 hyR').2
          · refine mem_union_right _ (mem_erase.2 ⟨?_, (mem_union.1 (hS hy)).resolve_left hyC⟩)
            rintro rfl; exact hxS hy) hcount
      exact ⟨w, by simpa [hxC] using (mem_filter.1 hw).1, hw', (mem_filter.1 hw).2⟩)
  -- Phase 2: all remaining leaves hang from vertices of `H`
  obtain ⟨F, hF, _⟩ := support_core_extend T G (C := C ∪ A)
    (fun x hx => by
      obtain ⟨p, hp, h⟩ := hC x (fun h => hx (mem_union_left _ h))
      exact ⟨p, mem_union_left _ hp, h⟩) g hg
    (fun p _ ⟨x, hx, hxp⟩ => by
      have hxC : x ∉ C := fun h => hx (mem_union_left _ h)
      obtain ⟨q, hq, hq'⟩ := hC x hxC
      obtain rfl := (hq' p).1 hxp
      rw [hg0 p hq]
      refine hH _ ((mem_union.1 (himg p hq)).resolve_right fun hpD => hx (mem_union_right _ ?_))
      exact (memA x).2 ⟨hxC, p, (memR p).2 ⟨hq, hpD⟩, hxp.symm⟩)
  exact contained_of_good hF

/-- Finite selection: some `t`-subset of `L` consists of `t` largest weights. -/
theorem exists_top {α : Type*} (L : Finset α) (w : α → ℕ) (t : ℕ) (ht : t ≤ #L) :
    ∃ D ⊆ L, #D = t ∧ (∀ x ∈ D, ∀ y ∈ L \ D, w y ≤ w x) ∧
      t * ∑ y ∈ L, w y ≤ #L * ∑ x ∈ D, w x := by
  obtain ⟨D, hD, hmax⟩ := exists_max_image (L.powersetCard t) (fun D => ∑ x ∈ D, w x)
    (powersetCard_nonempty.2 ht)
  obtain ⟨hDL, hDt⟩ := mem_powersetCard.1 hD
  have hex : ∀ x ∈ D, ∀ y ∈ L \ D, w y ≤ w x := by
    intro x hx y hy
    obtain ⟨hyL, hyD⟩ := mem_sdiff.1 hy
    have hye : y ∉ D.erase x := fun h => hyD (mem_of_mem_erase h)
    have h1 := hmax (insert y (D.erase x)) (mem_powersetCard.2 ⟨by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hyL
      · exact hDL (mem_of_mem_erase hz), by
      rw [card_insert_of_notMem hye, card_erase_add_one hx, hDt]⟩)
    have h2 := add_sum_erase D w hx
    simp only [sum_insert hye] at h1
    omega
  refine ⟨D, hDL, hDt, hex, ?_⟩
  have h1 : #D * ∑ y ∈ L \ D, w y ≤ #(L \ D) * ∑ x ∈ D, w x := by
    have h2 : ∑ x ∈ D, ∑ y ∈ L \ D, w y ≤ ∑ x ∈ D, ∑ _y ∈ L \ D, w x :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hex x hx y hy
    simpa [sum_const, smul_eq_mul, ← mul_sum] using h2
  have h3 := sum_sdiff (f := w) hDL
  have h4 := card_sdiff_add_card_eq_card hDL
  rw [← h3, ← h4, ← hDt]
  nlinarith

omit [Fintype V] in
theorem swap_adj (G : SimpleGraph V) (A B : Finset V) :
    ∑ a ∈ A, #(B.filter (G.Adj a)) = ∑ b ∈ B, #(A.filter (G.Adj b)) := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B)
    (fun a b => G.Adj a b)
  simpa only [bipartiteAbove, bipartiteBelow, G.adj_comm] using this

omit [Fintype V] in
/-- Degree sum of the augmented graph. -/
theorem augmented_sum (G : SimpleGraph V) (H D : Finset V) (h : Disjoint H D) :
    ∑ a ∈ H, #(H.filter (G.Adj a)) + 2 * ∑ d ∈ D, #(H.filter (G.Adj d)) ≤
      ∑ a ∈ H ∪ D, #((H ∪ D).filter (G.Adj a)) := by
  have hs : ∀ a, #((H ∪ D).filter (G.Adj a)) =
      #(H.filter (G.Adj a)) + #(D.filter (G.Adj a)) := fun a => by
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rw [sum_union h]
  simp only [hs, sum_add_distrib]
  rw [swap_adj G H D]
  omega

/-- In a host with `#H = #Hᶜ = k` and all degrees on `H` at least `k`:
the light degrees into `H` sum to at least `k² - S`. -/
theorem cross_sum (G : SimpleGraph V) (k : ℕ) (H : Finset V) (hH : #H = k)
    (hdeg : ∀ h ∈ H, k ≤ G.degree h) :
    k * k ≤ ∑ h ∈ H, #(H.filter (G.Adj h)) + ∑ y ∈ Hᶜ, #(H.filter (G.Adj y)) := by
  have hsplit : ∀ h ∈ H, k ≤ #(H.filter (G.Adj h)) + #(Hᶜ.filter (G.Adj h)) := by
    intro h hh
    refine (hdeg h hh).trans ?_
    rw [← card_neighborFinset_eq_degree]
    have : G.neighborFinset h = H.filter (G.Adj h) ∪ Hᶜ.filter (G.Adj h) := by
      ext x; simp only [mem_neighborFinset, mem_union, mem_filter, mem_compl]; tauto
    rw [this]; exact card_union_le _ _
  have hsum := sum_le_sum hsplit
  rw [sum_const, hH, smul_eq_mul, sum_add_distrib, swap_adj G H Hᶜ] at hsum
  exact hsum

/-- Degree threshold for the top light vertices. -/
theorem top_degree (G : SimpleGraph V) (k t q : ℕ) (H : Finset V) (hH : #H = k)
    (hL : #Hᶜ = k) (hdeg : ∀ h ∈ H, k ≤ G.degree h) (D : Finset V) (hD : D ⊆ Hᶜ) (hDt : #D = t)
    (htop : ∀ x ∈ D, ∀ y ∈ Hᶜ \ D, #(H.filter (G.Adj y)) ≤ #(H.filter (G.Adj x)))
    (hS : ∑ h ∈ H, #(H.filter (G.Adj h)) < (k - t + 1) * (k - q)) :
    ∀ d ∈ D, q + 1 ≤ #(H.filter (G.Adj d)) := by
  intro d hd
  by_contra hlt
  have hle : ∀ y, #(H.filter (G.Adj y)) ≤ k := fun y => hH ▸ card_filter_le _ _
  have h1 : #(insert d (Hᶜ \ D)) * (k - q) ≤
      ∑ y ∈ insert d (Hᶜ \ D), (k - #(H.filter (G.Adj y))) := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun y hy => ?_
    rcases mem_insert.1 hy with rfl | hy
    · omega
    · have := htop d hd y hy; omega
  have h2 : ∑ y ∈ insert d (Hᶜ \ D), (k - #(H.filter (G.Adj y))) ≤
      ∑ y ∈ Hᶜ, (k - #(H.filter (G.Adj y))) :=
    sum_le_sum_of_subset (insert_subset (hD hd) sdiff_subset)
  have h3 : ∑ y ∈ Hᶜ, (k - #(H.filter (G.Adj y))) + ∑ y ∈ Hᶜ, #(H.filter (G.Adj y)) = k * k := by
    rw [← sum_add_distrib, sum_congr rfl (fun y _ => Nat.sub_add_cancel (hle y)), sum_const, hL,
      smul_eq_mul]
  have h4 := cross_sum G k H hH hdeg
  have h5 : #(insert d (Hᶜ \ D)) = k - t + 1 := by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.1 h).2 hd)]
    have := card_sdiff_add_card_eq_card hD
    omega
  rw [h5] at h1
  omega

end Structure

/-- Erdős–Sós on an arbitrary vertex set `U`, giving a good core embedding into `U`. -/
theorem core_into {V : Type} [Fintype V] (G : SimpleGraph V) (U : Finset V) (r : ℕ)
    {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m) (C : Finset (Fin m))
    (hCd : C = univ.filter (fun w => T.degree w ≠ 1)) (h2 : 2 ≤ #C) (hCr : #C ≤ r + 2)
    (hsum : r * #U < ∑ h ∈ U, #(U.filter (G.Adj h))) :
    ∃ f : Fin m → V, Good T G C f ∧ ∀ x ∈ C, f x ∈ U := by
  have hne : U.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro rfl; simp at hsum
  have hc : (T.induce (C : Set (Fin m))).IsContained (G.induce (U : Set V)) := by
    by_contra hfree
    have key := Erdos548.tree_free_edge_bound _ (Erdos580B.core_isTree T hT h3 C hCd)
      (by simpa using h2) (G.induce (U : Set V)) (by simpa using hne) hfree
    have hs := (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges
    have he : (G.induce (U : Set V)).edgeSet.ncard = #(G.induce (U : Set V)).edgeFinset := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    rw [he, ← hs] at key
    have hd : ∀ x : (U : Set V), (G.induce (U : Set V)).degree x = #(U.filter (G.Adj x)) := by
      intro x
      rw [← card_neighborFinset_eq_degree]
      refine card_bij (fun y _ => (y : V)) ?_ ?_ ?_
      · intro y hy
        have hy' : G.Adj x y := by simpa using hy
        exact mem_filter.2 ⟨y.2, hy'⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb
        exact ⟨⟨b, (mem_filter.1 hb).1⟩, by simpa using (mem_filter.1 hb).2, rfl⟩
    have hsum' : ∑ x : (U : Set V), (G.induce (U : Set V)).degree x =
        ∑ h ∈ U, #(U.filter (G.Adj h)) := by
      simp only [hd]
      exact sum_coe_sort U (fun h => #(U.filter (G.Adj h)))
    rw [hsum'] at key
    have key' : ∑ h ∈ U, #(U.filter (G.Adj h)) ≤ (#C - 2) * #U := by simpa using key
    have : (#C - 2) * #U ≤ r * #U := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨g⟩ := hc
  obtain ⟨c0⟩ := (Erdos580B.core_isTree T hT h3 C hCd).1.nonempty
  let f₀ : Fin m → V := fun w => if h : w ∈ C then (g ⟨w, h⟩ : V) else (g c0 : V)
  have hf : ∀ w (h : w ∈ C), f₀ w = (g ⟨w, h⟩ : V) := fun w h => by simp [f₀, h]
  refine ⟨f₀, ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩, fun x hx => ?_⟩
  · rw [hf x hx, hf y hy] at hxy
    have := g.injective (Subtype.ext hxy)
    simpa using this
  · rw [hf x hx, hf y hy]
    have := g.toHom.map_rel (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (by simpa using hxy)
    simpa using this
  · rw [hf x hx]; exact (g ⟨x, hx⟩).2

/-- **Augmented heavy-core theorem** for one host, with `S` its internal heavy degree sum.
`T` has at most `r + 2` non-leaves, and any `≤ t` of them support at most `#R + Q` leaves. -/
theorem augmented_contained {V : Type} [Fintype V] (G : SimpleGraph V) (k r t Q S : ℕ)
    (H : Finset V) (hH : #H = k) (hL : #Hᶜ = k) (hdeg : ∀ h ∈ H, k ≤ G.degree h)
    (hSd : S = ∑ h ∈ H, #(H.filter (G.Adj h)))
    {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m) (hm : m ≤ k)
    (C : Finset (Fin m)) (hCd : C = univ.filter (fun w => T.degree w ≠ 1))
    (h2 : 2 ≤ #C) (hCr : #C ≤ r + 2) (ht : t ≤ k)
    (hleaf : ∀ R ⊆ C, #R ≤ t → ∑ v ∈ R, #(Cᶜ.filter (T.Adj v)) ≤ #R + Q)
    (hA : S < (k - t + 1) * (k - (r + 1 + Q)))
    (hB : r * k * (k + t) + 2 * t * S < k * S + 2 * t * (k * k)) :
    T.IsContained G := by
  have hcore : IsCore T C := by
    rw [hCd]; convert isCore_nonleaves T hT (by simpa using h3)
  obtain ⟨D, hD, hDt, htop, hsum⟩ := exists_top Hᶜ (fun y => #(H.filter (G.Adj y))) t (by omega)
  have hdis : Disjoint H D := disjoint_left.2 fun x hx hx' => (mem_compl.1 (hD hx')) hx
  have hthr := top_degree G k t (r + 1 + Q) H hH hL hdeg D hD hDt htop (by rw [← hSd]; exact hA)
  have hcross := cross_sum G k H hH hdeg
  have haug := augmented_sum G H D hdis
  rw [← hSd] at hcross haug
  rw [hL] at hsum
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ y ∈ Hᶜ, #(H.filter (G.Adj y)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ d ∈ D, #(H.filter (G.Adj d)) := ⟨_, rfl⟩
  rw [← hX] at hcross hsum
  rw [← hY] at hsum haug
  have hU : #(H ∪ D) = k + t := by rw [card_union_of_disjoint hdis, hH, hDt]
  have hbig : r * (k + t) < S + 2 * Y := by
    have e1 : t * (k * k) ≤ t * (S + X) := Nat.mul_le_mul_left _ hcross
    have e2 : k * (r * (k + t)) < k * (S + 2 * Y) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left e2
  obtain ⟨f, hf, hfU⟩ := core_into G (H ∪ D) r T hT h3 C hCd h2 hCr
    (by rw [hU]; exact hbig.trans_le haug)
  have hRt : #(C.filter (fun v => f v ∈ D)) ≤ t := by
    rw [← hDt]
    exact card_le_card_of_injOn f (fun v hv => (mem_filter.1 hv).2)
      (fun a ha b hb h => hf.1 (mem_filter.1 ha).1 (mem_filter.1 hb).1 h)
  exact light_extend T G hcore H D hdis Q f hf hfU (by convert hleaf _ (filter_subset _ _) hRt)
    (fun d hd => by have := hthr d hd; omega)
    (fun h hh => by have := hdeg h hh; rw [Fintype.card_fin]; omega)

/-! ### Criteria valid for every order `n` -/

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

/-- **Per-tree criterion, every `n`, independent of `S`.**  `a₁, b₁, a₂, b₂` bound the colour
classes and their non-leaves.  For every `S` with `(k-aᵢ)(k-bᵢ) ≤ S ≤ r k` one needs a pair
`(t, Q)`, which may depend on `S`, satisfying the leaf, threshold and density conditions. -/
theorem settled_augmented (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) (h3 : 3 ≤ m)
    (k r a₁ a₂ b₁ b₂ : ℕ) (hk : k = n / 2)
    (c : Fin m → Prop) (hc : ∀ u v, T.Adj u v → (c u ↔ ¬ c v))
    (ha₁ : a₁ ≤ k) (hb₁ : b₁ ≤ k) (ha₂ : a₂ ≤ k) (hb₂ : b₂ ≤ k)
    (h2 : 2 ≤ #(univ.filter (fun w => T.degree w ≠ 1)))
    (hCr : #(univ.filter (fun w => T.degree w ≠ 1)) ≤ r + 2)
    (hX₁ : #(univ.filter c) ≤ a₁ + 1) (hX₂ : #(univ.filter (fun w => ¬ c w)) ≤ a₂ + 1)
    (hY₁ : #(univ.filter (fun w => ¬ c w ∧ T.degree w ≠ 1)) ≤ b₁ + 1)
    (hY₂ : #(univ.filter (fun w => ¬ ¬ c w ∧ T.degree w ≠ 1)) ≤ b₂ + 1)
    (hcrit : ∀ S, k * k + a₁ * b₁ ≤ S + (a₁ + b₁) * k → k * k + a₂ * b₂ ≤ S + (a₂ + b₂) * k →
      S ≤ r * k → ∃ t Q, t ≤ k ∧
        (∀ R ⊆ univ.filter (fun w => T.degree w ≠ 1), #R ≤ t →
          ∑ v ∈ R, #((univ.filter (fun w => T.degree w ≠ 1))ᶜ.filter (T.Adj v)) ≤ #R + Q) ∧
        S < (k - t + 1) * (k - (r + 1 + Q)) ∧
        r * k * (k + t) + 2 * t * S < k * S + 2 * t * (k * k)) :
    T.IsContained G := by
  refine Erdos580B.even_transfer n k hk T (fun G hG => ?_) G hG
  obtain ⟨H, hHs, hH⟩ := exists_subset_card_eq (show k ≤ _ by omega : k ≤
    #(univ.filter (fun v => 2 * k ≤ 2 * G.degree v)))
  have hdeg : ∀ h ∈ H, k ≤ G.degree h := fun h hh => by
    have := (mem_filter.mp (hHs hh)).2
    omega
  by_contra hno
  have hc' : ∀ u v, T.Adj u v → (¬ c u ↔ ¬ ¬ c v) := fun u v h => by rw [hc u v h]
  have h1 := Erdos580B.heavy_sum_le G k H (card_pos.1 (by omega)) hdeg T hT h3 (by omega) _ rfl
    h2 hno
  have w1 := fun h => hno (Erdos580B.contained_of_heavy_sum G k a₁ b₁ (by simp) H hH hdeg T hT
    (by simp; omega) c hc ha₁ hb₁ hX₁ hY₁ h)
  have w2 := fun h => hno (Erdos580B.contained_of_heavy_sum G k a₂ b₂ (by simp) H hH hdeg T hT
    (by simp; omega) (fun w => ¬ c w) hc' ha₂ hb₂ (by convert hX₂) (by convert hY₂) h)
  replace w1 := not_lt.1 w1
  replace w2 := not_lt.1 w2
  have h4 : (#(univ.filter (fun w => T.degree w ≠ 1)) - 2) * #H ≤ r * k := by
    rw [hH]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨t, Q, ht, hleaf, hA, hB⟩ := hcrit _ w1 w2 (h1.trans h4)
  have hL : #Hᶜ = k := by
    have := card_add_card_compl H
    rw [Fintype.card_fin] at this; omega
  exact hno (augmented_contained G k r t Q _ H hH (by convert hL) hdeg rfl T hT h3 (by omega) _ rfl h2 hCr ht
    (by convert hleaf) hA hB)

/-- With at most two leaves at every vertex, `Q = t` is admissible. -/
theorem leaf_bound_two {m : ℕ} (T : SimpleGraph (Fin m)) (C : Finset (Fin m))
    (hw : ∀ v, #(Cᶜ.filter (T.Adj v)) ≤ 2) (t : ℕ) (R : Finset (Fin m)) (hR : #R ≤ t) :
    ∑ v ∈ R, #(Cᶜ.filter (T.Adj v)) ≤ #R + t := by
  have := sum_le_card_nsmul R _ 2 (fun v _ => hw v)
  rw [smul_eq_mul] at this
  omega

/-! ### The numerical certificate -/

/-- The cubic behind the uniform bound is positive on the whole admissible range. -/
theorem cubic_pos (k r x : ℚ) (hk : 19 ≤ k) (h1 : 13 * r ≤ 6 * k - 8) (h2 : 6 * k - 20 ≤ 13 * r)
    (hx : 0 ≤ x) (hP : (2 * k - r) * x ≤ 3 * r * k - k ^ 2 - r ^ 2 - 2 * k + 2 * r) :
    0 < 4 * x ^ 3 + (9 * k - 18 * r - 4) * x ^ 2 + (2 * k - 3 * r) * (4 * k - 10 * r - 6) * x +
      (2 * k - 3 * r) ^ 2 * (k - 2 * r - 2) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 19 := ⟨k - 19, by ring⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 6 * (a + 19) - 13 * r - 8 := ⟨_, rfl⟩
  obtain rfl : r = (6 * (a + 19) - 8 - b) / 13 := by rw [hb]; ring
  have ha : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : b ≤ 12 := by linarith
  have hab : a * b ≤ a * 12 := mul_le_mul_of_nonneg_left hb1 ha
  have hbb : b * b ≤ 12 * b := mul_le_mul_of_nonneg_right hb1 hb0
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb0
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = 29 / 260 * (a + 19) - 7 / 10 - (b + 8) / 10 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (6 * (a + 19) - 8 - b) / 13 := ⟨_, rfl⟩
  rw [← hr] at hP ⊢
  -- `x ≤ x₀`
  have hu : 3 * r * (a + 19) - (a + 19) ^ 2 - r ^ 2 - 2 * (a + 19) + 2 * r ≤
      (2 * (a + 19) - r) * x₀ := by
    rw [hr, hx₀]; nlinarith
  have hpos : 0 < 2 * (a + 19) - r := by rw [hr]; linarith
  have hxx : x ≤ x₀ := le_of_mul_le_mul_left (hP.trans hu) hpos
  -- value and slope at `x₀`
  have hval : 0 < 4 * x₀ ^ 3 + (9 * (a + 19) - 18 * r - 4) * x₀ ^ 2 +
      (2 * (a + 19) - 3 * r) * (4 * (a + 19) - 10 * r - 6) * x₀ +
      (2 * (a + 19) - 3 * r) ^ 2 * ((a + 19) - 2 * r - 2) := by
    have : 4 * x₀ ^ 3 + (9 * (a + 19) - 18 * r - 4) * x₀ ^ 2 +
      (2 * (a + 19) - 3 * r) * (4 * (a + 19) - 10 * r - 6) * x₀ +
      (2 * (a + 19) - 3 * r) ^ 2 * ((a + 19) - 2 * r - 2) =
        (85393698 * a ^ 0 * b ^ 0 +
        110972436 * a ^ 0 * b ^ 1 +
        962484 * a ^ 0 * b ^ 2 +
        632 * a ^ 0 * b ^ 3 +
        4896121 * a ^ 1 * b ^ 0 +
        11736848 * a ^ 1 * b ^ 1 +
        52456 * a ^ 1 * b ^ 2 +
        61364 * a ^ 2 * b ^ 0 +
        311516 * a ^ 2 * b ^ 1 +
        2317 * a ^ 3 * b ^ 0) / 2197000 := by rw [hr, hx₀]; ring
    rw [this]; positivity
  have hslope : 12 * x₀ ^ 2 + 2 * (9 * (a + 19) - 18 * r - 4) * x₀ +
      (2 * (a + 19) - 3 * r) * (4 * (a + 19) - 10 * r - 6) ≤ 0 := by
    rw [hr, hx₀]; nlinarith [mul_nonneg ha ha]
  have hcurv : 0 ≤ 4 * (x + 2 * x₀) + 9 * (a + 19) - 18 * r - 4 := by
    rw [hr, hx₀]; linarith
  have t1 : 0 ≤ (x - x₀) ^ 2 * (4 * (x + 2 * x₀) + 9 * (a + 19) - 18 * r - 4) :=
    mul_nonneg (sq_nonneg _) hcurv
  have t2 := mul_nonneg_of_nonpos_of_nonpos hslope (by linarith : x - x₀ ≤ 0)
  linarith

/-- Existence of a suitable `t`, depending on `S`. -/
theorem exists_t (k r S : ℤ) (hk : 19 ≤ k) (h1 : 13 * r ≤ 6 * k - 8) (h2 : 6 * k - 20 ≤ 13 * r)
    (hS : S ≤ r * k) (hP : (k + 2) * k * (k - r) ≤ S * (2 * k - r)) :
    ∃ t : ℤ, 0 ≤ t ∧ 0 ≤ k - (r + 1 + t) ∧ S < (k - t + 1) * (k - (r + 1 + t)) ∧
      r * k * (k + t) + 2 * t * S < k * S + 2 * t * (k * k) := by
  obtain ⟨e, he⟩ : ∃ e, e = r * k - S := ⟨_, rfl⟩
  obtain rfl : S = r * k - e := by rw [he]; ring
  have he0 : 0 ≤ e := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * k ^ 2 - 3 * r * k + 2 * e := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    have : 0 < k * (2 * k - 3 * r) := mul_pos (by linarith) (by linarith)
    rw [hN]; nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = k * e / N := ⟨_, rfl⟩
  have hq1 : N * q ≤ k * e := by rw [hq]; exact Int.mul_ediv_self_le hNpos.ne'
  have hq2 : k * e < N * (q + 1) := by
    rw [hq, mul_comm N]; exact Int.lt_ediv_add_one_mul_self _ hNpos
  have hq0 : 0 ≤ q := by rw [hq]; exact Int.ediv_nonneg (mul_nonneg (by linarith) he0) hNpos.le
  -- the cubic, cleared of denominators
  have hG : 0 < (N * k - k * e) * (N * (k - r - 2) - k * e) - N ^ 2 * (r * k - e) := by
    have hkQ : (0 : ℚ) < k := by exact_mod_cast (by linarith : (0 : ℤ) < k)
    have hPQ : ((k : ℚ) + 2) * k * (k - r) ≤ (r * k - e) * (2 * k - r) := by exact_mod_cast hP
    have hc := cubic_pos k r (e / k) (by exact_mod_cast hk) (by exact_mod_cast h1)
      (by exact_mod_cast h2) (div_nonneg (by exact_mod_cast he0) hkQ.le) (by
        rw [← mul_div_assoc, div_le_iff₀ hkQ]; nlinarith)
    have hid : (((N * k - k * e) * (N * (k - r - 2) - k * e) - N ^ 2 * (r * k - e) : ℤ) : ℚ) =
        k ^ 3 * (4 * (e / k : ℚ) ^ 3 + (9 * k - 18 * r - 4) * (e / k : ℚ) ^ 2 +
          (2 * k - 3 * r) * (4 * k - 10 * r - 6) * (e / k : ℚ) +
          (2 * k - 3 * r) ^ 2 * (k - 2 * r - 2)) := by
      rw [hN]; push_cast; field_simp; ring
    have : (0 : ℚ) < (((N * k - k * e) * (N * (k - r - 2) - k * e) - N ^ 2 * (r * k - e) : ℤ) : ℚ) := by
      rw [hid]; positivity
    exact_mod_cast this
  have hSpos : 0 ≤ r * k - e := by
    by_contra h
    push Not at h
    have h3 : (r * k - e) * (2 * k - r) < 0 := mul_neg_of_neg_of_pos h (by linarith)
    have h4 : 0 < (k + 2) * k * (k - r) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  -- both factors are positive
  have hf1 : 0 < N * k - k * e := by
    have : 0 < k * (k * (2 * k - 3 * r)) :=
      mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have h5 : 0 ≤ k * e := mul_nonneg (by linarith) he0
    rw [hN]; nlinarith
  have hf2 : 0 < N * (k - r - 2) - k * e := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hf1.le h
    have := mul_nonneg (sq_nonneg N) hSpos
    linarith
  have g1 : N * k - k * e ≤ N * (k - q) := by linarith
  have g2 : N * (k - r - 2) - k * e ≤ N * (k - r - 2 - q) := by linarith
  have hb : 0 < k - r - 2 - q := pos_of_mul_pos_right (hf2.trans_le g2) hNpos.le
  refine ⟨q + 1, by linarith, by linarith, ?_, ?_⟩
  · have g3 := mul_le_mul g1 g2 hf2.le (hf1.le.trans g1)
    have g4 : N ^ 2 * (r * k - e) < N ^ 2 * ((k - q) * (k - r - 2 - q)) := by linarith
    have g5 := lt_of_mul_lt_mul_left g4 (sq_nonneg N)
    linarith
  · rw [hN] at hq2; linarith

/-! ### Uniform theorem -/

/-- Trees on one or two vertices. -/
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

/-- **Headline.**  For every `n`: if every vertex of the tree `T` is adjacent to at most two leaves
and the number `c` of non-leaves satisfies `13 c ≤ 6 ⌊n/2⌋ + 18`, the `erdos_580` conclusion holds. -/
theorem erdos_580_two_leaves (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hw : ∀ v, #(univ.filter (fun x => T.degree x = 1 ∧ T.Adj v x)) ≤ 2)
    (hC : 13 * (univ.filter (fun w => T.degree w ≠ 1)).card ≤ 6 * (n / 2) + 18) :
    T.IsContained G := by
  have hm0 : 0 < m := by
    obtain ⟨v⟩ := hT.1.nonempty; exact v.pos
  by_cases h3 : 3 ≤ m
  swap
  · exact tiny_trees n G hG m hm hm0 (by omega) T
  by_cases h2 : 2 ≤ (univ.filter (fun w => T.degree w ≠ 1)).card
  swap
  · exact Erdos580B.erdos_580_five n G hG m hm T hT h3 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = n / 2 := ⟨_, rfl⟩
  rw [← hk] at hC
  by_cases hk19 : 19 ≤ k
  swap
  · refine Erdos580B.erdos_580_es_uniform n G hG m hm T hT h3 k ((6 * k + 18) / 13 - 2) hk
      (by omega) h2 (by omega) ?_
    have : 3 ≤ k := by omega
    have : k < 19 := by omega
    clear hk hC
    interval_cases k <;> norm_num
  obtain ⟨r, hr⟩ : ∃ r, r = (6 * k - 8) / 13 := ⟨_, rfl⟩
  have hCr : #(univ.filter (fun w => T.degree w ≠ 1)) ≤ r + 2 := by omega
  obtain ⟨c, a₁, a₂, b₁, b₂, hc, hX₁, hX₂, hY₁, hY₂, ha, hb⟩ := orientations T hT h3 r hCr
  refine settled_augmented n G hG m hm T hT h3 k r a₁ a₂ b₁ b₂ hk c hc (by omega) (by omega)
    (by omega) (by omega) h2 hCr hX₁ hX₂ hY₁ hY₂ (fun S e1 e2 hS => ?_)
  zify at e1 e2 hS
  have hP := Erdos580B.two_window_cap k a₁ a₂ b₁ b₂ r S (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by linarith) (by linarith)
  obtain ⟨t, ht0, ht1, hA, hB⟩ := exists_t k r S (by omega) (by omega) (by omega) hS hP
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  refine ⟨t, t, by omega, fun R _ hR => leaf_bound_two T _ (fun v => ?_) t R hR, ?_, ?_⟩
  · refine le_trans (card_le_card fun x hx => ?_) (hw v)
    simp only [mem_filter, mem_compl, mem_univ, true_and, not_not] at hx ⊢
    exact hx
  · have e3 : ((k - t + 1 : ℕ) : ℤ) = k - t + 1 := by omega
    have e4 : ((k - (r + 1 + t) : ℕ) : ℤ) = k - (r + 1 + t) := by omega
    have e5 : (((k - t + 1) * (k - (r + 1 + t)) : ℕ) : ℤ) = (k - t + 1) * (k - (r + 1 + t)) := by
      rw [Nat.cast_mul, e3, e4]
    have e6 : (t : ℤ) = Int.ofNat t := rfl
    apply Int.ofNat_lt.1
    rw [e5]; exact hA
  · zify; exact hB

/-- `7 c ≤ 3 ⌊n/2⌋` (the original target). -/
theorem erdos_580_three_sevenths (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (m : ℕ) (hm : 2 * m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hw : ∀ v, #(univ.filter (fun x => T.degree x = 1 ∧ T.Adj v x)) ≤ 2)
    (hC : 7 * (univ.filter (fun w => T.degree w ≠ 1)).card ≤ 3 * (n / 2)) :
    T.IsContained G :=
  erdos_580_two_leaves n G hG m hm T hT hw (by omega)

end Erdos580A
