/-
Copyright (c) 2026 Tom Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hanika
-/
module

public import FCA.Order.ClosureSubsystem.Replace
public import Mathlib.Order.Preorder.Finite

/-!
# Closure systems determined by their lattice of closure subsystems

Let `φ` be a bijection between the proper closed sets of two closure systems that preserves
comparability and intersections of incomparable sets, as induced by an isomorphism of the
lattices of closure subsystems. This file shows that on a finite type such a bijection can
reverse an inclusion only inside a *decomposable block*: a block of proper closed sets with a
member, different from the least one, that is comparable with all members. Hence a closure
system without decomposable blocks is determined by its lattice of closure subsystems, and every
isomorphism of that lattice is induced by an order isomorphism of the closed sets.

This is the sufficiency direction of Shevrin's theorem on strictly lattice-determined
semilattices, in the form for closure systems. The converse, that a decomposable block yields an
intersection-preserving bijection onto another closure system which is not inclusion-preserving,
is not proved here.

## Main definitions

* `FCA.IsDecomposable ℋ`: the set `ℋ` of proper closed sets has a member, with a member strictly
  below it, that is comparable with all members; so `ℋ` is an ordinal sum of two nonempty parts.
* `FCA.IsInverted φ a b`: `a` is strictly contained in `b`, and the image of `b` strictly in the
  image of `a`.
* `FCA.invertedComponent φ a`: the proper closed sets connected with `a` by a sequence of
  inverted pairs.

## Main results

* `FCA.isBlock_invertedComponent`: the sets connected with an inverted pair form a block.
* `FCA.IsInterEquiv.exists_isBlock_isDecomposable`: an intersection-preserving bijection that
  reverses an inclusion yields a decomposable block.
* `FCA.IsInterEquiv.subset_iff_of_not_isDecomposable`: without decomposable blocks every
  intersection-preserving bijection is an order embedding.
* `FCA.ClosureSubsystem.nonempty_closed_orderIso_of_not_isDecomposable`: a closure system on a
  finite type without decomposable blocks is determined by its lattice of closure subsystems.

## References

* [L. N. Shevrin, *Fundamental questions in the theory of projectivities of
  semilattices*][shevrin1965]
-/

@[expose] public section

open Set Function Order

namespace FCA

variable {α β : Type*} {p : Set α → Prop} {q : Set β → Prop}

/-- A set `ℋ` of proper closed sets is *decomposable* if some member, which has a member strictly
below it, is comparable with all members. Then `ℋ` is the ordinal sum of the members strictly
below it and the members above it. -/
def IsDecomposable (ℋ : Set (ProperClosed p)) : Prop :=
  ∃ t ∈ ℋ, (∃ x ∈ ℋ, (x : Set α) ⊂ t) ∧ ∀ u ∈ ℋ, (u : Set α) ⊆ t ∨ (t : Set α) ⊆ u

/-- A decomposable set is the union of two nonempty parts, every member of the first strictly
contained in every member of the second. -/
theorem IsDecomposable.exists_union {ℋ : Set (ProperClosed p)} (h : IsDecomposable ℋ) :
    ∃ 𝒳 𝒴 : Set (ProperClosed p), 𝒳.Nonempty ∧ 𝒴.Nonempty ∧ 𝒳 ∪ 𝒴 = ℋ ∧
      ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, (x : Set α) ⊂ y := by
  obtain ⟨t, ht, ⟨x, hx, hxt⟩, hcomp⟩ := h
  refine ⟨{x | x ∈ ℋ ∧ (x : Set α) ⊂ t}, {y | y ∈ ℋ ∧ (t : Set α) ⊆ y}, ⟨x, hx, hxt⟩,
    ⟨t, ht, Subset.rfl⟩, ?_, ?_⟩
  · ext u
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hu
      by_cases htu : (t : Set α) ⊆ u
      · exact .inr ⟨hu, htu⟩
      · exact .inl ⟨hu, ((hcomp u hu).resolve_right htu).ssubset_of_not_subset htu⟩
  · rintro x hx y hy
    exact ssubset_of_ssubset_of_subset hx.2 hy.2

/-! ### Inverted pairs -/

/-- The pair `a`, `b` is *inverted* by `φ`: `a` is strictly contained in `b`, and the image of
`b` is strictly contained in the image of `a`. -/
def IsInverted (φ : ProperClosed p ≃ ProperClosed q) (a b : ProperClosed p) : Prop :=
  (a : Set α) ⊂ b ∧ (φ b : Set β) ⊂ φ a

/-- Two proper closed sets form, in one order or the other, a pair inverted by `φ`. -/
def InvertedRel (φ : ProperClosed p ≃ ProperClosed q) (x y : ProperClosed p) : Prop :=
  IsInverted φ x y ∨ IsInverted φ y x

/-- The proper closed sets connected with `a` by a sequence of pairs inverted by `φ`. -/
def invertedComponent (φ : ProperClosed p ≃ ProperClosed q) (a : ProperClosed p) :
    Set (ProperClosed p) :=
  {x | Relation.ReflTransGen (InvertedRel φ) a x}

variable {φ : ProperClosed p ≃ ProperClosed q} {a b z u v x y : ProperClosed p}

theorem InvertedRel.symm (h : InvertedRel φ x y) : InvertedRel φ y x :=
  Or.symm h

theorem reflTransGen_invertedRel_symm (h : Relation.ReflTransGen (InvertedRel φ) x y) :
    Relation.ReflTransGen (InvertedRel φ) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

theorem mem_invertedComponent_self : a ∈ invertedComponent φ a :=
  Relation.ReflTransGen.refl

theorem mem_invertedComponent_of_rel (hx : x ∈ invertedComponent φ a) (hxy : InvertedRel φ x y) :
    y ∈ invertedComponent φ a :=
  Relation.ReflTransGen.tail hx hxy

/-- Every member of the component of an inverted pair forms an inverted pair with another
member. -/
theorem exists_invertedRel_of_mem (hab : InvertedRel φ a b)
    (hx : Relation.ReflTransGen (InvertedRel φ) a x) :
    ∃ w ∈ invertedComponent φ a, InvertedRel φ x w := by
  induction hx with
  | refl => exact ⟨b, Relation.ReflTransGen.single hab, hab⟩
  | tail hac hcx _ => exact ⟨_, hac, hcx.symm⟩

namespace IsInterEquiv

/-- An intersection-preserving bijection maps a strict inclusion to a strict inclusion, in one
direction or the other. -/
theorem ssubset_or_ssubset (h : IsInterEquiv φ) (hab : (a : Set α) ⊂ b) :
    (φ a : Set β) ⊂ φ b ∨ (φ b : Set β) ⊂ φ a := by
  have hne : (φ a : Set β) ≠ φ b := fun he ↦
    hab.ne (congrArg Subtype.val (φ.injective (Subtype.ext he)))
  rcases (h.comparable_iff a b).2 (.inl hab.subset) with h' | h'
  · exact .inl (h'.ssubset_of_ne hne)
  · exact .inr (h'.ssubset_of_ne hne.symm)

theorem not_subset_map (h : IsInterEquiv φ) (hab : ¬(a : Set α) ⊆ b) (hba : ¬(b : Set α) ⊆ a) :
    ¬(φ a : Set β) ⊆ φ b :=
  fun h' ↦ not_or.2 ⟨hab, hba⟩ ((h.comparable_iff a b).1 (.inl h'))

theorem map_inter' [IsClosureSystem p] (h : IsInterEquiv φ) (hab : ¬(a : Set α) ⊆ b)
    (hba : ¬(b : Set α) ⊆ a) :
    (φ (ProperClosed.inter a b) : Set β) = (φ a).1 ∩ (φ b).1 :=
  h.map_inter a b _ hab hba rfl

end IsInterEquiv

namespace IsInverted

/-- If `a ⊂ b` is inverted and `z` lies above `a` and is incomparable with `b`, then
`a ⊂ z ∩ b` is inverted. -/
theorem inter_right [IsClosureSystem p] (hab : IsInverted φ a b) (h : IsInterEquiv φ)
    (haz : (a : Set α) ⊂ z) (hzb : ¬(z : Set α) ⊆ b) (hbz : ¬(b : Set α) ⊆ z) :
    IsInverted φ a (ProperClosed.inter z b) := by
  have hsub : (φ (ProperClosed.inter z b) : Set β) ⊂ φ a := by
    rw [h.map_inter' hzb hbz]
    exact ssubset_of_subset_of_ssubset inter_subset_right hab.2
  refine ⟨(subset_inter haz.subset hab.1.subset).ssubset_of_ne fun he ↦ ?_, hsub⟩
  have he' : a = ProperClosed.inter z b := Subtype.ext he
  rw [← he'] at hsub
  exact ssubset_irrefl _ hsub

/-- If `a ⊂ b` is inverted and `z` lies above `a` and is incomparable with `b`, then `a ⊂ z` is
inverted. -/
theorem of_ssubset_of_not_subset (hab : IsInverted φ a b) (h : IsInterEquiv φ)
    (haz : (a : Set α) ⊂ z) (hzb : ¬(z : Set α) ⊆ b) (hbz : ¬(b : Set α) ⊆ z) :
    IsInverted φ a z := by
  refine ⟨haz, ?_⟩
  rcases h.ssubset_or_ssubset haz with h' | h'
  · exact absurd (hab.2.subset.trans h'.subset) (h.not_subset_map hbz hzb)
  · exact h'

/-- If `a ⊂ b` is inverted and `z` lies below `b` and is incomparable with `a`, then `z ⊂ b` is
inverted. -/
theorem of_not_subset_of_ssubset (hab : IsInverted φ a b) (h : IsInterEquiv φ)
    (hza : ¬(z : Set α) ⊆ a) (haz : ¬(a : Set α) ⊆ z) (hzb : (z : Set α) ⊂ b) :
    IsInverted φ z b := by
  refine ⟨hzb, ?_⟩
  rcases h.ssubset_or_ssubset hzb with h' | h'
  · exact absurd (h'.subset.trans hab.2.subset) (h.not_subset_map hza haz)
  · exact h'

/-- If `a ⊂ b` is inverted and `z` lies strictly between, then `a ⊂ z` or `z ⊂ b` is
inverted. -/
theorem of_between (hab : IsInverted φ a b) (h : IsInterEquiv φ) (haz : (a : Set α) ⊂ z)
    (hzb : (z : Set α) ⊂ b) : IsInverted φ a z ∨ IsInverted φ z b := by
  rcases h.ssubset_or_ssubset haz with h₁ | h₁
  · rcases h.ssubset_or_ssubset hzb with h₂ | h₂
    · exact absurd hab.2 (ssubset_asymm (h₁.trans h₂))
    · exact .inr ⟨hzb, h₂⟩
  · exact .inl ⟨haz, h₁⟩

/-- If `a ⊂ b` is inverted and `z` is incomparable with both, then `z` has the same
intersection with both. -/
theorem inter_eq_inter [IsClosureSystem p] (hab : IsInverted φ a b) (h : IsInterEquiv φ)
    (hza : ¬(z : Set α) ⊆ a) (haz : ¬(a : Set α) ⊆ z) (hzb : ¬(z : Set α) ⊆ b)
    (hbz : ¬(b : Set α) ⊆ z) : z.1 ∩ a.1 = z.1 ∩ b.1 := by
  refine Subset.antisymm (inter_subset_inter_right _ hab.1.subset) ?_
  suffices hma : z.1 ∩ b.1 ⊆ a.1 from subset_inter inter_subset_left hma
  by_contra hma
  have ham : ¬(a : Set α) ⊆ ProperClosed.inter z b := fun h' ↦ haz (h'.trans inter_subset_left)
  have hn : (ProperClosed.inter z a : Set α) = a.1 ∩ (ProperClosed.inter z b).1 := by
    ext x
    simp only [ProperClosed.coe_inter, mem_inter_iff]
    exact ⟨fun ⟨hz, ha⟩ ↦ ⟨ha, hz, hab.1.subset ha⟩, fun ⟨ha, hz, _⟩ ↦ ⟨hz, ha⟩⟩
  have h1 := h.map_inter a (ProperClosed.inter z b) (ProperClosed.inter z a) ham hma hn
  have h2 : (φ (ProperClosed.inter z b) : Set β) = (φ z).1 ∩ (φ b).1 := h.map_inter' hzb hbz
  have h3 : (φ (ProperClosed.inter z a) : Set β) = (φ z).1 ∩ (φ a).1 := h.map_inter' hza haz
  have hmn : (φ (ProperClosed.inter z b) : Set β) ⊆ φ (ProperClosed.inter z a) := by
    rw [h2, h3]
    exact inter_subset_inter_right _ hab.2.subset
  have hnm : (φ (ProperClosed.inter z a) : Set β) ⊆ φ (ProperClosed.inter z b) := by
    rw [h1]
    exact inter_subset_right
  have he : ProperClosed.inter z b = ProperClosed.inter z a :=
    φ.injective (Subtype.ext (hmn.antisymm hnm))
  exact hma ((congrArg Subtype.val he).subset.trans inter_subset_right)

/-- A proper closed set that forms no inverted pair with either member of an inverted pair is
related in the same way to both. -/
theorem uniform (huv : IsInverted φ u v) (h : IsInterEquiv φ) (hzu : z ≠ u) (hzv : z ≠ v)
    (h₁ : ¬IsInverted φ u z) (h₂ : ¬IsInverted φ z v) :
    ((z : Set α) ⊆ u ↔ (z : Set α) ⊆ v) ∧ ((u : Set α) ⊆ z ↔ (v : Set α) ⊆ z) := by
  have hzu' : (z : Set α) ≠ u := fun he ↦ hzu (Subtype.ext he)
  have hzv' : (z : Set α) ≠ v := fun he ↦ hzv (Subtype.ext he)
  refine ⟨⟨fun hz ↦ hz.trans huv.1.subset, fun hz ↦ ?_⟩,
    ⟨fun hz ↦ ?_, fun hz ↦ huv.1.subset.trans hz⟩⟩
  · by_contra hzu''
    have hzv'' := hz.ssubset_of_ne hzv'
    by_cases huz : (u : Set α) ⊆ z
    · exact (huv.of_between h (huz.ssubset_of_ne (Ne.symm hzu')) hzv'').elim h₁ h₂
    · exact h₂ (huv.of_not_subset_of_ssubset h hzu'' huz hzv'')
  · by_contra hvz
    have huz := hz.ssubset_of_ne (Ne.symm hzu')
    by_cases hzv'' : (z : Set α) ⊆ v
    · exact (huv.of_between h huz (hzv''.ssubset_of_ne hzv')).elim h₁ h₂
    · exact h₁ (huv.of_ssubset_of_not_subset h huz hzv'' hvz)

end IsInverted

theorem InvertedRel.uniform (huv : InvertedRel φ u v) (h : IsInterEquiv φ)
    (hu : ¬InvertedRel φ u z) (hv : ¬InvertedRel φ v z) (hzu : z ≠ u) (hzv : z ≠ v) :
    ((z : Set α) ⊆ u ↔ (z : Set α) ⊆ v) ∧ ((u : Set α) ⊆ z ↔ (v : Set α) ⊆ z) := by
  rcases huv with huv | hvu
  · exact huv.uniform h hzu hzv (fun h' ↦ hu (.inl h')) (fun h' ↦ hv (.inr h'))
  · have := hvu.uniform h hzv hzu (fun h' ↦ hv (.inl h')) (fun h' ↦ hu (.inr h'))
    exact ⟨this.1.symm, this.2.symm⟩

/-! ### The component of an inverted pair is a block -/

/-- A proper closed set outside the component of `a` is related in the same way to all members
of the component. -/
theorem uniform_invertedComponent (h : IsInterEquiv φ) (hz : z ∉ invertedComponent φ a)
    (hu : u ∈ invertedComponent φ a) (hv : v ∈ invertedComponent φ a) :
    ((z : Set α) ⊆ u ↔ (z : Set α) ⊆ v) ∧ ((u : Set α) ⊆ z ↔ (v : Set α) ⊆ z) := by
  have key : ∀ x, Relation.ReflTransGen (InvertedRel φ) a x →
      ((z : Set α) ⊆ a ↔ (z : Set α) ⊆ x) ∧ ((a : Set α) ⊆ z ↔ (x : Set α) ⊆ z) := by
    intro x hx
    induction hx with
    | refl => exact ⟨Iff.rfl, Iff.rfl⟩
    | @tail c x hac hcx ih =>
      have hc : c ∈ invertedComponent φ a := hac
      have hxm : x ∈ invertedComponent φ a := hac.tail hcx
      have := hcx.uniform h (fun h' ↦ hz (mem_invertedComponent_of_rel hc h'))
        (fun h' ↦ hz (mem_invertedComponent_of_rel hxm h'))
        (fun he ↦ hz (by rw [he]; exact hc)) (fun he ↦ hz (by rw [he]; exact hxm))
      exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩
  exact ⟨(key u hu).1.symm.trans (key v hv).1, (key u hu).2.symm.trans (key v hv).2⟩

/-- The component of `a` contains the intersection of any two of its incomparable members. -/
theorem inter_mem_invertedComponent [IsClosureSystem p] (h : IsInterEquiv φ) :
    Relation.ReflTransGen (InvertedRel φ) x y → x ∈ invertedComponent φ a →
      ¬(x : Set α) ⊆ y → ¬(y : Set α) ⊆ x → ProperClosed.inter x y ∈ invertedComponent φ a := by
  intro hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ h1 _ ↦ absurd Subset.rfl h1
  | @head x k hxk hky ih =>
    intro hx h1 h2
    have hk : k ∈ invertedComponent φ a := mem_invertedComponent_of_rel hx hxk
    rcases hxk with hinv | hinv
    · by_cases hyk : (y : Set α) ⊆ k
      · have hyk' : (y : Set α) ⊂ k :=
          hyk.ssubset_of_ne fun he ↦ h1 (by rw [he]; exact hinv.1.subset)
        have hyinv := hinv.of_not_subset_of_ssubset h h2 h1 hyk'
        have hc : IsInverted φ (ProperClosed.inter x y) k := by
          refine ⟨ssubset_of_subset_of_ssubset inter_subset_left hinv.1, ?_⟩
          have hsub : (φ k : Set β) ⊆ φ (ProperClosed.inter x y) := by
            rw [h.map_inter' h1 h2]
            exact subset_inter hinv.2.subset hyinv.2.subset
          refine hsub.ssubset_of_ne fun he ↦ ?_
          have he' : k = ProperClosed.inter x y := φ.injective (Subtype.ext he)
          exact hinv.1.not_subset ((congrArg Subtype.val he').subset.trans inter_subset_left)
        exact mem_invertedComponent_of_rel hk (.inr hc)
      · by_cases hky' : (k : Set α) ⊆ y
        · exact absurd (hinv.1.subset.trans hky') h1
        · have he := hinv.inter_eq_inter h h2 h1 hyk hky'
          have he' : ProperClosed.inter x y = ProperClosed.inter k y :=
            Subtype.ext ((inter_comm _ _).trans (he.trans (inter_comm _ _)))
          rw [he']
          exact ih hk hky' hyk
    · by_cases hky' : (k : Set α) ⊆ y
      · have hky'' : (k : Set α) ⊂ y :=
          hky'.ssubset_of_ne fun he ↦ h2 (by rw [← he]; exact hinv.1.subset)
        have hc := hinv.inter_right h hky'' h2 h1
        have he' : ProperClosed.inter x y = ProperClosed.inter y x :=
          Subtype.ext (inter_comm _ _)
        rw [he']
        exact mem_invertedComponent_of_rel hk (.inl hc)
      · by_cases hyk : (y : Set α) ⊆ k
        · exact absurd (hyk.trans hinv.1.subset) h2
        · have he := hinv.inter_eq_inter h hyk hky' h2 h1
          have he' : ProperClosed.inter x y = ProperClosed.inter k y :=
            Subtype.ext ((inter_comm _ _).trans (he.symm.trans (inter_comm _ _)))
          rw [he']
          exact ih hk hky' hyk

/-- The proper closed sets connected with an inverted pair by inverted pairs form a block. -/
theorem isBlock_invertedComponent [IsClosureSystem p] (h : IsInterEquiv φ)
    (hab : InvertedRel φ a b) : IsBlock (invertedComponent φ a) where
  inter_mem u hu u' hu' c h1 h2 hc := by
    have hpath : Relation.ReflTransGen (InvertedRel φ) u u' :=
      (reflTransGen_invertedRel_symm hu).trans hu'
    have hmem := inter_mem_invertedComponent h hpath hu h1 h2
    rwa [show c = ProperClosed.inter u u' from Subtype.ext hc]
  uniform z hz u hu v hv := uniform_invertedComponent h hz hu hv
  inter_notMem z hz z' hz' c h1 h2 hc hcK := by
    obtain ⟨w, hw, hcw⟩ := exists_invertedRel_of_mem hab hcK
    have hcz : (c : Set α) ⊆ z := by rw [hc]; exact inter_subset_left
    have hcz' : (c : Set α) ⊆ z' := by rw [hc]; exact inter_subset_right
    have hwz : (w : Set α) ⊆ z := (uniform_invertedComponent h hz hcK hw).2.1 hcz
    have hwz' : (w : Set α) ⊆ z' := (uniform_invertedComponent h hz' hcK hw).2.1 hcz'
    rcases hcw with hinv | hinv
    · exact hinv.1.not_subset (by rw [hc]; exact subset_inter hwz hwz')
    · have key : ∀ {y : ProperClosed p}, y ∉ invertedComponent φ a → (w : Set α) ⊆ y →
          (φ w : Set β) ⊆ φ y := by
        intro y hy hwy
        have hne : (w : Set α) ≠ y := fun he ↦ hy (by rw [← Subtype.ext he]; exact hw)
        rcases h.ssubset_or_ssubset (hwy.ssubset_of_ne hne) with h' | h'
        · exact h'.subset
        · exact absurd (mem_invertedComponent_of_rel hw (.inl ⟨hwy.ssubset_of_ne hne, h'⟩)) hy
      have hsub : (φ w : Set β) ⊆ φ c := by
        rw [h.map_inter z z' c h1 h2 hc]
        exact subset_inter (key hz hwz) (key hz' hwz')
      exact hinv.2.not_subset hsub

/-! ### Decomposability -/

/-- A nonempty finite set of proper closed sets which contains the intersection of any two of
its incomparable members has a least member. -/
theorem exists_forall_subset_of_inter_mem [IsClosureSystem p] [Finite (ProperClosed p)]
    {T : Set (ProperClosed p)} (hne : T.Nonempty)
    (hT : ∀ u ∈ T, ∀ u' ∈ T, ¬(u : Set α) ⊆ u' → ¬(u' : Set α) ⊆ u →
      ProperClosed.inter u u' ∈ T) :
    ∃ m ∈ T, ∀ x ∈ T, (m : Set α) ⊆ x := by
  obtain ⟨m, hm⟩ := T.toFinite.exists_minimal hne
  refine ⟨m, hm.1, fun x hx ↦ ?_⟩
  by_cases hmx : (m : Set α) ⊆ x
  · exact hmx
  by_cases hxm : (x : Set α) ⊆ m
  · exact hm.2 hx hxm
  · have h1 : (m : Set α) ⊆ (ProperClosed.inter m x : Set α) :=
      hm.2 (hT m hm.1 x hx hmx hxm) (inter_subset_left : (ProperClosed.inter m x : Set α) ⊆ m)
    exact absurd (h1.trans inter_subset_right) hmx

namespace IsInterEquiv

/-- **Inversions happen in decomposable blocks.** On a finite type, an intersection-preserving
bijection of proper closed sets which reverses an inclusion yields a decomposable block. -/
theorem exists_isBlock_isDecomposable [Finite α] [IsClosureSystem p] [IsClosureSystem q]
    (h : IsInterEquiv φ) {A B : ProperClosed p} (hAB : (A : Set α) ⊆ B)
    (hφ : ¬(φ A : Set β) ⊆ φ B) :
    ∃ ℋ : Set (ProperClosed p), IsBlock ℋ ∧ IsDecomposable ℋ := by
  have hne : (A : Set α) ≠ B := fun he ↦ hφ (by rw [Subtype.ext he])
  have hinv : IsInverted φ A B := ⟨hAB.ssubset_of_ne hne,
    (h.ssubset_or_ssubset (hAB.ssubset_of_ne hne)).resolve_left fun h' ↦ hφ h'.subset⟩
  have hfin : Finite (ProperClosed q) := Finite.of_equiv _ φ
  have hK : IsBlock (invertedComponent φ A) := isBlock_invertedComponent h (.inl hinv)
  refine ⟨invertedComponent φ A, hK, ?_⟩
  obtain ⟨k₀, hk₀, hk₀le⟩ := exists_forall_subset_of_inter_mem
    (T := invertedComponent φ A) ⟨A, mem_invertedComponent_self⟩
    fun u hu u' hu' h1 h2 ↦ hK.inter_mem u hu u' hu' _ h1 h2 rfl
  have hrel : ∀ x y, InvertedRel φ x y → InvertedRel φ.symm (φ x) (φ y) := by
    rintro x y (hxy | hyx)
    · exact .inr ⟨hxy.2, by simpa using hxy.1⟩
    · exact .inl ⟨hyx.2, by simpa using hyx.1⟩
  have hrel' : ∀ x y, InvertedRel φ.symm x y → InvertedRel φ (φ.symm x) (φ.symm y) := by
    rintro x y (hxy | hyx)
    · exact .inr ⟨hxy.2, by simpa using hxy.1⟩
    · exact .inl ⟨hyx.2, by simpa using hyx.1⟩
  have hK' : IsBlock (invertedComponent φ.symm (φ A)) :=
    isBlock_invertedComponent h.symm (hrel A B (.inl hinv))
  obtain ⟨m', hm', hm'le⟩ := exists_forall_subset_of_inter_mem
    (T := invertedComponent φ.symm (φ A)) ⟨φ A, mem_invertedComponent_self⟩
    fun u hu u' hu' h1 h2 ↦ hK'.inter_mem u hu u' hu' _ h1 h2 rfl
  have hk₁ : φ.symm m' ∈ invertedComponent φ A := by
    have hm'' : Relation.ReflTransGen (InvertedRel φ.symm) (φ A) m' := hm'
    have hlift : Relation.ReflTransGen (InvertedRel φ) (φ.symm (φ A)) (φ.symm m') :=
      Relation.ReflTransGen.lift φ.symm hrel' _ _ hm''
    rwa [Equiv.symm_apply_apply] at hlift
  have hφle : ∀ u ∈ invertedComponent φ A, (m' : Set β) ⊆ φ u := fun u hu ↦
    hm'le (φ u) (Relation.ReflTransGen.lift φ hrel _ _ hu)
  obtain ⟨w, hw, hk₀w⟩ := exists_invertedRel_of_mem (.inl hinv) hk₀
  have hinv₀ : IsInverted φ k₀ w :=
    hk₀w.resolve_right fun h' ↦ h'.1.not_subset (hk₀le w hw)
  have hk₁ne : φ.symm m' ≠ k₀ := by
    intro he
    have hsub : (φ k₀ : Set β) ⊆ φ w := by
      rw [← he, Equiv.apply_symm_apply]
      exact hφle w hw
    exact hinv₀.2.not_subset hsub
  refine ⟨φ.symm m', hk₁, ⟨k₀, hk₀, (hk₀le _ hk₁).ssubset_of_ne fun he ↦
    hk₁ne (Subtype.ext he).symm⟩, fun u hu ↦ ?_⟩
  have hcomp := (h.comparable_iff (φ.symm m') u).1
    (.inl (by rw [Equiv.apply_symm_apply]; exact hφle u hu))
  exact hcomp.symm

/-- On a finite type, for a closure system without decomposable blocks every
intersection-preserving bijection of proper closed sets is an order embedding. -/
theorem subset_iff_of_not_isDecomposable [Finite α] [IsClosureSystem p] [IsClosureSystem q]
    (h : IsInterEquiv φ) (hp : ∀ ℋ : Set (ProperClosed p), IsBlock ℋ → ¬IsDecomposable ℋ)
    {A B : ProperClosed p} : (φ A : Set β) ⊆ φ B ↔ (A : Set α) ⊆ B := by
  have mono : ∀ {A B : ProperClosed p}, (A : Set α) ⊆ B → (φ A : Set β) ⊆ φ B := by
    intro A B hAB
    by_contra hφ
    obtain ⟨ℋ, h₁, h₂⟩ := h.exists_isBlock_isDecomposable hAB hφ
    exact hp ℋ h₁ h₂
  refine ⟨fun hAB ↦ ?_, mono⟩
  rcases (h.comparable_iff A B).1 (.inl hAB) with h' | h'
  · exact h'
  · have h'' : φ A = φ B := Subtype.ext (hAB.antisymm (mono h'))
    exact (congrArg Subtype.val (φ.injective h'')).le

end IsInterEquiv

namespace ClosureSubsystem

/-- **Reconstruction without decomposable blocks.** If a closure system `p` on a finite type has
no decomposable block of proper closed sets, then the lattice of closure subsystems of `p`
determines the closed sets of `p` up to order isomorphism. -/
theorem nonempty_closed_orderIso_of_not_isDecomposable [Finite α] [IsClosureSystem p]
    [IsClosureSystem q]
    (hp : ∀ ℋ : Set (ProperClosed p), IsBlock ℋ → ¬IsDecomposable ℋ)
    (e : ClosureSubsystem p ≃o ClosureSubsystem q) : Nonempty ({A // p A} ≃o {B // q B}) :=
  ⟨closedOrderIso (properClosedEquivOfOrderIso e) fun _ _ ↦
    (isInterEquiv_properClosedEquivOfOrderIso e).subset_iff_of_not_isDecomposable hp⟩

end ClosureSubsystem

end FCA
