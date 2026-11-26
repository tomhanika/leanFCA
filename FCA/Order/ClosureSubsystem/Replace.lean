/-
Copyright (c) 2026 Tom Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hanika
-/
module

public import FCA.Order.ClosureSubsystem.Swap

/-!
# Replacing an intersection-preserving bijection on a block of closed sets

A *block* of a closure system is a set `ℋ` of proper closed sets which is closed under
intersections of incomparable sets, such that every proper closed set outside `ℋ` is related in
the same way to all members of `ℋ`, and such that the intersection of two incomparable sets
outside `ℋ` lies outside `ℋ`.

Let `ψ` be a bijection between the proper closed sets of two closure systems preserving
comparability and intersections of incomparable sets, and let `ℋ` be a block. This file shows
that `ψ` may be changed on `ℋ` to any other map `θ` with the same image which preserves
comparability and intersections of incomparable sets within `ℋ`: the resulting bijection again
preserves comparability and intersections of incomparable sets.

This is the analogue for closure systems of a replacement lemma in Shevrin's theory of
projectivities of semilattices.

## Main definitions

* `FCA.IsBlock ℋ`: the set `ℋ` of proper closed sets is a block.
* `FCA.IsReplacement ψ ℋ θ`: the map `θ` on `ℋ` has the same image as `ψ` and preserves
  comparability and intersections of incomparable sets.
* `FCA.IsReplacement.replaceEquiv`: the bijection which is `θ` on `ℋ` and `ψ` elsewhere.

## Main results

* `FCA.IsReplacement.isInterEquiv_replaceEquiv`: the bijection `replaceEquiv` preserves
  comparability and intersections of incomparable sets.
* `FCA.IsInterEquiv.of_subset_iff`: a bijection preserving and reflecting inclusion preserves
  comparability and intersections of incomparable sets.
* `FCA.IsReplacement.not_forall_subset_replaceEquiv`,
  `FCA.IsReplacement.not_exists_orderIso`: if `θ` does not preserve inclusion, neither does
  `replaceEquiv`, and the induced automorphism of the lattice of closure subsystems is not
  induced by an order automorphism of the closed sets.

## References

* [L. N. Shevrin, *Fundamental questions in the theory of projectivities of
  semilattices*][shevrin1965]
-/

@[expose] public section

open Set Function Order

namespace FCA

variable {α β : Type*} {p : Set α → Prop} {q : Set β → Prop}

/-- A set `ℋ` of proper closed sets is a *block*: it is closed under intersections of
incomparable sets, every proper closed set outside `ℋ` is related in the same way to all
members of `ℋ`, and intersections of incomparable sets outside `ℋ` lie outside `ℋ`. -/
structure IsBlock (ℋ : Set (ProperClosed p)) : Prop where
  /-- The block is closed under intersections of incomparable sets. -/
  inter_mem : ∀ u ∈ ℋ, ∀ u' ∈ ℋ, ∀ c : ProperClosed p, ¬(u : Set α) ⊆ u' →
    ¬(u' : Set α) ⊆ u → (c : Set α) = u.1 ∩ u'.1 → c ∈ ℋ
  /-- Every proper closed set outside the block is related in the same way to all members of
  the block. -/
  uniform : ∀ z : ProperClosed p, z ∉ ℋ → ∀ u ∈ ℋ, ∀ v ∈ ℋ,
    ((z : Set α) ⊆ u ↔ (z : Set α) ⊆ v) ∧ ((u : Set α) ⊆ z ↔ (v : Set α) ⊆ z)
  /-- The intersection of two incomparable sets outside the block is outside the block. -/
  inter_notMem : ∀ z ∉ ℋ, ∀ z' ∉ ℋ, ∀ c : ProperClosed p, ¬(z : Set α) ⊆ z' →
    ¬(z' : Set α) ⊆ z → (c : Set α) = z.1 ∩ z'.1 → c ∉ ℋ

namespace IsBlock

variable {ℋ : Set (ProperClosed p)} {u v z c : ProperClosed p}

/-- A set outside a block which is comparable to one member is comparable to all members. -/
theorem comparable_iff (h : IsBlock ℋ) (hz : z ∉ ℋ) (hu : u ∈ ℋ) (hv : v ∈ ℋ) :
    ((z : Set α) ⊆ u ∨ (u : Set α) ⊆ z) ↔ ((z : Set α) ⊆ v ∨ (v : Set α) ⊆ z) := by
  rw [(h.uniform z hz u hu v hv).1, (h.uniform z hz u hu v hv).2]

/-- The intersection of a member of a block with a set outside the block not containing it lies
outside the block. -/
theorem notMem_of_coe_eq_inter (h : IsBlock ℋ) (hu : u ∈ ℋ) (hz : z ∉ ℋ)
    (huz : ¬(u : Set α) ⊆ z) (hc : (c : Set α) = u.1 ∩ z.1) : c ∉ ℋ := fun hcm ↦
  huz ((h.uniform z hz c hcm u hu).2.1 (hc ▸ inter_subset_right))

/-- The intersection of a set outside a block with a member of the block incomparable to it
is contained in every member of the block. -/
theorem inter_subset [IsClosureSystem p] (h : IsBlock ℋ) (hu : u ∈ ℋ) (hv : v ∈ ℋ)
    (hz : z ∉ ℋ) (huz : ¬(u : Set α) ⊆ z) : u.1 ∩ z.1 ⊆ (v : Set α) :=
  (h.uniform _ (h.notMem_of_coe_eq_inter (c := ProperClosed.inter u z) hu hz huz rfl)
    u hu v hv).1.1 inter_subset_left

/-- The intersection of a set outside a block with a member of the block incomparable to it
does not depend on the member. -/
theorem inter_eq_inter [IsClosureSystem p] (h : IsBlock ℋ) (hu : u ∈ ℋ) (hv : v ∈ ℋ)
    (hz : z ∉ ℋ) (huz : ¬(u : Set α) ⊆ z) : u.1 ∩ z.1 = v.1 ∩ z.1 := by
  have hvz : ¬(v : Set α) ⊆ z := fun hvz ↦ huz ((h.uniform z hz u hu v hv).2.2 hvz)
  exact Subset.antisymm (subset_inter (h.inter_subset hu hv hz huz) inter_subset_right)
    (subset_inter (h.inter_subset hv hu hz hvz) inter_subset_right)

end IsBlock

/-- The map `θ` on the block `ℋ` can replace the bijection `ψ` there: it is injective, has the
same image as `ψ`, and preserves comparability and intersections of incomparable sets. -/
structure IsReplacement (ψ : ProperClosed p ≃ ProperClosed q) (ℋ : Set (ProperClosed p))
    (θ : ℋ → ProperClosed q) : Prop where
  /-- The map `θ` is injective. -/
  injective : Injective θ
  /-- The map `θ` has the same image as `ψ`. -/
  range_eq : range θ = ψ '' ℋ
  /-- Two members of `ℋ` are comparable if and only if their images under `θ` are. -/
  comparable_iff : ∀ u u' : ℋ, ((θ u : Set β) ⊆ θ u' ∨ (θ u' : Set β) ⊆ θ u) ↔
    ((u.1 : Set α) ⊆ u'.1 ∨ (u'.1 : Set α) ⊆ u.1)
  /-- The intersection of two incomparable members of `ℋ` is mapped by `θ` to the intersection
  of their images. -/
  map_inter : ∀ u u' c : ℋ, ¬(u.1 : Set α) ⊆ u'.1 → ¬(u'.1 : Set α) ⊆ u.1 →
    (c.1 : Set α) = u.1.1 ∩ u'.1.1 → (θ c : Set β) = (θ u).1 ∩ (θ u').1

open Classical in
/-- The map which is `θ` on `ℋ` and `ψ` elsewhere. -/
noncomputable def replaceFun (ψ : ProperClosed p ≃ ProperClosed q) (ℋ : Set (ProperClosed p))
    (θ : ℋ → ProperClosed q) (z : ProperClosed p) : ProperClosed q :=
  if hz : z ∈ ℋ then θ ⟨z, hz⟩ else ψ z

section replaceFun

variable {ψ : ProperClosed p ≃ ProperClosed q} {ℋ : Set (ProperClosed p)}
  {θ : ℋ → ProperClosed q} {z : ProperClosed p}

theorem replaceFun_of_mem (hz : z ∈ ℋ) : replaceFun ψ ℋ θ z = θ ⟨z, hz⟩ :=
  by simp [replaceFun, hz]

theorem replaceFun_of_notMem (hz : z ∉ ℋ) : replaceFun ψ ℋ θ z = ψ z :=
  by simp [replaceFun, hz]

end replaceFun

namespace IsReplacement

variable {ψ : ProperClosed p ≃ ProperClosed q} {ℋ : Set (ProperClosed p)}
  {θ : ℋ → ProperClosed q} {z : ProperClosed p}

/-- Every value of `θ` is the image under `ψ` of a member of the block. -/
theorem exists_eq (h : IsReplacement ψ ℋ θ) (u : ℋ) : ∃ v ∈ ℋ, ψ v = θ u := by
  have : θ u ∈ ψ '' ℋ := h.range_eq ▸ mem_range_self u
  exact this

/-- On the block, `replaceFun` takes values of the form `ψ v` with `v` in the block. -/
theorem exists_eq_replaceFun (h : IsReplacement ψ ℋ θ) (hz : z ∈ ℋ) :
    ∃ v ∈ ℋ, ψ v = replaceFun ψ ℋ θ z := by
  rw [replaceFun_of_mem hz]
  exact h.exists_eq _

theorem injective_replaceFun (h : IsReplacement ψ ℋ θ) : Injective (replaceFun ψ ℋ θ) := by
  intro a b hab
  by_cases ha : a ∈ ℋ <;> by_cases hb : b ∈ ℋ
  · rw [replaceFun_of_mem ha, replaceFun_of_mem hb] at hab
    exact congrArg Subtype.val (h.injective hab)
  · obtain ⟨v, hv, hva⟩ := h.exists_eq_replaceFun ha
    rw [replaceFun_of_notMem hb] at hab
    exact absurd (ψ.injective (hva.trans hab) ▸ hv) hb
  · obtain ⟨v, hv, hvb⟩ := h.exists_eq_replaceFun hb
    rw [replaceFun_of_notMem ha] at hab
    exact absurd (ψ.injective (hvb.trans hab.symm) ▸ hv) ha
  · rw [replaceFun_of_notMem ha, replaceFun_of_notMem hb] at hab
    exact ψ.injective hab

theorem surjective_replaceFun (h : IsReplacement ψ ℋ θ) : Surjective (replaceFun ψ ℋ θ) := by
  intro y
  by_cases hy : ψ.symm y ∈ ℋ
  · have : y ∈ range θ := by
      rw [h.range_eq]
      exact ⟨ψ.symm y, hy, ψ.apply_symm_apply y⟩
    obtain ⟨u, rfl⟩ := this
    exact ⟨u, replaceFun_of_mem u.2⟩
  · exact ⟨ψ.symm y, (replaceFun_of_notMem hy).trans (ψ.apply_symm_apply y)⟩

/-- The bijection which is `θ` on the block `ℋ` and `ψ` elsewhere. -/
noncomputable def replaceEquiv (h : IsReplacement ψ ℋ θ) : ProperClosed p ≃ ProperClosed q :=
  Equiv.ofBijective _ ⟨h.injective_replaceFun, h.surjective_replaceFun⟩

@[simp]
theorem replaceEquiv_apply (h : IsReplacement ψ ℋ θ) (z : ProperClosed p) :
    h.replaceEquiv z = replaceFun ψ ℋ θ z :=
  rfl

theorem replaceEquiv_of_mem (h : IsReplacement ψ ℋ θ) (hz : z ∈ ℋ) :
    h.replaceEquiv z = θ ⟨z, hz⟩ :=
  replaceFun_of_mem hz

theorem replaceEquiv_of_notMem (h : IsReplacement ψ ℋ θ) (hz : z ∉ ℋ) :
    h.replaceEquiv z = ψ z :=
  replaceFun_of_notMem hz

/-- **Replacement lemma.** If `ψ` preserves comparability and intersections of incomparable
sets and `ℋ` is a block, then so does the bijection which is `θ` on `ℋ` and `ψ` elsewhere. -/
theorem isInterEquiv_replaceEquiv [IsClosureSystem p] (h : IsReplacement ψ ℋ θ)
    (hψ : IsInterEquiv ψ) (hℋ : IsBlock ℋ) : IsInterEquiv h.replaceEquiv where
  comparable_iff A A' := by
    simp only [replaceEquiv_apply]
    by_cases hA : A ∈ ℋ <;> by_cases hA' : A' ∈ ℋ
    · rw [replaceFun_of_mem hA, replaceFun_of_mem hA']
      exact h.comparable_iff ⟨A, hA⟩ ⟨A', hA'⟩
    · obtain ⟨v, hv, hvA⟩ := h.exists_eq_replaceFun hA
      rw [← hvA, replaceFun_of_notMem hA', hψ.comparable_iff, or_comm,
        hℋ.comparable_iff hA' hv hA, or_comm]
    · obtain ⟨v, hv, hvA'⟩ := h.exists_eq_replaceFun hA'
      rw [← hvA', replaceFun_of_notMem hA, hψ.comparable_iff, hℋ.comparable_iff hA hv hA']
    · rw [replaceFun_of_notMem hA, replaceFun_of_notMem hA']
      exact hψ.comparable_iff A A'
  map_inter A A' C hAA' hA'A hC := by
    simp only [replaceEquiv_apply]
    by_cases hA : A ∈ ℋ <;> by_cases hA' : A' ∈ ℋ
    · have hCm : C ∈ ℋ := hℋ.inter_mem A hA A' hA' C hAA' hA'A hC
      rw [replaceFun_of_mem hA, replaceFun_of_mem hA', replaceFun_of_mem hCm]
      exact h.map_inter ⟨A, hA⟩ ⟨A', hA'⟩ ⟨C, hCm⟩ hAA' hA'A hC
    · obtain ⟨v, hv, hvA⟩ := h.exists_eq_replaceFun hA
      have hCn : C ∉ ℋ := hℋ.notMem_of_coe_eq_inter hA hA' hAA' hC
      rw [← hvA, replaceFun_of_notMem hA', replaceFun_of_notMem hCn]
      have hvA' : ¬(v : Set α) ⊆ A' := fun hc ↦ hAA' ((hℋ.uniform A' hA' A hA v hv).2.2 hc)
      have hA'v : ¬(A' : Set α) ⊆ v := fun hc ↦ hA'A ((hℋ.uniform A' hA' A hA v hv).1.2 hc)
      exact hψ.map_inter v A' C hvA' hA'v (hC.trans (hℋ.inter_eq_inter hA hv hA' hAA'))
    · obtain ⟨v, hv, hvA'⟩ := h.exists_eq_replaceFun hA'
      have hC' : (C : Set α) = A'.1 ∩ A.1 := hC.trans (inter_comm _ _)
      have hCn : C ∉ ℋ := hℋ.notMem_of_coe_eq_inter hA' hA hA'A hC'
      rw [← hvA', replaceFun_of_notMem hA, replaceFun_of_notMem hCn]
      have hvA : ¬(v : Set α) ⊆ A := fun hc ↦ hA'A ((hℋ.uniform A hA A' hA' v hv).2.2 hc)
      have hAv : ¬(A : Set α) ⊆ v := fun hc ↦ hAA' ((hℋ.uniform A hA A' hA' v hv).1.2 hc)
      refine hψ.map_inter A v C hAv hvA ?_
      rw [hC', hℋ.inter_eq_inter hA' hv hA hA'A, inter_comm]
    · have hCn : C ∉ ℋ := hℋ.inter_notMem A hA A' hA' C hAA' hA'A hC
      rw [replaceFun_of_notMem hA, replaceFun_of_notMem hA', replaceFun_of_notMem hCn]
      exact hψ.map_inter A A' C hAA' hA'A hC

/-- If `θ` does not preserve inclusion, neither does `replaceEquiv`. -/
theorem not_forall_subset_replaceEquiv (h : IsReplacement ψ ℋ θ)
    (hθ : ∃ u u' : ℋ, (u.1 : Set α) ⊆ u'.1 ∧ ¬(θ u : Set β) ⊆ θ u') :
    ¬∀ A A' : ProperClosed p, (A : Set α) ⊆ A' →
      (h.replaceEquiv A : Set β) ⊆ h.replaceEquiv A' := by
  obtain ⟨u, u', huu', hθu⟩ := hθ
  intro hmono
  have := hmono u u' huu'
  rw [h.replaceEquiv_of_mem u.2, h.replaceEquiv_of_mem u'.2] at this
  exact hθu this

end IsReplacement

/-- The identity preserves comparability and intersections of incomparable sets. -/
theorem isInterEquiv_refl : IsInterEquiv (Equiv.refl (ProperClosed p)) where
  comparable_iff _ _ := Iff.rfl
  map_inter _ _ _ _ _ hC := hC

/-- A bijection between proper closed sets which preserves and reflects inclusion preserves
comparability and intersections of incomparable sets. -/
theorem IsInterEquiv.of_subset_iff [IsClosureSystem q] {ψ : ProperClosed p ≃ ProperClosed q}
    (h : ∀ A A' : ProperClosed p, (ψ A : Set β) ⊆ ψ A' ↔ (A : Set α) ⊆ A') :
    IsInterEquiv ψ where
  comparable_iff A A' := by rw [h, h]
  map_inter A A' C _ _ hC := by
    refine Subset.antisymm (subset_inter ((h C A).2 (hC ▸ inter_subset_left))
      ((h C A').2 (hC ▸ inter_subset_right))) ?_
    have hD : ψ (ψ.symm (ProperClosed.inter (ψ A) (ψ A'))) = ProperClosed.inter (ψ A) (ψ A') :=
      ψ.apply_symm_apply _
    have h₁ : (ψ.symm (ProperClosed.inter (ψ A) (ψ A')) : Set α) ⊆ A :=
      (h _ A).1 (by rw [hD]; exact inter_subset_left)
    have h₂ : (ψ.symm (ProperClosed.inter (ψ A) (ψ A')) : Set α) ⊆ A' :=
      (h _ A').1 (by rw [hD]; exact inter_subset_right)
    have h₃ := (h _ C).2 (hC ▸ subset_inter h₁ h₂)
    rwa [hD] at h₃

/-- **Changing the identity on a block.** A bijection `θ` of a block onto itself which
preserves comparability and intersections of incomparable sets extends by the identity to a
bijection of all proper closed sets with these properties. -/
theorem IsReplacement.isInterEquiv_replaceEquiv_refl [IsClosureSystem p]
    {ℋ : Set (ProperClosed p)} {θ : ℋ → ProperClosed p}
    (h : IsReplacement (Equiv.refl _) ℋ θ) (hℋ : IsBlock ℋ) : IsInterEquiv h.replaceEquiv :=
  h.isInterEquiv_replaceEquiv isInterEquiv_refl hℋ

/-- A map `θ` of a block into the proper closed sets with image the block itself, preserving
comparability and intersections of incomparable sets, can replace the identity. -/
theorem isReplacement_refl {ℋ : Set (ProperClosed p)} {θ : ℋ → ProperClosed p}
    (hinj : Injective θ) (hrange : range θ = ℋ)
    (hcomp : ∀ u u' : ℋ, ((θ u : Set α) ⊆ θ u' ∨ (θ u' : Set α) ⊆ θ u) ↔
      ((u.1 : Set α) ⊆ u'.1 ∨ (u'.1 : Set α) ⊆ u.1))
    (hinter : ∀ u u' c : ℋ, ¬(u.1 : Set α) ⊆ u'.1 → ¬(u'.1 : Set α) ⊆ u.1 →
      (c.1 : Set α) = u.1.1 ∩ u'.1.1 → (θ c : Set α) = (θ u).1 ∩ (θ u').1) :
    IsReplacement (Equiv.refl _) ℋ θ where
  injective := hinj
  range_eq := by simpa using hrange
  comparable_iff := hcomp
  map_inter := hinter

namespace IsReplacement

variable [IsClosureSystem p] {ψ : Equiv.Perm (ProperClosed p)} {ℋ : Set (ProperClosed p)}
  {θ : ℋ → ProperClosed p}

/-- The automorphism of the lattice of closure subsystems induced by replacing `ψ` on a block
by `θ`. -/
noncomputable def replaceOrderIso [Finite α] (h : IsReplacement ψ ℋ θ) (hψ : IsInterEquiv ψ)
    (hℋ : IsBlock ℋ) : ClosureSubsystem p ≃o ClosureSubsystem p :=
  ClosureSubsystem.orderIsoOfInterEquiv h.replaceEquiv (h.isInterEquiv_replaceEquiv hψ hℋ)

/-- The automorphism `replaceOrderIso` acts on the atoms by the bijection `replaceEquiv`. -/
theorem properClosedEquivOfOrderIso_replaceOrderIso [Finite α] (h : IsReplacement ψ ℋ θ)
    (hψ : IsInterEquiv ψ) (hℋ : IsBlock ℋ) :
    ClosureSubsystem.properClosedEquivOfOrderIso (h.replaceOrderIso hψ hℋ) = h.replaceEquiv :=
  ClosureSubsystem.properClosedEquivOfOrderIso_orderIsoOfInterEquiv
    (h.isInterEquiv_replaceEquiv hψ hℋ)

omit [IsClosureSystem p] in
/-- If `θ` does not preserve inclusion, no order automorphism of the closed sets acts on the
proper closed sets as `replaceEquiv`. In particular this holds when `ψ` itself comes from an
order automorphism of the closed sets, see `FCA.IsInterEquiv.of_subset_iff`. -/
theorem not_exists_orderIso (h : IsReplacement ψ ℋ θ)
    (hθ : ∃ u u' : ℋ, (u.1 : Set α) ⊆ u'.1 ∧ ¬(θ u : Set α) ⊆ θ u') :
    ¬∃ e : {A : Set α // p A} ≃o {A : Set α // p A},
      ∀ A : ProperClosed p, (e ⟨A, A.2.1⟩ : Set α) = h.replaceEquiv A := by
  rintro ⟨e, he⟩
  refine h.not_forall_subset_replaceEquiv hθ fun A A' hAA' ↦ ?_
  rw [← he A, ← he A']
  exact e.monotone (show (⟨A, A.2.1⟩ : {A : Set α // p A}) ≤ ⟨A', A'.2.1⟩ from hAA')

end IsReplacement

end FCA
