/-
Copyright (c) 2026 Tom Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hanika
-/
module

public import FCA.Order.ClosureSubsystem.Determined

/-!
# Flipping a decomposable block

A decomposable block `ℋ` of proper closed sets of a closure system on a finite type is the
ordinal sum of a lower and an upper part. Exchanging the two parts gives another partial order
on the proper closed sets, with the same comparable pairs and the same meets of incomparable
pairs. Its principal down-sets form a closure system, and the map sending a proper closed set to
its down-set preserves comparability and intersections of incomparable sets, but reverses an
inclusion.

Together with `FCA.IsInterEquiv.subset_iff_of_not_isDecomposable` this shows that, on a finite
type, a closure system has no decomposable block if and only if every intersection-preserving
bijection from its proper closed sets is an order embedding. This is the form for closure
systems of Shevrin's theorem on strictly lattice-determined semilattices.

## Main definitions

* `FCA.IsInterOrder r`: the relation `r` is a partial order on the proper closed sets with the
  same comparable pairs as inclusion, in which the intersection of two incomparable sets is
  their greatest lower bound.
* `FCA.downSet r x`: the principal down-set of `x` with respect to `r`, as a set of
  `Option (ProperClosed p)`.
* `FCA.flipRel ℋ t`: the order obtained by exchanging the members of `ℋ` strictly below `t` with
  the members above `t`.

## Main results

* `FCA.IsClosureSystem.of_inter_mem`: on a finite type, a family of sets containing the whole
  set and closed under binary intersections is a closure system.
* `FCA.IsInterOrder.exists_isInterEquiv`: every such order is realised by a closure system.
* `FCA.IsBlock.isInterOrder_flipRel`: flipping a block at a member comparable with all members
  gives such an order.
* `FCA.IsBlock.exists_isInterEquiv_not_subset`: a decomposable block yields an
  intersection-preserving bijection which is not inclusion-preserving.
* `FCA.forall_isBlock_not_isDecomposable_iff`: the characterisation.

## References

* [L. N. Shevrin, *Fundamental questions in the theory of projectivities of
  semilattices*][shevrin1965]
-/

@[expose] public section

open Set Function Order

universe u

namespace FCA

variable {α : Type*} {p : Set α → Prop}

/-- On a finite type, a family of sets which contains the whole set and is closed under binary
intersections is a closure system. -/
theorem IsClosureSystem.of_inter_mem [Finite α] (huniv : p univ)
    (hinter : ∀ A B, p A → p B → p (A ∩ B)) : IsClosureSystem p where
  sInter_mem S := by
    have hfin : S.Finite := S.toFinite
    induction S, hfin using Set.Finite.induction_on with
    | empty => intro _; simpa using huniv
    | insert _ _ ih =>
      intro hS
      rw [sInter_insert]
      exact hinter _ _ (hS _ (mem_insert _ _)) (ih fun A hA ↦ hS A (mem_insert_of_mem _ hA))

/-! ### Realising an order by a closure system -/

/-- A relation on the proper closed sets is an *intersection order* if it is a partial order
with the same comparable pairs as inclusion in which the intersection of two incomparable sets
is their greatest lower bound. -/
structure IsInterOrder (r : ProperClosed p → ProperClosed p → Prop) : Prop where
  /-- The relation is reflexive. -/
  refl : ∀ x, r x x
  /-- The relation is transitive. -/
  trans : ∀ x y z, r x y → r y z → r x z
  /-- The relation is antisymmetric. -/
  antisymm : ∀ x y, r x y → r y x → x = y
  /-- Two sets are comparable in the relation if and only if they are comparable by inclusion. -/
  comparable_iff : ∀ x y, (r x y ∨ r y x) ↔ ((x : Set α) ⊆ y ∨ (y : Set α) ⊆ x)
  /-- The intersection of two incomparable sets is below the first. -/
  inter_left : ∀ x y c : ProperClosed p, ¬(x : Set α) ⊆ y → ¬(y : Set α) ⊆ x →
    (c : Set α) = x.1 ∩ y.1 → r c x
  /-- Every common lower bound of two incomparable sets is below their intersection. -/
  le_inter : ∀ x y c z : ProperClosed p, ¬(x : Set α) ⊆ y → ¬(y : Set α) ⊆ x →
    (c : Set α) = x.1 ∩ y.1 → r z x → r z y → r z c

/-- The principal down-set of `x` with respect to `r`, as a set of `Option (ProperClosed p)`
not containing `none`. -/
def downSet (r : ProperClosed p → ProperClosed p → Prop) (x : ProperClosed p) :
    Set (Option (ProperClosed p)) :=
  {b | ∃ y, b = some y ∧ r y x}

/-- The sets which are the whole type or a principal down-set of `r`. -/
def IsDownSet (r : ProperClosed p → ProperClosed p → Prop)
    (B : Set (Option (ProperClosed p))) : Prop :=
  B = univ ∨ ∃ x, B = downSet r x

variable {r : ProperClosed p → ProperClosed p → Prop} {x y z : ProperClosed p}

@[simp]
theorem some_mem_downSet : some y ∈ downSet r x ↔ r y x :=
  ⟨fun ⟨_, h, hr⟩ ↦ Option.some.inj h ▸ hr, fun h ↦ ⟨y, rfl, h⟩⟩

@[simp]
theorem none_notMem_downSet : none ∉ downSet r x :=
  fun ⟨_, h, _⟩ ↦ nomatch h

theorem downSet_ne_univ : downSet r x ≠ univ :=
  fun h ↦ none_notMem_downSet (h ▸ mem_univ _)

namespace IsInterOrder

/-- The intersection of two incomparable sets is below the second. -/
theorem inter_right (h : IsInterOrder r) {c : ProperClosed p} (hxy : ¬(x : Set α) ⊆ y)
    (hyx : ¬(y : Set α) ⊆ x) (hc : (c : Set α) = x.1 ∩ y.1) : r c y :=
  h.inter_left y x c hyx hxy (hc.trans (inter_comm _ _))

/-- Down-sets are ordered as the relation. -/
theorem downSet_subset_iff (h : IsInterOrder r) : downSet r x ⊆ downSet r y ↔ r x y := by
  refine ⟨fun hs ↦ some_mem_downSet.1 (hs (some_mem_downSet.2 (h.refl x))), fun hxy b ↦ ?_⟩
  rintro ⟨w, rfl, hw⟩
  exact some_mem_downSet.2 (h.trans _ _ _ hw hxy)

theorem downSet_injective (h : IsInterOrder r) : Injective (downSet r) := fun x y hxy ↦
  h.antisymm x y (h.downSet_subset_iff.1 hxy.subset) (h.downSet_subset_iff.1 hxy.superset)

/-- The down-set of the intersection of two incomparable sets is the intersection of their
down-sets. -/
theorem downSet_eq_inter (h : IsInterOrder r) {c : ProperClosed p} (hxy : ¬(x : Set α) ⊆ y)
    (hyx : ¬(y : Set α) ⊆ x) (hc : (c : Set α) = x.1 ∩ y.1) :
    downSet r c = downSet r x ∩ downSet r y := by
  refine Subset.antisymm (subset_inter (h.downSet_subset_iff.2 (h.inter_left x y c hxy hyx hc))
    (h.downSet_subset_iff.2 (h.inter_right hxy hyx hc))) ?_
  rintro b ⟨⟨w, rfl, hwx⟩, hwy⟩
  exact some_mem_downSet.2 (h.le_inter x y c w hxy hyx hc hwx (some_mem_downSet.1 hwy))

/-- The intersection of two down-sets is a down-set. -/
theorem exists_downSet_inter [IsClosureSystem p] (h : IsInterOrder r) (x y : ProperClosed p) :
    ∃ c, downSet r x ∩ downSet r y = downSet r c := by
  by_cases hxy : r x y
  · exact ⟨x, inter_eq_left.2 (h.downSet_subset_iff.2 hxy)⟩
  by_cases hyx : r y x
  · exact ⟨y, inter_eq_right.2 (h.downSet_subset_iff.2 hyx)⟩
  have hs : ¬((x : Set α) ⊆ y ∨ (y : Set α) ⊆ x) := fun hs ↦
    ((h.comparable_iff x y).2 hs).elim hxy hyx
  exact ⟨ProperClosed.inter x y,
    (h.downSet_eq_inter (fun h' ↦ hs (.inl h')) (fun h' ↦ hs (.inr h')) rfl).symm⟩

/-- The down-sets of an intersection order, with the whole type, form a closure system. -/
theorem isClosureSystem_isDownSet [Finite α] [IsClosureSystem p] (h : IsInterOrder r) :
    IsClosureSystem (IsDownSet r) := by
  refine IsClosureSystem.of_inter_mem (.inl rfl) ?_
  rintro A B (rfl | ⟨x, rfl⟩) hB
  · rwa [univ_inter]
  · rcases hB with rfl | ⟨y, rfl⟩
    · rw [inter_univ]; exact .inr ⟨x, rfl⟩
    · obtain ⟨c, hc⟩ := h.exists_downSet_inter x y
      exact .inr ⟨c, hc⟩

/-- The bijection from the proper closed sets onto the down-sets of an intersection order. -/
noncomputable def downEquiv (h : IsInterOrder r) :
    ProperClosed p ≃ ProperClosed (IsDownSet r) :=
  Equiv.ofBijective (fun x ↦ ⟨downSet r x, .inr ⟨x, rfl⟩, downSet_ne_univ⟩)
    ⟨fun _ _ hxy ↦ h.downSet_injective (congrArg Subtype.val hxy), by
      rintro ⟨B, hB | ⟨x, rfl⟩, hne⟩
      · exact (hne hB).elim
      · exact ⟨x, rfl⟩⟩

@[simp]
theorem coe_downEquiv (h : IsInterOrder r) (x : ProperClosed p) :
    (h.downEquiv x : Set (Option (ProperClosed p))) = downSet r x :=
  rfl

/-- The bijection onto the down-sets is ordered as the relation. -/
theorem downEquiv_subset_iff (h : IsInterOrder r) :
    (h.downEquiv x : Set (Option (ProperClosed p))) ⊆ h.downEquiv y ↔ r x y :=
  h.downSet_subset_iff

/-- The bijection onto the down-sets preserves comparability and intersections of incomparable
sets. -/
theorem isInterEquiv_downEquiv (h : IsInterOrder r) : IsInterEquiv h.downEquiv where
  comparable_iff x y := by
    rw [h.downEquiv_subset_iff, h.downEquiv_subset_iff, h.comparable_iff]
  map_inter x y c hxy hyx hc := h.downSet_eq_inter hxy hyx hc

/-- **Realisation of an intersection order.** On a finite type, every intersection order on the
proper closed sets of a closure system is the inclusion order of the proper closed sets of
another closure system, along a bijection which preserves comparability and intersections of
incomparable sets. -/
theorem exists_isInterEquiv [Finite α] [IsClosureSystem p] (h : IsInterOrder r) :
    ∃ (q : Set (Option (ProperClosed p)) → Prop) (_ : IsClosureSystem q)
      (φ : ProperClosed p ≃ ProperClosed q), IsInterEquiv φ ∧
      ∀ x y : ProperClosed p, (φ x : Set (Option (ProperClosed p))) ⊆ φ y ↔ r x y :=
  ⟨IsDownSet r, h.isClosureSystem_isDownSet, h.downEquiv, h.isInterEquiv_downEquiv,
    fun _ _ ↦ h.downEquiv_subset_iff⟩

end IsInterOrder

/-! ### Flipping a block -/

/-- The members of `ℋ` strictly below `t`. -/
def lowerPart (ℋ : Set (ProperClosed p)) (t : ProperClosed p) : Set (ProperClosed p) :=
  {x | x ∈ ℋ ∧ (x : Set α) ⊂ t}

/-- The members of `ℋ` above `t`. -/
def upperPart (ℋ : Set (ProperClosed p)) (t : ProperClosed p) : Set (ProperClosed p) :=
  {x | x ∈ ℋ ∧ (t : Set α) ⊆ x}

/-- The order obtained from inclusion by exchanging the members of `ℋ` strictly below `t` with
the members of `ℋ` above `t`. -/
def flipRel (ℋ : Set (ProperClosed p)) (t x y : ProperClosed p) : Prop :=
  (x ∈ upperPart ℋ t ∧ y ∈ lowerPart ℋ t) ∨
    ((x : Set α) ⊆ y ∧ ¬(x ∈ lowerPart ℋ t ∧ y ∈ upperPart ℋ t))

variable {ℋ : Set (ProperClosed p)} {t : ProperClosed p}

theorem notMem_upperPart_of_mem_lowerPart (hx : x ∈ lowerPart ℋ t) : x ∉ upperPart ℋ t :=
  fun h ↦ hx.2.2 h.2

theorem ssubset_of_mem_lowerPart_of_mem_upperPart (hx : x ∈ lowerPart ℋ t)
    (hy : y ∈ upperPart ℋ t) : (x : Set α) ⊂ y :=
  ssubset_of_ssubset_of_subset hx.2 hy.2

theorem mem_lowerPart_or_mem_upperPart (ht : ∀ u ∈ ℋ, (u : Set α) ⊆ t ∨ (t : Set α) ⊆ u)
    (hx : x ∈ ℋ) : x ∈ lowerPart ℋ t ∨ x ∈ upperPart ℋ t := by
  by_cases h : (t : Set α) ⊆ x
  · exact .inr ⟨hx, h⟩
  · exact .inl ⟨hx, (ht x hx).resolve_right h, h⟩

/-- **Flipping a block.** Exchanging the two parts of a block at a member comparable with all
members gives an intersection order. -/
theorem IsBlock.isInterOrder_flipRel (hℋ : IsBlock ℋ)
    (ht : ∀ u ∈ ℋ, (u : Set α) ⊆ t ∨ (t : Set α) ⊆ u) : IsInterOrder (flipRel ℋ t) where
  refl x := .inr ⟨Subset.rfl, fun h ↦ notMem_upperPart_of_mem_lowerPart h.1 h.2⟩
  antisymm x y := by
    rintro (⟨hxU, hyL⟩ | ⟨hxy, hn⟩) (⟨hyU, hxL⟩ | ⟨hyx, hn'⟩)
    · exact (notMem_upperPart_of_mem_lowerPart hxL hxU).elim
    · exact (hn' ⟨hyL, hxU⟩).elim
    · exact (hn ⟨hxL, hyU⟩).elim
    · exact Subtype.ext (hxy.antisymm hyx)
  trans x y z := by
    rintro (⟨hxU, hyL⟩ | ⟨hxy, hn⟩) (⟨hyU, hzL⟩ | ⟨hyz, hn'⟩)
    · exact (notMem_upperPart_of_mem_lowerPart hyL hyU).elim
    · by_cases hz : z ∈ ℋ
      · rcases mem_lowerPart_or_mem_upperPart ht hz with hzL | hzU
        · exact .inl ⟨hxU, hzL⟩
        · exact (hn' ⟨hyL, hzU⟩).elim
      · exact .inr ⟨(hℋ.uniform z hz y hyL.1 x hxU.1).2.1 hyz, fun h ↦ hz h.2.1⟩
    · by_cases hx : x ∈ ℋ
      · rcases mem_lowerPart_or_mem_upperPart ht hx with hxL | hxU
        · exact (hn ⟨hxL, hyU⟩).elim
        · exact .inl ⟨hxU, hzL⟩
      · exact .inr ⟨(hℋ.uniform x hx y hyU.1 z hzL.1).1.1 hxy, fun h ↦ hx h.1.1⟩
    · refine .inr ⟨hxy.trans hyz, fun ⟨hxL, hzU⟩ ↦ ?_⟩
      by_cases hy : y ∈ ℋ
      · rcases mem_lowerPart_or_mem_upperPart ht hy with hyL | hyU
        · exact hn' ⟨hyL, hzU⟩
        · exact hn ⟨hxL, hyU⟩
      · have hzy : (z : Set α) ⊆ y := (hℋ.uniform y hy x hxL.1 z hzU.1).2.1 hxy
        exact hy (Subtype.ext (hyz.antisymm hzy) ▸ hzU.1)
  comparable_iff x y := by
    constructor
    · rintro ((⟨hxU, hyL⟩ | ⟨h, _⟩) | (⟨hyU, hxL⟩ | ⟨h, _⟩))
      · exact .inr (ssubset_of_mem_lowerPart_of_mem_upperPart hyL hxU).subset
      · exact .inl h
      · exact .inl (ssubset_of_mem_lowerPart_of_mem_upperPart hxL hyU).subset
      · exact .inr h
    · rintro (h | h)
      · by_cases hc : x ∈ lowerPart ℋ t ∧ y ∈ upperPart ℋ t
        · exact .inr (.inl ⟨hc.2, hc.1⟩)
        · exact .inl (.inr ⟨h, hc⟩)
      · by_cases hc : y ∈ lowerPart ℋ t ∧ x ∈ upperPart ℋ t
        · exact .inl (.inl ⟨hc.2, hc.1⟩)
        · exact .inr (.inr ⟨h, hc⟩)
  inter_left x y c hxy hyx hc := by
    refine .inr ⟨hc ▸ inter_subset_left, fun ⟨hcL, hxU⟩ ↦ ?_⟩
    by_cases hy : y ∈ ℋ
    · rcases mem_lowerPart_or_mem_upperPart ht hy with hyL | hyU
      · exact hyx (ssubset_of_mem_lowerPart_of_mem_upperPart hyL hxU).subset
      · exact hcL.2.2 (hc ▸ subset_inter hxU.2 hyU.2)
    · exact hℋ.notMem_of_coe_eq_inter hxU.1 hy hxy hc hcL.1
  le_inter x y c z hxy hyx hc := by
    have key : x ∈ lowerPart ℋ t → y ∈ lowerPart ℋ t → z ∈ upperPart ℋ t → flipRel ℋ t z c :=
      fun hxL hyL hzU ↦ .inl ⟨hzU, hℋ.inter_mem x hxL.1 y hyL.1 c hxy hyx hc,
        ssubset_of_subset_of_ssubset (hc ▸ inter_subset_left) hxL.2⟩
    rintro (⟨hzU, hxL⟩ | ⟨hzx, hn⟩) (⟨hzU', hyL⟩ | ⟨hzy, hn'⟩)
    · exact key hxL hyL hzU
    · by_cases hy : y ∈ ℋ
      · rcases mem_lowerPart_or_mem_upperPart ht hy with hyL | hyU
        · exact key hxL hyL hzU
        · exact (hxy (ssubset_of_mem_lowerPart_of_mem_upperPart hxL hyU).subset).elim
      · exact (hxy ((hℋ.uniform y hy z hzU.1 x hxL.1).2.1 hzy)).elim
    · by_cases hx : x ∈ ℋ
      · rcases mem_lowerPart_or_mem_upperPart ht hx with hxL | hxU
        · exact key hxL hyL hzU'
        · exact (hyx (ssubset_of_mem_lowerPart_of_mem_upperPart hyL hxU).subset).elim
      · exact (hyx ((hℋ.uniform x hx z hzU'.1 y hyL.1).2.1 hzx)).elim
    · refine .inr ⟨hc ▸ subset_inter hzx hzy, fun ⟨hzL, hcU⟩ ↦ ?_⟩
      have htx : (t : Set α) ⊆ x := hcU.2.trans (hc ▸ inter_subset_left)
      have hty : (t : Set α) ⊆ y := hcU.2.trans (hc ▸ inter_subset_right)
      exact hℋ.inter_notMem x (fun hx ↦ hn ⟨hzL, hx, htx⟩) y (fun hy ↦ hn' ⟨hzL, hy, hty⟩) c
        hxy hyx hc hcU.1

/-- **A decomposable block can be flipped.** If a closure system on a finite type has a
decomposable block of proper closed sets, then there are another closure system and a bijection
between the proper closed sets which preserves comparability and intersections of incomparable
sets, but not inclusion. -/
theorem IsBlock.exists_isInterEquiv_not_subset [Finite α] [IsClosureSystem p]
    (hℋ : IsBlock ℋ) (hd : IsDecomposable ℋ) :
    ∃ (q : Set (Option (ProperClosed p)) → Prop) (_ : IsClosureSystem q)
      (φ : ProperClosed p ≃ ProperClosed q), IsInterEquiv φ ∧
      ∃ A B : ProperClosed p, (A : Set α) ⊆ B ∧
        ¬(φ A : Set (Option (ProperClosed p))) ⊆ φ B := by
  obtain ⟨t, htℋ, ⟨x, hxℋ, hxt⟩, ht⟩ := hd
  obtain ⟨q, hq, φ, hφ, hr⟩ := (hℋ.isInterOrder_flipRel ht).exists_isInterEquiv
  refine ⟨q, hq, φ, hφ, x, t, hxt.subset, fun h ↦ ?_⟩
  rcases (hr x t).1 h with ⟨_, htL⟩ | ⟨_, hn⟩
  · exact htL.2.2 Subset.rfl
  · exact hn ⟨⟨hxℋ, hxt⟩, htℋ, Subset.rfl⟩

/-- **Characterisation of strict determination.** A closure system on a finite type has no
decomposable block of proper closed sets if and only if every bijection from its proper closed
sets onto those of another closure system which preserves comparability and intersections of
incomparable sets is an order embedding. -/
theorem forall_isBlock_not_isDecomposable_iff {α : Type u} {p : Set α → Prop} [Finite α]
    [IsClosureSystem p] :
    (∀ ℋ : Set (ProperClosed p), IsBlock ℋ → ¬IsDecomposable ℋ) ↔
      ∀ (β : Type u) (q : Set β → Prop) [IsClosureSystem q]
        (φ : ProperClosed p ≃ ProperClosed q), IsInterEquiv φ →
        ∀ A B : ProperClosed p, (φ A : Set β) ⊆ φ B ↔ (A : Set α) ⊆ B := by
  refine ⟨fun hp β q _ φ hφ A B ↦ hφ.subset_iff_of_not_isDecomposable hp, fun H ℋ hℋ hd ↦ ?_⟩
  obtain ⟨q, hq, φ, hφ, A, B, hAB, hn⟩ := hℋ.exists_isInterEquiv_not_subset hd
  exact hn ((H _ q φ hφ A B).2 hAB)

end FCA
