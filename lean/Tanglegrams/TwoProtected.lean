import Tanglegrams.Assembly
import Tanglegrams.IrreducibleLayout
import Tanglegrams.PhysicalBushProjection
import Tanglegrams.SmallPlanarity

namespace Tanglegrams

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

theorem irreducible_of_card_two (inside : kept ⊆ T.labels) (two : kept.card = 2) : pair.Irreducible := by
  intro C inLeft _
  have subset : C ⊆ kept := by
    rw [← pair.skeletonPair_labels inside]
    exact PlaneTree.subset_leafOrder_of_mem_clades inLeft
  have nonempty := PlaneTree.nonempty_of_mem_clades inLeft
  by_cases small : C.card ≤ 1
  · exact Or.inr (Finset.card_eq_one.mp
      (Nat.le_antisymm small (Finset.card_pos.mpr nonempty)))
  · exact Or.inl (Finset.eq_of_subset_of_card_le subset (by omega))

theorem small_planar_of_card_two (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) (two : kept.card = 2)
    (S : Finset (Unprotected T kept)) (size : S.card ≤ 2) :
    T.planarOn (kept ∪ S.image Subtype.val) := by
  have nonempty : kept.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := nonempty
  apply T.planarOn_of_card_le_four_of_clean _ _ (Finset.mem_union_left _ hz) (clean z hz)
  · intro a ha
    rcases Finset.mem_union.mp ha with hk | hs
    · exact inside hk
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      exact x.property.1
  · have imageCard : (S.image Subtype.val).card ≤ S.card := Finset.card_image_le
    have unionCard := Finset.card_union_le kept (S.image Subtype.val)
    omega

theorem common_gaps_of_card_two (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) (two : kept.card = 2) :
    ∃ bl br : AttachmentAddress → Bool,
      pair.left.protectedOrder bl = pair.right.protectedOrder br ∧
      pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br) :=
  pair.irreducible_common_gaps inside clean (pair.irreducible_of_card_two inside two)
    (small_planar_of_card_two inside clean two)

end ProtectedPair

namespace Tanglegram

/-- Two chosen clean labels can always be protected from every crossing. -/
theorem agreementOn_two_clean (T : Tanglegram) {kept : Finset Nat}
    (inside : kept ⊆ T.labels) (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (two : kept.card = 2) :
    ∃ layout ∈ T.layouts, AgreementOn layout kept T.labels := by
  have overlap : (T.labels ∩ kept).Nonempty := by
    rw [Finset.inter_eq_right.mpr inside]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨pair⟩ := ProtectedPair.exists_of_nonempty T overlap
  obtain ⟨bl, br, common, assigned⟩ := pair.common_gaps_of_card_two inside clean two
  exact pair.agreementOn_from_common_order_and_gaps inside bl br common assigned

theorem cleanLayout_of_at_most_two_clean (T : Tanglegram)
    (small : (T.labels \ T.dirtyLabels).card ≤ 2) : T.CleanLayout := by
  by_cases tiny : (T.labels \ T.dirtyLabels).card ≤ 1
  · exact T.cleanLayout_of_at_most_one_clean tiny
  · obtain ⟨layout, admissible, agreement⟩ :=
      T.agreementOn_two_clean Finset.sdiff_subset (fun _ ha => (Finset.mem_sdiff.mp ha).2) (by omega)
    exact ⟨layout, admissible, T.crossingsWithin_of_agreementOn layout agreement⟩

theorem crossingNumber_le_choose_bad_of_at_most_two_clean (T : Tanglegram)
    (small : (T.labels \ T.dirtyLabels).card ≤ 2) :
    T.crossingNumber ≤ (4 * T.badQuartets.card).choose 2 :=
  T.crossingNumber_le_choose_bad (T.cleanLayout_of_at_most_two_clean small)

end Tanglegram
end Tanglegrams
