import Tanglegrams.TwoProtected
import Tanglegrams.KuratowskiInsertion

namespace Tanglegrams

/-- In the irreducible case, all clean leaves can be protected using the
quartet criterion and the gap argument on the actual bush graph. -/
theorem Tanglegram.cleanLayout_of_irreducible_protection (T : Tanglegram)
    (criterion : QuartetCriterion) (pair : ProtectedPair T (T.labels \ T.dirtyLabels))
    (irreducible : pair.Irreducible) : T.CleanLayout := by
  have clean : ∀ a ∈ T.labels \ T.dirtyLabels, a ∉ T.dirtyLabels :=
    fun _ ha => (Finset.mem_sdiff.mp ha).2
  obtain ⟨bl, br, common, assigned⟩ :=
    pair.irreducible_common_gaps Finset.sdiff_subset clean irreducible
      (ProtectedPair.planarOn_kept_with_two_labels criterion Finset.sdiff_subset clean)
  exact pair.cleanLayout_from_common_order_and_gaps bl br common assigned

theorem Tanglegram.crossingNumber_le_choose_bad_of_irreducible_protection (T : Tanglegram)
    (pair : ProtectedPair T (T.labels \ T.dirtyLabels)) (irreducible : pair.Irreducible) :
    T.crossingNumber ≤ (4 * T.badQuartets.card).choose 2 :=
  T.crossingNumber_le_choose_bad (T.cleanLayout_of_irreducible_protection quartetCriterion pair irreducible)

/-- The geometric construction is needed only for a reducible protected
part with at least three clean leaves. -/
theorem quadraticBound_of_reducible_splitGeometry (criterion : QuartetCriterion)
    (geometry : ∀ (T : Tanglegram) (pair : ProtectedPair T (T.labels \ T.dirtyLabels)),
      2 < (T.labels \ T.dirtyLabels).card → ¬ pair.Irreducible → Nonempty (SplitGeometry T)) :
    QuadraticBound := by
  apply quadraticBound_of_cleanLayouts
  intro T
  by_cases small : (T.labels \ T.dirtyLabels).card ≤ 2
  · exact T.cleanLayout_of_at_most_two_clean small
  · have overlap : (T.labels ∩ (T.labels \ T.dirtyLabels)).Nonempty := by
      rw [Finset.inter_eq_right.mpr Finset.sdiff_subset]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨pair⟩ := ProtectedPair.exists_of_nonempty T overlap
    by_cases h : pair.Irreducible
    · exact T.cleanLayout_of_irreducible_protection criterion pair h
    · obtain ⟨data⟩ := geometry T pair (by omega) h
      exact data.cleanLayout

theorem boundedByBadQuartets_of_reducible_splitGeometry (criterion : QuartetCriterion)
    (geometry : ∀ (T : Tanglegram) (pair : ProtectedPair T (T.labels \ T.dirtyLabels)),
      2 < (T.labels \ T.dirtyLabels).card → ¬ pair.Irreducible → Nonempty (SplitGeometry T)) :
    BoundedByBadQuartets :=
  boundedByBadQuartets_of_quadraticBound (quadraticBound_of_reducible_splitGeometry criterion geometry)

/-- A reduction to split geometry for reducible protected parts, using the
proved induced-quartet planarity criterion. -/
theorem quadraticBound_of_reducible_geometry
    (geometry : ∀ (T : Tanglegram) (pair : ProtectedPair T (T.labels \ T.dirtyLabels)),
      2 < (T.labels \ T.dirtyLabels).card → ¬ pair.Irreducible → Nonempty (SplitGeometry T)) :
    QuadraticBound :=
  quadraticBound_of_reducible_splitGeometry quartetCriterion geometry

theorem boundedByBadQuartets_of_reducible_geometry
    (geometry : ∀ (T : Tanglegram) (pair : ProtectedPair T (T.labels \ T.dirtyLabels)),
      2 < (T.labels \ T.dirtyLabels).card → ¬ pair.Irreducible → Nonempty (SplitGeometry T)) :
    BoundedByBadQuartets :=
  boundedByBadQuartets_of_quadraticBound (quadraticBound_of_reducible_geometry geometry)

end Tanglegrams
