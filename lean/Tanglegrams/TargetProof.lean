import Tanglegrams.CoherentRouteAssembly
import Tanglegrams.FullEdgeConflicts

namespace Tanglegrams

private theorem splitGeometry_of_protected_clean (T : Tanglegram)
    (pair : ProtectedPair T (T.labels \ T.dirtyLabels)) : Nonempty (SplitGeometry T) := by
  classical
  have clean : ∀ x ∈ T.labels \ T.dirtyLabels, x ∉ T.dirtyLabels :=
    fun _ hx => (Finset.mem_sdiff.mp hx).2
  obtain ⟨reference, valid⟩ := pair.exists_valid_local_orders_of_clean Finset.sdiff_subset clean
  let routes (a : pair.BushVertex) : pair.ComponentAngles Finset.sdiff_subset reference a :=
    Classical.choice (pair.exists_component_angles Finset.sdiff_subset clean reference valid a)
  exact ⟨SplitGeometry.of_reference_routes T pair reference valid (fun a => (routes a).toReferenceRoute)
    (pair.reference_routes_project_conflict (inside := Finset.sdiff_subset) (reference := reference)
      (clean := Finset.Subset.rfl) valid routes)⟩

/-- Every tanglegram has a layout in which every crossing joins two labels
belonging to nonplanar induced quartets. -/
theorem Tanglegram.cleanLayout (T : Tanglegram) : T.CleanLayout := by
  by_cases hasClean : (T.labels \ T.dirtyLabels).Nonempty
  · have overlap : (T.labels ∩ (T.labels \ T.dirtyLabels)).Nonempty := by
      rwa [Finset.inter_eq_right.mpr Finset.sdiff_subset]
    obtain ⟨pair⟩ := ProtectedPair.exists_of_nonempty T overlap
    obtain ⟨geometry⟩ := splitGeometry_of_protected_clean T pair
    exact geometry.cleanLayout
  · exact T.cleanLayout_of_no_clean hasClean

/-- With `k` nonplanar induced quartets, the crossing number is at most
`(4 * k).choose 2`. -/
theorem quadraticBound : QuadraticBound :=
  quadraticBound_of_cleanLayouts Tanglegram.cleanLayout

/-- A bound depending only on the number of nonplanar induced quartets. -/
theorem boundedByBadQuartets : BoundedByBadQuartets :=
  boundedByBadQuartets_of_quadraticBound quadraticBound

end Tanglegrams
