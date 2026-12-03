import Tanglegrams.Model

/-! Counting consequences of protecting the leaves outside the bad quartets. -/

namespace Tanglegrams
namespace Tanglegram

theorem dirtyLabels_subset (T : Tanglegram) : T.dirtyLabels ⊆ T.labels := by
  intro a ha
  obtain ⟨quartet, hquartet, haquartet⟩ := Finset.mem_biUnion.mp ha
  exact (T.mem_badQuartets quartet).mp hquartet |>.1 haquartet

theorem card_dirtyLabels_le (T : Tanglegram) :
    T.dirtyLabels.card ≤ 4 * T.badQuartets.card := by
  unfold dirtyLabels
  calc
    (T.badQuartets.biUnion id).card ≤ ∑ S ∈ T.badQuartets, S.card :=
      Finset.card_biUnion_le
    _ = ∑ _S ∈ T.badQuartets, 4 :=
      Finset.sum_congr rfl (fun S h => (T.mem_badQuartets S).mp h |>.2.1)
    _ = 4 * T.badQuartets.card := by simp [Nat.mul_comm]

theorem card_crossings_le_of_within (T : Tanglegram) {layout : Layout} {S : Finset Nat}
    (h : T.CrossingsWithin layout S) : (T.crossings layout).card ≤ S.card.choose 2 := by
  suffices hsub : T.crossings layout ⊆ S.powersetCard 2 by
    simpa using Finset.card_le_card hsub
  intro pair hpair
  refine Finset.mem_powersetCard.mpr ⟨h pair hpair, ?_⟩
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpair).1).2

theorem crossingNumber_le_choose_dirty (T : Tanglegram) (h : T.CleanLayout) :
    T.crossingNumber ≤ T.dirtyLabels.card.choose 2 := by
  obtain ⟨layout, admissible, hWithin⟩ := h
  exact (T.crossingNumber_le admissible).trans (T.card_crossings_le_of_within hWithin)

theorem crossingNumber_le_choose_bad (T : Tanglegram) (h : T.CleanLayout) :
    T.crossingNumber ≤ (4 * T.badQuartets.card).choose 2 :=
  (T.crossingNumber_le_choose_dirty h).trans (Nat.choose_mono 2 T.card_dirtyLabels_le)

end Tanglegram

theorem quadraticBound_of_cleanLayouts
    (h : ∀ T : Tanglegram, T.CleanLayout) : QuadraticBound :=
  fun T => T.crossingNumber_le_choose_bad (h T)

theorem boundedByBadQuartets_of_quadraticBound
    (h : QuadraticBound) : BoundedByBadQuartets :=
  ⟨fun k => (4 * k).choose 2, h⟩

theorem boundedByBadQuartets_of_cleanLayouts
    (h : ∀ T : Tanglegram, T.CleanLayout) : BoundedByBadQuartets :=
  boundedByBadQuartets_of_quadraticBound (quadraticBound_of_cleanLayouts h)

end Tanglegrams
