import Tanglegrams.Bounds

/-!
# The external planarity criterion used in the manuscript

The criterion is exposed as a proposition, not declared as an axiom. The
lemmas below prove exactly the counting argument that uses it.
-/

namespace Tanglegrams

/-- The tanglegram Kuratowski theorem, in terms of restrictions of frontiers. -/
def QuartetCriterion : Prop :=
  ∀ (T : Tanglegram) (S : Finset Nat), S ⊆ T.labels →
    (∀ Q ∈ T.badQuartets, ¬ Q ⊆ S) → T.planarOn S

namespace Tanglegram

theorem badQuartet_subset_dirtyLabels {T : Tanglegram} {Q : Finset Nat}
    (hQ : Q ∈ T.badQuartets) : Q ⊆ T.dirtyLabels := by
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨Q, hQ, ha⟩

/-- At most three originally dirty leaves cannot contain a bad quartet. -/
theorem no_badQuartet_of_card_inter_dirty_le_three (T : Tanglegram) (S : Finset Nat)
    (hsmall : (S ∩ T.dirtyLabels).card ≤ 3) : ∀ Q ∈ T.badQuartets, ¬ Q ⊆ S := by
  intro Q hQ hQS
  have hsub : Q ⊆ S ∩ T.dirtyLabels :=
    fun _a ha => Finset.mem_inter.mpr ⟨hQS ha, badQuartet_subset_dirtyLabels hQ ha⟩
  have hlen : Q.card = 4 := ((T.mem_badQuartets Q).mp hQ).2.1
  have hle : Q.card ≤ 3 := (Finset.card_le_card hsub).trans hsmall
  omega

theorem planarOn_of_card_inter_dirty_le_three (criterion : QuartetCriterion)
    (T : Tanglegram) {S : Finset Nat} (hS : S ⊆ T.labels)
    (hsmall : (S ∩ T.dirtyLabels).card ≤ 3) : T.planarOn S :=
  criterion T S hS (T.no_badQuartet_of_card_inter_dirty_le_three S hsmall)

end Tanglegram

/-- The formulation with a separate bound for each exact value of k. -/
theorem boundedByBadQuartets_iff_pointwise :
    BoundedByBadQuartets ↔
      ∀ k : Nat, ∃ B : Nat, ∀ T : Tanglegram,
        T.badQuartets.card = k → T.crossingNumber ≤ B := by
  constructor
  · rintro ⟨bound, h⟩ k
    exact ⟨bound k, fun T hk => hk ▸ h T⟩
  · intro h
    classical
    let bound := fun k => Classical.choose (h k)
    exact ⟨bound, fun T => Classical.choose_spec (h T.badQuartets.card) T rfl⟩

end Tanglegrams
