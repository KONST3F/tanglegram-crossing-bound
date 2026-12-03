import Tanglegrams.PhysicalBushProjection
import Tanglegrams.AttachmentTracks
import Tanglegrams.RerootedTanglegram

namespace Tanglegrams

namespace ProtectedTree

theorem bush_is_clade {tree : ProtectedTree} {path : AttachmentAddress} {bush : PlaneTree}
    (found : tree.bushAt path = some bush) : bush.leafLabels ∈ tree.tree.clades := by
  obtain ⟨context, eq⟩ := bush_has_graftContext found
  rw [eq]
  exact context.leafLabels_mem_clades bush

theorem exists_rerooted_bush {old new : ProtectedTree} {kept retained : Finset Nat}
    (oldValid : old.Valid kept) (newValid : new.Valid retained)
    {spine : List PlaneTree} {anchor oldRoot : Nat}
    (original : old.tree.HasSpine anchor spine) (rooted : new.tree = PlaneTree.fromSpine oldRoot spine.reverse)
    (anchorKept : anchor ∈ kept) (retainedFromKept : retained ⊆ insert oldRoot kept)
    (fresh : oldRoot ∉ old.tree.leafLabels) (a : old.BushAddress) :
    ∃ b : new.BushAddress, a.bush.leafLabels ⊆ b.bush.leafLabels := by
  have bushClade := bush_is_clade a.found
  have noAnchor : anchor ∉ a.bush.leafLabels := fun h =>
    bushAt_not_kept oldValid a.found _ (List.mem_toFinset.mp h) anchorKept
  have newClade := original.reroot_preserves_clade oldRoot bushClade noAnchor
  rw [← rooted] at newClade
  apply unprotected_clade_in_bush newValid newClade
  apply Finset.disjoint_left.mpr
  intro x inBush keptNew
  rcases Finset.mem_insert.mp (retainedFromKept keptNew) with rfl | inOld
  · exact fresh (PlaneTree.subset_leafOrder_of_mem_clades bushClade inBush)
  · exact bushAt_not_kept oldValid a.found _ (List.mem_toFinset.mp inBush) inOld

/-- In the rerooted tree the original bush has a physical clade on the side
of its attachment split away from the new root. Its protected labels are
exactly the labels on that side of the split. -/
theorem reroot_attachment_away_side {tree : ProtectedTree} {kept : Finset Nat}
    (valid : tree.Valid kept) (unique : tree.tree.leafOrder.Nodup)
    (inside : kept ⊆ tree.tree.leafLabels) {path : AttachmentAddress} {bush cluster : PlaneTree}
    (atCluster : tree.attachmentAt path = some (bush, cluster))
    {spine : List PlaneTree} {anchor oldRoot : Nat}
    (original : tree.tree.HasSpine anchor spine) (anchorKept : anchor ∈ kept)
    (fresh : oldRoot ∉ tree.tree.leafLabels) :
    ∃ C ∈ (PlaneTree.fromSpine oldRoot spine.reverse).clades, bush.leafLabels ⊆ C ∧
      C ∩ insert oldRoot kept =
        if anchor ∈ cluster.leafLabels then insert oldRoot (kept \ cluster.leafLabels) else cluster.leafLabels := by
  by_cases contains : anchor ∈ cluster.leafLabels
  · obtain ⟨E, hE, disjoint, labels⟩ := clade_beside_attachment valid unique atCluster
    have anchorIn : anchor ∈ E ∩ kept := labels.symm ▸ contains
    let C := insert oldRoot (tree.tree.leafLabels \ E)
    have clade : C ∈ (PlaneTree.fromSpine oldRoot spine.reverse).clades :=
      original.reroot_complement_clade unique oldRoot hE (Finset.mem_inter.mp anchorIn).1
    refine ⟨C, clade, ?_, ?_⟩
    · intro a ha
      have bushPresent := List.mem_toFinset.mpr (bush_labels_subset_tree
        (bushAt_of_attachmentAt atCluster) a (List.mem_toFinset.mp ha))
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨bushPresent,
        fun he => Finset.disjoint_left.mp disjoint he ha⟩)
    · rw [ite_eq_left contains]
      ext a
      by_cases eq : a = oldRoot
      · subst a
        simp [C]
      · simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, eq, false_or]
        constructor
        · rintro ⟨⟨_, missing⟩, keptA⟩
          exact ⟨keptA, fun hc => missing (Finset.mem_inter.mp (labels.symm ▸ hc)).1⟩
        · rintro ⟨keptA, missing⟩
          exact ⟨⟨inside keptA, fun hE => missing (labels ▸ Finset.mem_inter.mpr ⟨hE, keptA⟩)⟩, keptA⟩
  · obtain ⟨C, hC, includes, labels⟩ := clade_covering_attachment valid atCluster
    have noAnchor : anchor ∉ C := fun h => contains (labels ▸ Finset.mem_inter.mpr ⟨h, anchorKept⟩)
    refine ⟨C, original.reroot_preserves_clade oldRoot hC noAnchor, includes, ?_⟩
    rw [ite_eq_right contains, ← labels]
    ext a
    have freshToC : oldRoot ∉ C := fun h => fresh (PlaneTree.subset_leafOrder_of_mem_clades hC h)
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨ha, haK⟩ => ⟨ha, haK.resolve_left (fun eq => freshToC (eq ▸ ha))⟩,
      fun ⟨ha, haK⟩ => ⟨ha, Or.inr haK⟩⟩

end ProtectedTree

namespace ProtectedPair

/-- Moving the cut to a protected leaf, and optionally protecting fewer
leaves, preserves all old bush incidences and contains each old bush intact. -/
noncomputable def graph_reroot {T : Tanglegram} {kept retained : Finset Nat} {anchor oldRoot : Nat}
    (pair : ProtectedPair T kept) (move : T.RootChange anchor oldRoot)
    (reduced : ProtectedPair move.result retained)
    (anchorKept : anchor ∈ kept) (retainedFromKept : retained ⊆ insert oldRoot kept) :
    PhysicalProjection pair reduced := by
  let labelMap (x : Unprotected T kept) : Unprotected move.result retained := by
    refine ⟨x.val, ?_, ?_⟩
    · rw [move.result_labels]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun eq => x.property.2 (eq ▸ anchorKept), x.property.1⟩)
    · intro h
      rcases Finset.mem_insert.mp (retainedFromKept h) with eq | hold
      · exact move.fresh (eq ▸ x.property.1)
      · exact x.property.2 hold
  apply PhysicalProjection.of_containments pair reduced labelMap (fun _ => rfl)
  · apply ProtectedTree.exists_rerooted_bush pair.left_spec.2 reduced.left_spec.2
      (pair.left_spec.1.symm ▸ move.leftSpine) reduced.left_spec.1 anchorKept retainedFromKept
    rw [pair.left_spec.1]
    exact move.fresh
  · apply ProtectedTree.exists_rerooted_bush pair.right_spec.2 reduced.right_spec.2
      (pair.right_spec.1.symm ▸ move.rightSpine) reduced.right_spec.1 anchorKept retainedFromKept
    rw [pair.right_spec.1, PlaneTree.leafLabels, ← T.sameLabels]
    exact move.fresh

end ProtectedPair
end Tanglegrams
