import Tanglegrams.IrreducibleDepth
import Tanglegrams.RenderFromGaps
import Tanglegrams.SplitAssembly

namespace Tanglegrams

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

/-- The full cluster is attached on the stem, and the two singleton clusters are attached
on the paths to their leaves. Track numbers name the gaps opposite these three paths. -/
noncomputable def trackClass (c d : Nat) (v : pair.BushVertex) : Fin 3 :=
  if (pair.clusterOf v).leafOrder.toFinset = {c, d} then 0 else
  if (pair.clusterOf v).leafOrder.toFinset = {c} then 1 else 2

def onTrack (c d : Nat) (v : pair.BushVertex) (track : Fin 3) : Prop :=
  pair.trackClass c d v = track

def trackAllowed (c d : Nat) (v : pair.BushVertex) (gap : Fin 3) : Prop :=
  gap ≠ pair.trackClass c d v

theorem track_excludes (c d : Nat) (v : pair.BushVertex) (track gap : Fin 3)
    (on : pair.onTrack c d v track) (allowed : pair.trackAllowed c d v gap) : gap ≠ track :=
  fun eq => allowed (eq.trans on.symm)

private theorem pair_ne_singleton_left {c d : Nat} (different : c ≠ d) :
    ({c, d} : Finset Nat) ≠ {c} := by
  intro equal
  have present : d ∈ ({c, d} : Finset Nat) := by simp
  rw [equal] at present
  exact different (Finset.mem_singleton.mp present).symm

private theorem pair_ne_singleton_right {c d : Nat} (different : c ≠ d) :
    ({c, d} : Finset Nat) ≠ {d} := by
  intro equal
  have present : c ∈ ({c, d} : Finset Nat) := by simp
  rw [equal] at present
  exact different (Finset.mem_singleton.mp present)

private theorem singleton_ne_singleton {c d : Nat} (different : c ≠ d) :
    ({d} : Finset Nat) ≠ {c} := by
  intro equality
  exact different (Finset.singleton_injective equality).symm

theorem onTrack_full {c d : Nat} {v : pair.BushVertex}
    (labels : (pair.clusterOf v).leafOrder.toFinset = {c, d}) : pair.onTrack c d v 0 := by
  simp [onTrack, trackClass, labels]

theorem onTrack_c {c d : Nat} (different : c ≠ d) {v : pair.BushVertex}
    (labels : (pair.clusterOf v).leafOrder.toFinset = {c}) : pair.onTrack c d v 1 := by
  simp [onTrack, trackClass, labels, (pair_ne_singleton_left different).symm]

theorem onTrack_d {c d : Nat} (different : c ≠ d) {v : pair.BushVertex}
    (labels : (pair.clusterOf v).leafOrder.toFinset = {d}) : pair.onTrack c d v 2 := by
  simp [onTrack, trackClass, labels, (pair_ne_singleton_right different).symm,
    singleton_ne_singleton different]

/-- Normalize a gap measured in the order `[c,d]` (or its reversal) to the track it is
opposite. The middle gap has index 0; the two outer gaps exchange indices under reversal. -/
def normalizeGap (reverse : Bool) (gap : Nat) : Fin 3 :=
  if gap = 1 then 0 else
  if gap = 0 then (if reverse then 1 else 2) else (if reverse then 2 else 1)

private theorem leaf_count_pos (tree : PlaneTree) : 0 < tree.leafOrder.length := by
  induction tree with
  | leaf a => simp [PlaneTree.leafOrder]
  | fork left right lh rh => simp only [PlaneTree.leafOrder, List.length_append]; omega

private theorem bounds_of_length_two {order : List Nat} {cluster : PlaneTree} {bounds : Nat × Nat}
    (placement : ProtectedTree.ClusterAtBounds order cluster bounds) (two : order.length = 2) :
    bounds = (0, 2) ∨ bounds = (0, 1) ∨ bounds = (1, 2) := by
  obtain ⟨pre, middle, post, orderEq, perm, rfl⟩ := placement
  have positive : 0 < middle.length := by rw [perm.length_eq]; exact leaf_count_pos cluster
  have total : pre.length + middle.length + post.length = 2 := by
    rw [orderEq] at two
    simpa [List.length_append, Nat.add_assoc] using two
  by_cases preZero : pre.length = 0
  · by_cases middleOne : middle.length = 1
    · exact Or.inr (Or.inl (by simp [preZero, middleOne]))
    · have middleTwo : middle.length = 2 := by omega
      exact Or.inl (by simp [preZero, middleTwo])
  · have preOne : pre.length = 1 := by omega
    have middleOne : middle.length = 1 := by omega
    exact Or.inr (Or.inr (by simp [preOne, middleOne]))

private theorem labels_eq_slice {order : List Nat} {cluster : PlaneTree} {bounds : Nat × Nat}
    (placement : ProtectedTree.ClusterAtBounds order cluster bounds) :
    cluster.leafOrder.toFinset = ((order.drop bounds.1).take (bounds.2 - bounds.1)).toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (placement.cluster_is_slice.mem_iff (a := a)).symm

private theorem normalizedBoundary {c d : Nat} (different : c ≠ d) (v : pair.BushVertex)
    (bits : AttachmentAddress → Bool) (reverse : Bool) {bounds : Nat × Nat} {g : Nat}
    (order : (pair.treeOf v).protectedOrder bits = if reverse then [d, c] else [c, d])
    (boundsAt : (pair.treeOf v).gapBounds bits (pair.addressOf v) = some bounds)
    (actual : g = bounds.1 ∨ g = bounds.2) : pair.trackAllowed c d v (normalizeGap reverse g) := by
  have placed := pair.boundaryCluster v bits boundsAt
  rw [order] at placed
  cases reverse
  · change ProtectedTree.ClusterAtBounds [c, d] (pair.clusterOf v) bounds at placed
    rcases bounds_of_length_two placed rfl with rfl | rfl | rfl
    · have labels : (pair.clusterOf v).leafOrder.toFinset = {c, d} := by simpa using labels_eq_slice placed
      have track : pair.trackClass c d v = 0 := pair.onTrack_full labels
      rcases actual with rfl | rfl <;> simp [trackAllowed, track, normalizeGap]
    · have labels : (pair.clusterOf v).leafOrder.toFinset = {c} := by simpa using labels_eq_slice placed
      have track : pair.trackClass c d v = 1 := pair.onTrack_c different labels
      rcases actual with rfl | rfl <;> simp [trackAllowed, track, normalizeGap]
    · have labels : (pair.clusterOf v).leafOrder.toFinset = {d} := by simpa using labels_eq_slice placed
      have track : pair.trackClass c d v = 2 := pair.onTrack_d different labels
      rcases actual with rfl | rfl <;> simp [trackAllowed, track, normalizeGap]
  · change ProtectedTree.ClusterAtBounds [d, c] (pair.clusterOf v) bounds at placed
    rcases bounds_of_length_two placed rfl with rfl | rfl | rfl
    · have reversedLabels : (pair.clusterOf v).leafOrder.toFinset = {d, c} := by
        simpa using labels_eq_slice placed
      have labels : (pair.clusterOf v).leafOrder.toFinset = {c, d} :=
        reversedLabels.trans (Finset.pair_comm d c)
      have track : pair.trackClass c d v = 0 := pair.onTrack_full labels
      rcases actual with rfl | rfl <;> simp [trackAllowed, track, normalizeGap]
    · have labels : (pair.clusterOf v).leafOrder.toFinset = {d} := by simpa using labels_eq_slice placed
      have track : pair.trackClass c d v = 2 := pair.onTrack_d different labels
      rcases actual with rfl | rfl <;> simp [trackAllowed, track, normalizeGap]
    · have labels : (pair.clusterOf v).leafOrder.toFinset = {c} := by simpa using labels_eq_slice placed
      have track : pair.trackClass c d v = 1 := pair.onTrack_c different labels
      rcases actual with rfl | rfl <;> simp [trackAllowed, track, normalizeGap]

/-- Every chosen order of two distinct protected labels is one of the two opposite readings. -/
theorem protected_order_two (inside : kept ⊆ T.labels) {c d : Nat} (different : c ≠ d)
    (labels : kept = {c, d}) (bl : AttachmentAddress → Bool) :
    pair.left.protectedOrder bl = [c, d] ∨ pair.left.protectedOrder bl = [d, c] := by
  let whole := pair.left.render bl (fun _ => false)
  have plane : whole ∈ T.left.frontiers :=
    pair.left_spec.1 ▸ pair.left.render_mem_frontiers bl (fun _ => false)
  have perm := PlaneTree.mem_frontiers_perm plane
  have filtered : (whole.filter (fun a => decide (a ∈ kept))) = pair.left.protectedOrder bl :=
    pair.left.render_filter pair.left_spec.2 bl (fun _ => false)
  have unique : (pair.left.protectedOrder bl).Nodup :=
    filtered ▸ (perm.nodup_iff.mpr T.leftNodup).filter _
  have labelSet : (pair.left.protectedOrder bl).toFinset = {c, d} := by
    rw [← filtered, ← labels]
    ext a
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨perm.mem_iff.mpr (List.mem_toFinset.mp (inside h)), h⟩⟩
  have size : (pair.left.protectedOrder bl).length = 2 := by
    rw [← List.toFinset_card_of_nodup unique, labelSet]
    simp [different]
  obtain ⟨a, b, order⟩ : ∃ a b, pair.left.protectedOrder bl = [a, b] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two _ size⟩
  rw [order] at unique labelSet
  have aSet : a ∈ ({c, d} : Finset Nat) := labelSet ▸ (by simp : a ∈ [a, b].toFinset)
  have bSet : b ∈ ({c, d} : Finset Nat) := labelSet ▸ (by simp : b ∈ [a, b].toFinset)
  have unequal : a ≠ b := by simpa using unique
  simp only [Finset.mem_insert, Finset.mem_singleton] at aSet bSet
  rcases aSet with ha | ha <;> rcases bSet with hb | hb
  · exact (unequal (ha.trans hb.symm)).elim
  · exact Or.inl (by simpa [ha, hb] using order)
  · exact Or.inr (by simpa [ha, hb] using order)
  · exact (unequal (ha.trans hb.symm)).elim

/-- Realizable gap assignments for two protected leaves induce the three-track assignment
used by the split-tree contradiction. The conclusion is independent of the chosen reading. -/
theorem track_admits_from_common_order (inside : kept ⊆ T.labels) {c d : Nat} (different : c ≠ d)
    (labels : kept = {c, d}) (bl br : AttachmentAddress → Bool)
    (common : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (assigned : pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br)) :
    pair.graph.AdmitsAssignment (pair.trackAllowed c d) := by
  obtain ⟨reverse, pointed⟩ : ∃ reverse : Bool,
      pair.left.protectedOrder bl = if reverse then [d, c] else [c, d] := by
    rcases pair.protected_order_two inside different labels bl with forward | backward
    · exact ⟨false, forward⟩
    · exact ⟨true, backward⟩
  obtain ⟨gap, permitted, agreement⟩ := assigned
  refine ⟨fun v => normalizeGap reverse (gap v), ?_, fun x => congrArg (normalizeGap reverse) (agreement x)⟩
  intro v
  cases v with
  | inl a =>
      obtain ⟨bounds, hb, ha⟩ := permitted (.inl a)
      exact pair.normalizedBoundary different (.inl a) bl reverse pointed hb ha
  | inr b =>
      obtain ⟨bounds, hb, ha⟩ := permitted (.inr b)
      exact pair.normalizedBoundary different (.inr b) br reverse (common.symm.trans pointed) hb ha

/-- No component with a valid gap assignment reaches the stem and both leaf paths. -/
theorem not_linked_three_clusters {c d : Nat} (different : c ≠ d) {stem atC atD : pair.BushVertex}
    (admitted : pair.graph.AdmitsAssignment (pair.trackAllowed c d))
    (firstLinked : pair.graph.Linked stem atC) (secondLinked : pair.graph.Linked stem atD)
    (onStem : (pair.clusterOf stem).leafOrder.toFinset = {c, d})
    (onC : (pair.clusterOf atC).leafOrder.toFinset = {c})
    (onD : (pair.clusterOf atD).leafOrder.toFinset = {d}) : False :=
  SplitAssembly.not_linked_on_three_tracks (pair.trackAllowed c d) (pair.onTrack c d)
    (pair.track_excludes c d) admitted firstLinked secondLinked
    (pair.onTrack_full onStem) (pair.onTrack_c different onC) (pair.onTrack_d different onD)

end ProtectedPair
end Tanglegrams
