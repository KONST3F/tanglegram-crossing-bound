import Mathlib.Combinatorics.SimpleGraph.Paths
import Tanglegrams.BushGraphOfTrees

namespace Tanglegrams

namespace ProtectedTree

theorem exists_cluster_of_bushAt {tree : ProtectedTree} {path : AttachmentAddress} {bush : PlaneTree}
    (found : tree.bushAt path = some bush) : ∃ cluster, tree.attachmentAt path = some (bush, cluster) := by
  induction tree generalizing path with
  | leaf a => cases path <;> simp [bushAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [bushAt] at found
      | cons direction tail => cases direction <;> first | exact ihl found | exact ihr found
  | attach before stored main ih =>
      cases path with
      | nil =>
          have eq : stored = bush := Option.some.inj found
          subst bush
          exact ⟨main.skeleton, rfl⟩
      | cons direction tail =>
          cases direction
          · exact ih found
          · simp [bushAt] at found

end ProtectedTree

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

abbrev BushVertex := Sum pair.left.BushAddress pair.right.BushAddress

def Matches (v w : pair.BushVertex) (x : Unprotected T kept) : Prop :=
  (v = .inl (pair.graph.left x) ∧ w = .inr (pair.graph.right x)) ∨
  (w = .inl (pair.graph.left x) ∧ v = .inr (pair.graph.right x))

def sideOf : pair.BushVertex → DepthAxis
  | .inl _ => .left
  | .inr _ => .right

def treeOf : pair.BushVertex → ProtectedTree
  | .inl _ => pair.left
  | .inr _ => pair.right

def addressOf : pair.BushVertex → AttachmentAddress
  | .inl a => a.val
  | .inr a => a.val

noncomputable def bushOf : pair.BushVertex → PlaneTree
  | .inl a => a.bush
  | .inr a => a.bush

theorem vertex_bushAt (v : pair.BushVertex) :
    (pair.treeOf v).bushAt (pair.addressOf v) = some (pair.bushOf v) := by
  cases v with
  | inl a => exact a.found
  | inr a => exact a.found

noncomputable def clusterOf (v : pair.BushVertex) : PlaneTree :=
  Classical.choose (ProtectedTree.exists_cluster_of_bushAt (pair.vertex_bushAt v))

theorem vertex_attachment (v : pair.BushVertex) :
    (pair.treeOf v).attachmentAt (pair.addressOf v) = some (pair.bushOf v, pair.clusterOf v) :=
  Classical.choose_spec (ProtectedTree.exists_cluster_of_bushAt (pair.vertex_bushAt v))

theorem boundaryCluster (v : pair.BushVertex) (branches : AttachmentAddress → Bool)
    {bounds : Nat × Nat} (h : (pair.treeOf v).gapBounds branches (pair.addressOf v) = some bounds) :
    ProtectedTree.ClusterAtBounds ((pair.treeOf v).protectedOrder branches) (pair.clusterOf v) bounds :=
  ProtectedTree.cluster_at_gap_bounds (pair.vertex_attachment v) branches h

theorem cluster_eq_of_same_bounds {v w : pair.BushVertex} {bounds : Nat × Nat}
    (firstBits secondBits : AttachmentAddress → Bool)
    (same : (pair.treeOf v).protectedOrder firstBits = (pair.treeOf w).protectedOrder secondBits)
    (first : (pair.treeOf v).gapBounds firstBits (pair.addressOf v) = some bounds)
    (second : (pair.treeOf w).gapBounds secondBits (pair.addressOf w) = some bounds) :
    (pair.clusterOf v).leafOrder.toFinset = (pair.clusterOf w).leafOrder.toFinset := by
  have slice1 := (pair.boundaryCluster v firstBits first).cluster_is_slice
  have slice2 := (pair.boundaryCluster w secondBits second).cluster_is_slice
  rw [same] at slice1
  ext a
  simpa only [List.mem_toFinset] using (slice1.symm.trans slice2).mem_iff (a := a)

private theorem skeleton_labels_of_protect {tree : PlaneTree} {annotated : ProtectedTree}
    (result : tree.protect kept = some annotated) (subset : kept ⊆ tree.leafOrder.toFinset) :
    annotated.skeleton.leafOrder.toFinset = kept := by
  have specs := tree.protect_spec kept
  rw [result] at specs
  have pruning := specs.2.1
  have order := tree.leafOrder_prune kept
  rw [pruning] at order
  change annotated.skeleton.leafOrder = tree.leafOrder.filter (fun a => decide (a ∈ kept)) at order
  ext a
  simp only [order, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (subset h), h⟩⟩

theorem skeleton_labels (v : pair.BushVertex) (subset : kept ⊆ T.labels) :
    (pair.treeOf v).skeleton.leafOrder.toFinset = kept := by
  cases v with
  | inl a => exact skeleton_labels_of_protect pair.leftProtect subset
  | inr a =>
      apply skeleton_labels_of_protect pair.rightProtect
      intro x hx
      exact T.sameLabels ▸ subset hx

theorem vertex_unique (v : pair.BushVertex) : (pair.treeOf v).tree.leafOrder.Nodup := by
  cases v with
  | inl a => simpa only [treeOf, pair.left_spec.1] using T.leftNodup
  | inr a => simpa only [treeOf, pair.right_spec.1] using T.rightNodup

theorem Matches.other_side {v w : pair.BushVertex} {x : Unprotected T kept}
    (h : pair.Matches v w x) : pair.sideOf w = (pair.sideOf v).other := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem Matches.first_mem {v w : pair.BushVertex} {x : Unprotected T kept}
    (h : pair.Matches v w x) : x.val ∈ (pair.bushOf v).leafOrder := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pair.graph_left_mem x
  · exact pair.graph_right_mem x

theorem Matches.second_mem {v w : pair.BushVertex} {x : Unprotected T kept}
    (h : pair.Matches v w x) : x.val ∈ (pair.bushOf w).leafOrder := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pair.graph_right_mem x
  · exact pair.graph_left_mem x

private theorem Matches.endpoints {v w v' w' : pair.BushVertex} {x : Unprotected T kept}
    (first : pair.Matches v w x) (second : pair.Matches v' w' x) :
    (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') := by
  rcases first with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases second with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private def pathDepth (z : Nat) (v : pair.BushVertex) (label : Nat) : Nat :=
  (pair.treeOf v).tree.depthFrom z label

private theorem pathDepth_eq_coord (z : Nat) (v : pair.BushVertex) (label : Nat) :
    pair.pathDepth z v label = (pair.sideOf v).coord (T.left.depthFrom z label, T.right.depthFrom z label) := by
  cases v with
  | inl a => exact congrArg (fun tree : PlaneTree => tree.depthFrom z label) pair.left_spec.1
  | inr a => exact congrArg (fun tree : PlaneTree => tree.depthFrom z label) pair.right_spec.1

private theorem pathDepth_at_cluster {z x : Nat} {v : pair.BushVertex}
    (hz : z ∈ (pair.clusterOf v).leafOrder) (hx : x ∈ (pair.bushOf v).leafOrder) :
    pair.pathDepth z v x = (pair.addressOf v).length :=
  ProtectedTree.depthFrom_attachment (pair.vertex_attachment v) (pair.vertex_unique v) hx hz

private theorem vertices_eq_of_depth {v w : pair.BushVertex} {z : Nat}
    (same : pair.sideOf v = pair.sideOf w)
    (zFirst : z ∈ (pair.clusterOf v).leafOrder) (zSecond : z ∈ (pair.clusterOf w).leafOrder)
    (equal : (pair.addressOf v).length = (pair.addressOf w).length) : v = w := by
  cases v with
  | inl a =>
      cases w with
      | inl b =>
          apply congrArg Sum.inl
          apply Subtype.ext
          exact ProtectedTree.attachment_address_eq_of_same_depth (pair.vertex_attachment (.inl a))
            (pair.vertex_attachment (.inl b)) (pair.vertex_unique (.inl a)) zFirst zSecond equal
      | inr b => contradiction
  | inr a =>
      cases w with
      | inl b => contradiction
      | inr b =>
          apply congrArg Sum.inr
          apply Subtype.ext
          exact ProtectedTree.attachment_address_eq_of_same_depth (pair.vertex_attachment (.inr a))
            (pair.vertex_attachment (.inr b)) (pair.vertex_unique (.inr a)) zFirst zSecond equal

private theorem tree_eq_of_side {v w : pair.BushVertex} (same : pair.sideOf v = pair.sideOf w) :
    pair.treeOf v = pair.treeOf w := by
  cases v <;> cases w <;> first | rfl | contradiction

private theorem full_vs_endpoint (keptSubset : kept ⊆ T.labels) {endVertex inside : pair.BushVertex}
    (same : pair.sideOf endVertex = pair.sideOf inside)
    (full : (pair.clusterOf inside).leafOrder.toFinset = kept)
    (different : (pair.clusterOf endVertex).leafOrder.toFinset ≠ kept)
    {z x : Nat} (hz : z ∈ kept) (hx : x ∈ (pair.bushOf endVertex).leafOrder) :
    (pair.addressOf inside).length < pair.pathDepth z endVertex x := by
  have old := pair.vertex_attachment endVertex
  have treeEqual := pair.tree_eq_of_side same
  have subset : (pair.clusterOf endVertex).leafOrder.toFinset ⊆ kept := by
    intro a ha
    have actual := ProtectedTree.cluster_label_mem_skeleton old (List.mem_toFinset.mp ha)
    exact pair.skeleton_labels endVertex keptSubset ▸ List.mem_toFinset.mpr actual
  have missing : ∃ a ∈ kept, a ∉ (pair.clusterOf endVertex).leafOrder.toFinset := by
    by_contra! no
    exact different (Finset.Subset.antisymm subset no)
  rw [treeEqual] at old
  change (pair.addressOf inside).length < (pair.treeOf endVertex).tree.depthFrom z x
  rw [treeEqual]
  apply ProtectedTree.depth_other_gt_full_attachment (pair.vertex_attachment inside) old
    (pair.vertex_unique inside) (List.mem_toFinset.mp (full.symm ▸ hz)) hx
  · intro a ha
    exact List.mem_toFinset.mp (full.symm ▸ pair.skeleton_labels inside keptSubset ▸ List.mem_toFinset.mpr ha)
  · obtain ⟨a, ha, absent⟩ := missing
    exact ⟨a, List.mem_toFinset.mp ((pair.skeleton_labels inside keptSubset).symm ▸ ha),
      fun mem => absent (List.mem_toFinset.mpr mem)⟩

private theorem exists_plane_leaf (tree : PlaneTree) : ∃ a, a ∈ tree.leafOrder := by
  induction tree with
  | leaf a => exact ⟨a, by simp [PlaneTree.leafOrder]⟩
  | fork left right ih _ =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨a, by simp [PlaneTree.leafOrder, ha]⟩

private theorem singleton_vs_endpoint {endVertex inside : pair.BushVertex}
    (same : pair.sideOf endVertex = pair.sideOf inside)
    {z x : Nat} (single : (pair.clusterOf inside).leafOrder.toFinset = {z})
    (different : (pair.clusterOf endVertex).leafOrder.toFinset ≠ {z})
    (hx : x ∈ (pair.bushOf endVertex).leafOrder) :
    pair.pathDepth z endVertex x < (pair.addressOf inside).length := by
  have old := pair.vertex_attachment endVertex
  have treeEqual := pair.tree_eq_of_side same
  have other : ∃ a ∈ (pair.clusterOf endVertex).leafOrder, a ≠ z := by
    by_contra! no
    apply different
    ext a
    simp only [List.mem_toFinset, Finset.mem_singleton]
    refine ⟨no a, ?_⟩
    rintro rfl
    obtain ⟨b, hb⟩ := exists_plane_leaf (pair.clusterOf endVertex)
    exact no b hb ▸ hb
  rw [treeEqual] at old
  change (pair.treeOf endVertex).tree.depthFrom z x < (pair.addressOf inside).length
  rw [treeEqual]
  apply ProtectedTree.depth_other_lt_singleton_attachment (pair.vertex_attachment inside) old
    (pair.vertex_unique inside) (List.mem_toFinset.mp (single.symm ▸ Finset.mem_singleton_self z)) hx
  · intro a ha
    exact Finset.mem_singleton.mp (single ▸ List.mem_toFinset.mpr ha)
  · exact other

/-- A simple bush path with at least three edges cannot have the same extreme cluster at all
of its interior vertices and a different cluster at each endpoint. Each edge must be a real
matched label. The vertex embedding allows a walk in a connected component or other subgraph. -/
theorem no_long_extreme_path {V : Type*} (G : SimpleGraph V)
    (embed : V → pair.BushVertex) (embedInject : Function.Injective embed)
    (edgeMatching : ∀ {a b : V}, G.Adj a b → ∃ x : Unprotected T kept, pair.Matches (embed a) (embed b) x)
    {u v : V} (p : G.Walk u v) (simple : p.IsPath) (long : 3 ≤ p.length)
    (keptSubset : kept ⊆ T.labels) (z : Nat) (zPresent : z ∈ T.labels) (clean : z ∉ T.dirtyLabels)
    (C : Finset Nat) (zInC : z ∈ C) (extreme : C = kept ∨ C = {z})
    (interior : ∀ i, 0 < i → i < p.length → (pair.clusterOf (embed (p.getVert i))).leafOrder.toFinset = C)
    (leftDifferent : (pair.clusterOf (embed u)).leafOrder.toFinset ≠ C)
    (rightDifferent : (pair.clusterOf (embed v)).leafOrder.toFinset ≠ C) : False := by
  classical
  let vertex i := embed (p.getVert i)
  have vertexInject {i j : Nat} (hi : i ≤ p.length) (hj : j ≤ p.length)
      (eq : vertex i = vertex j) : i = j := by
    have equal := embedInject eq
    rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at equal
    exact simple.support_nodup.getElem_inj_iff.mp equal
  have witness (i : Nat) (hi : i < p.length) :
      ∃ x : Unprotected T kept, pair.Matches (vertex i) (vertex (i + 1)) x :=
    edgeMatching (p.adj_getVert_succ hi)
  let edge (i : Nat) : Unprotected T kept :=
    if hi : i < p.length then Classical.choose (witness i hi) else Classical.choose (witness 0 (by omega))
  have adjacent (i : Nat) (hi : i < p.length) : pair.Matches (vertex i) (vertex (i + 1)) (edge i) := by
    simpa only [edge, dite_eq_left hi] using (Classical.choose_spec (witness i hi))
  have edgeInject {i j : Nat} (hi : i < p.length) (hj : j < p.length)
      (eq : (edge i).val = (edge j).val) : i = j := by
    have second : pair.Matches (vertex j) (vertex (j + 1)) (edge i) :=
      (Subtype.ext eq : edge i = edge j).symm ▸ adjacent j hj
    rcases Matches.endpoints pair (adjacent i hi) second with ⟨h, _⟩ | ⟨h, h'⟩
    · exact vertexInject (by omega) (by omega) h
    · have cross₁ := vertexInject (by omega) (by omega) h
      have cross₂ := vertexInject (by omega) (by omega) h'
      omega
  have interiorAnchor {i : Nat} (positive : 0 < i) (inside : i < p.length) :
      z ∈ (pair.clusterOf (vertex i)).leafOrder :=
    List.mem_toFinset.mp ((interior i positive inside).symm ▸ zInC)
  have anchorKept : z ∈ kept := by
    have mem := ProtectedTree.cluster_label_mem_skeleton
      (pair.vertex_attachment (vertex 1)) (interiorAnchor (by omega) (by omega))
    exact pair.skeleton_labels (vertex 1) keptSubset ▸ List.mem_toFinset.mpr mem
  let station (i : Nat) : Nat :=
    if i = 0 then pair.pathDepth z (vertex i) (edge 0).val else
    if i = p.length then pair.pathDepth z (vertex i) (edge (p.length - 1)).val else
    (pair.addressOf (vertex i)).length
  let points (i : Nat) : DepthPoint := (T.left.depthFrom z (edge i).val, T.right.depthFrom z (edge i).val)
  have stepSide {i : Nat} (inside : i < p.length) :
      pair.sideOf (vertex (i + 1)) = (pair.sideOf (vertex i)).other :=
    (adjacent i inside).other_side
  have sameSide {i : Nat} (inside : i + 1 < p.length) :
      pair.sideOf (vertex (i + 2)) = pair.sideOf (vertex i) := by
    have h := stepSide inside
    rw [stepSide (by omega : i < p.length), DepthAxis.other_other] at h
    exact h
  have leftCluster : (pair.clusterOf (vertex 0)).leafOrder.toFinset ≠ C := by
    simpa [vertex] using leftDifferent
  have rightCluster : (pair.clusterOf (vertex p.length)).leafOrder.toFinset ≠ C := by
    simpa [vertex] using rightDifferent
  have steps : p.length - 1 + 1 = p.length := by omega
  have firstAndLast :
      (station 0 > station 2 ∧ station p.length > station (p.length - 2)) ∨
      (station 0 < station 2 ∧ station p.length < station (p.length - 2)) := by
    have sameLeft := (sameSide (i := 0) (by omega)).symm
    have sameRight := sameSide (i := p.length - 2) (by omega)
    rw [show p.length - 2 + 2 = p.length by omega] at sameRight
    have lastMem : (edge (p.length - 1)).val ∈ (pair.bushOf (vertex p.length)).leafOrder := by
      simpa only [steps] using (adjacent (p.length - 1) (by omega)).second_mem
    rcases extreme with full | single
    · left
      have hleft := pair.full_vs_endpoint keptSubset sameLeft ((interior 2 (by omega) (by omega)).trans full)
        (fun h => leftCluster (h.trans full.symm)) (full ▸ zInC) (adjacent 0 (by omega)).first_mem
      have hright := pair.full_vs_endpoint keptSubset sameRight
        ((interior (p.length - 2) (by omega) (by omega)).trans full)
        (fun h => rightCluster (h.trans full.symm)) (full ▸ zInC) lastMem
      exact ⟨by simpa [station, show 2 ≠ p.length by omega] using hleft,
        by simpa [station, show p.length ≠ 0 by omega, show p.length - 2 ≠ 0 by omega,
          show p.length - 2 ≠ p.length by omega] using hright⟩
    · right
      have hleft := pair.singleton_vs_endpoint sameLeft ((interior 2 (by omega) (by omega)).trans single)
        (fun h => leftCluster (h.trans single.symm)) (adjacent 0 (by omega)).first_mem
      have hright := pair.singleton_vs_endpoint sameRight
        ((interior (p.length - 2) (by omega) (by omega)).trans single)
        (fun h => rightCluster (h.trans single.symm)) lastMem
      exact ⟨by simpa [station, show 2 ≠ p.length by omega] using hleft,
        by simpa [station, show p.length ≠ 0 by omega, show p.length - 2 ≠ 0 by omega,
          show p.length - 2 ≠ p.length by omega] using hright⟩
  let route : DepthRoute (p.length - 1) := {
    points := points
    sides := fun i => pair.sideOf (vertex i)
    stations := station
    alternates := fun i hi => stepSide (by omega)
    starts := by
      intro i hi
      rw [← pair.pathDepth_eq_coord]
      by_cases start : i = 0
      · subst i
        simp [station]
      · simpa [station, start, show i ≠ p.length by omega] using
          pair.pathDepth_at_cluster (interiorAnchor (by omega) (by omega)) (adjacent i (by omega)).first_mem
    ends := by
      intro i hi
      rw [← pair.pathDepth_eq_coord]
      by_cases finish : i + 1 = p.length
      · have idx : i = p.length - 1 := by omega
        simp [station, steps, show p.length ≠ 0 by omega, idx]
      · simpa [station, finish] using
          pair.pathDepth_at_cluster (interiorAnchor (by omega) (by omega)) (adjacent i (by omega)).second_mem
    changes := by
      intro i hi equal
      by_cases start : i = 0
      · subst i
        change station 0 = station 2 at equal
        rcases firstAndLast with h | h <;> omega
      by_cases finish : i + 2 = p.length
      · have idx : i = p.length - 2 := by omega
        rw [finish, idx] at equal
        rcases firstAndLast with h | h <;> omega
      · have equalDepth : (pair.addressOf (vertex i)).length = (pair.addressOf (vertex (i + 2))).length := by
          simpa [station, start, finish, show i ≠ p.length by omega] using equal
        have same := pair.vertices_eq_of_depth (sameSide (by omega)).symm
          (interiorAnchor (by omega) (by omega)) (interiorAnchor (by omega) (by omega)) equalDepth
        have impossible := vertexInject (by omega) (by omega) same
        omega
    compatible := by
      intro i hi
      have h := T.quartetCompatible_of_clean z (fun j => (edge (i + j.val)).val) zPresent
        (fun j => (edge (i + j.val)).property.1)
        (fun j same => (edge (i + j.val)).property.2 (same.symm ▸ anchorKept))
        (by
          intro a b equal
          have insideA := a.isLt
          have insideB := b.isLt
          have same := edgeInject (i := i + a.val) (j := i + b.val) (by omega) (by omega) equal
          exact Fin.ext (by omega)) clean
      exact h
  }
  have sign := route.end_directions_agree (by omega)
  change station 0 < station 2 ↔ station (p.length - 1 - 1) < station (p.length - 1 + 1) at sign
  rw [show p.length - 1 - 1 = p.length - 2 by omega, steps] at sign
  rcases firstAndLast with ⟨a, b⟩ | ⟨a, b⟩
  · have contra := sign.mpr b
    omega
  · have contra := sign.mp a
    omega

end ProtectedPair
end Tanglegrams
