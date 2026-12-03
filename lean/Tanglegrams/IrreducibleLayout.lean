import Tanglegrams.BushPaths
import Tanglegrams.IrreducibleDepth
import Tanglegrams.SplitTree

namespace Tanglegrams

namespace ProtectedTree

theorem cluster_mem_skeleton_clades {tree : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : tree.attachmentAt path = some (bush, cluster)) :
    cluster.leafOrder.toFinset ∈ tree.skeleton.clades := by
  induction tree generalizing path with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right hl hr =>
    cases path with
    | nil => simp [attachmentAt] at found
    | cons side tail =>
      cases side
      · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (hl found)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (hr found)))
  | attach before stored main ih =>
    cases path with
    | nil =>
      have eq : main.skeleton = cluster := (congrArg Prod.snd (Option.some.inj found))
      rw [← eq]
      exact main.skeleton.leafOrder_mem_clades
    | cons side tail =>
      cases side
      · exact ih found
      · simp [attachmentAt] at found

end ProtectedTree

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

private theorem skeleton_data {tree : PlaneTree} {marked : ProtectedTree}
    (unique : tree.leafOrder.Nodup) (sub : kept ⊆ tree.leafOrder.toFinset)
    (marking : tree.protect kept = some marked) :
    tree.restrictedFrontiers kept = marked.skeleton.frontiers ∧
      marked.skeleton.leafOrder.Nodup ∧ marked.skeleton.leafOrder.toFinset = kept := by
  have specs := tree.protect_spec kept
  rw [marking] at specs
  have pruning := specs.2.1
  have order := tree.leafOrder_prune kept
  rw [pruning] at order
  change marked.skeleton.leafOrder = tree.leafOrder.filter (fun a => decide (a ∈ kept)) at order
  refine ⟨?_, ?_, ?_⟩
  · rw [tree.restrictedFrontiers_eq_prune, pruning]
    rfl
  · rw [order]
    exact unique.filter _
  · ext a
    simp only [order, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (sub h), h⟩⟩

/-- Restriction to the protected part as a tanglegram in its own right. -/
def skeletonPair (inside : kept ⊆ T.labels) : Tanglegram where
  left := pair.left.skeleton
  right := pair.right.skeleton
  leftNodup := (skeleton_data T.leftNodup inside pair.leftProtect).2.1
  rightNodup := (skeleton_data T.rightNodup (fun _ hx => T.sameLabels ▸ inside hx) pair.rightProtect).2.1
  sameLabels := (skeleton_data T.leftNodup inside pair.leftProtect).2.2.trans
    (skeleton_data T.rightNodup (fun _ hx => T.sameLabels ▸ inside hx) pair.rightProtect).2.2.symm

@[simp] theorem skeletonPair_labels (inside : kept ⊆ T.labels) :
    (pair.skeletonPair inside).labels = kept := (skeleton_data T.leftNodup inside pair.leftProtect).2.2

private theorem union_mem_clades_of_forkCut {tree : PlaneTree} {cut : PlaneTree.ForkCut}
    (found : cut ∈ tree.forkCuts) : cut.1 ∪ cut.2 ∈ tree.clades := by
  induction tree with
  | leaf a => simp [PlaneTree.forkCuts] at found
  | fork left right hl hr =>
    rcases PlaneTree.mem_forkCuts_fork.mp found with rfl | l | r
    · rw [← PlaneTree.leafLabels_fork]
      exact (PlaneTree.fork left right).leafOrder_mem_clades
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (hl l)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (hr r)))

/-- A pair of protected trees with no common proper clade of two or more labels. -/
def Irreducible : Prop :=
  ∀ C ∈ pair.left.skeleton.clades, C ∈ pair.right.skeleton.clades → C = kept ∨ ∃ z, C = {z}

theorem protected_frontier_unique (inside : kept ⊆ T.labels) (irreducible : pair.Irreducible)
    {q order : List Nat} (ql : q ∈ pair.left.skeleton.frontiers) (qr : q ∈ pair.right.skeleton.frontiers)
    (ol : order ∈ pair.left.skeleton.frontiers) (orr : order ∈ pair.right.skeleton.frontiers) :
    q = order ∨ q.reverse = order := by
  apply (pair.skeletonPair inside).common_frontiers_eq_or_reverse _ ql qr ol orr
  intro l hl r hr common
  rw [pair.skeletonPair_labels inside]
  have inL := union_mem_clades_of_forkCut hl
  have inR := union_mem_clades_of_forkCut hr
  rcases irreducible _ inL (common.symm ▸ inR) with full | ⟨z, single⟩
  · exact full
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := PlaneTree.forkCut_children_nonempty hl
    have aEq : a = z := Finset.mem_singleton.mp (single ▸ Finset.mem_union_left l.2 ha)
    have bEq : b = z := Finset.mem_singleton.mp (single ▸ Finset.mem_union_right l.1 hb)
    have disjoint := PlaneTree.forkCut_children_disjoint (pair.skeletonPair inside).leftNodup hl
    exact ((Finset.disjoint_left.mp disjoint) ha (aEq.trans bEq.symm ▸ hb)).elim

private def branchesAt (bl br : AttachmentAddress → Bool) : pair.BushVertex → AttachmentAddress → Bool
  | .inl _ => bl
  | .inr _ => br

private theorem protectedOrder_at (bl br : AttachmentAddress → Bool)
    (common : pair.left.protectedOrder bl = pair.right.protectedOrder br) (v : pair.BushVertex) :
    (pair.treeOf v).protectedOrder (pair.branchesAt bl br v) = pair.left.protectedOrder bl := by
  cases v
  · rfl
  · exact common.symm

private theorem boundary_data (bl br : AttachmentAddress → Bool) (v : pair.BushVertex) :
    ∃ bounds : Nat × Nat,
      (pair.treeOf v).gapBounds (pair.branchesAt bl br v) (pair.addressOf v) = some bounds ∧
      bounds.1 < bounds.2 ∧ pair.boundarySet bl br v = {bounds.1, bounds.2} := by
  obtain ⟨bounds, found, ascending⟩ :=
    ProtectedTree.gapBounds_exists (pair.vertex_bushAt v) (pair.branchesAt bl br v)
  refine ⟨bounds, found, ascending, ?_⟩
  ext g
  rw [pair.mem_boundarySet_iff]
  cases v <;> simp_all [boundaryAllowed, ProtectedTree.IsBoundary, branchesAt, treeOf, addressOf]

private theorem sorted_pair_unique {a b : Nat × Nat} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (eq : ({a.1, a.2} : Finset Nat) = {b.1, b.2}) : a = b := by
  have f {x} (hx : x = a.1 ∨ x = a.2) : x = b.1 ∨ x = b.2 := by
    have mem : x ∈ ({a.1, a.2} : Finset Nat) := by simpa using hx
    rw [eq] at mem
    simpa using mem
  rcases f (Or.inl rfl) with low | low <;> rcases f (Or.inr rfl) with high | high
  · omega
  · exact Prod.ext low high
  · omega
  · omega

private theorem cluster_labels_eq_iff_boundary_eq
    (bl br : AttachmentAddress → Bool)
    (common : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (nd : (pair.left.protectedOrder bl).Nodup) (v w : pair.BushVertex) :
    (pair.clusterOf v).leafOrder.toFinset = (pair.clusterOf w).leafOrder.toFinset ↔
      pair.boundarySet bl br v = pair.boundarySet bl br w := by
  obtain ⟨a, aBounds, ha, va⟩ := pair.boundary_data bl br v
  obtain ⟨b, bBounds, hb, wb⟩ := pair.boundary_data bl br w
  have ov := pair.protectedOrder_at bl br common v
  have ow := pair.protectedOrder_at bl br common w
  constructor
  · intro eq
    have vCluster := pair.boundaryCluster v (pair.branchesAt bl br v) aBounds
    have wCluster := pair.boundaryCluster w (pair.branchesAt bl br w) bBounds
    rw [ov] at vCluster
    rw [ow] at wCluster
    rw [va, wb, vCluster.bounds_eq_of_cluster_labels_eq wCluster nd eq]
  · intro h
    rw [va, wb] at h
    have same := sorted_pair_unique ha hb h
    subst b
    exact pair.cluster_eq_of_same_bounds _ _ (ov.trans ow.symm) aBounds bBounds

private theorem irreducible_at_opposite_vertices (irreducible : pair.Irreducible)
    {v w : pair.BushVertex} (opposite : pair.sideOf v ≠ pair.sideOf w)
    (equal : (pair.clusterOf v).leafOrder.toFinset = (pair.clusterOf w).leafOrder.toFinset) :
    (pair.clusterOf v).leafOrder.toFinset = kept ∨ ∃ z, (pair.clusterOf v).leafOrder.toFinset = {z} := by
  have hv := ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment v)
  have hw := ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment w)
  cases v <;> cases w
  · exact (opposite rfl).elim
  · exact irreducible _ hv (equal ▸ hw)
  · exact irreducible _ (equal ▸ hw) hv
  · exact (opposite rfl).elim

/-- The irreducible gap lemma for actual binary trees. The planarity hypothesis
can be supplied by the induced-quartet criterion. -/
theorem gap_assignment_of_irreducible (inside : kept ⊆ T.labels) (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (irreducible : pair.Irreducible)
    (bl br : AttachmentAddress → Bool)
    (common : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (orderNodup : (pair.left.protectedOrder bl).Nodup)
    (rigid : ∀ q ∈ pair.left.skeleton.frontiers, q ∈ pair.right.skeleton.frontiers →
      q = pair.left.protectedOrder bl ∨ q.reverse = pair.left.protectedOrder bl)
    (smallPlanar : ∀ S : Finset (Unprotected T kept), S.card ≤ 2 →
      T.planarOn (kept ∪ S.image Subtype.val)) :
    pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br) := by
  classical
  apply (pair.graph.admitsAssignment_iff _).mpr
  intro a
  by_contra impossible
  let C := pair.graph.simple.connectedComponentMk a
  let embed : C → pair.BushVertex := Subtype.val
  let pairs : C → Finset Nat := fun v => pair.boundarySet bl br (embed v)
  have hno : ¬∃ g, ∀ v, g ∈ pairs v := by
    rintro ⟨g, hg⟩
    apply impossible
    refine ⟨g, fun b linked => ?_⟩
    have reach := pair.graph.reachable_iff_linked.mpr linked
    have inC : b ∈ C := (SimpleGraph.ConnectedComponent.mem_supp_iff C b).mpr
      (SimpleGraph.ConnectedComponent.sound reach).symm
    exact (pair.mem_boundarySet_iff bl br b g).mp (hg ⟨b, inC⟩)
  have edges {u v : C} (adj : C.toSimpleGraph.Adj u v) :
      ∃ x, pair.graph.EdgeLabel (embed u) (embed v) x := pair.graph.simple_adj_iff.mp adj
  obtain ⟨u, v, p, simple, obstructed, shortest⟩ := Gaps.exists_shortest_obstructing_path
    C.connected_toSimpleGraph.preconnected (pairs := pairs) C.connected_toSimpleGraph.nonempty.some
    (fun v => pair.card_boundarySet bl br (embed v)) hno
  have long : 3 ≤ p.length := by
    by_contra! h
    exact obstructed (pair.common_gap_of_short_walk embed edges p (by omega) bl br common rigid smallPlanar)
  have notNil : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  obtain ⟨lo, hi, _, missingU, missingV, interior⟩ := Gaps.interior_pairs_of_shortest_path
    p simple notNil (fun v => pair.card_boundarySet bl br (embed v)) obstructed shortest
  have pairAt (i : Nat) (positive : 0 < i) (within : i < p.length) : pairs (p.getVert i) = {lo, hi} :=
    interior _ (p.getVert_mem_support i)
      (fun h => by have eq := (simple.getVert_eq_start_iff (by omega)).mp h; omega)
      (fun h => by have eq := (simple.getVert_eq_end_iff (by omega)).mp h; omega)
  let leftInterior := embed (p.getVert 1)
  let rightInterior := embed (p.getVert 2)
  let cluster := (pair.clusterOf leftInterior).leafOrder.toFinset
  have eqBoundary (i : Nat) (positive : 0 < i) (within : i < p.length) :
      pair.boundarySet bl br (embed (p.getVert i)) = pair.boundarySet bl br leftInterior :=
    (pairAt i positive within).trans (pairAt 1 (by decide) (by omega)).symm
  have eqCluster (i : Nat) (positive : 0 < i) (within : i < p.length) :
      (pair.clusterOf (embed (p.getVert i))).leafOrder.toFinset = cluster :=
    (pair.cluster_labels_eq_iff_boundary_eq bl br common orderNodup _ _).mpr (eqBoundary i positive within)
  have endU : (pair.clusterOf (embed u)).leafOrder.toFinset ≠ cluster := by
    intro eq
    have eqPairs := (pair.cluster_labels_eq_iff_boundary_eq bl br common orderNodup _ _).mp eq
    apply missingU
    rw [eqPairs]
    change lo ∈ pairs (p.getVert 1)
    rw [pairAt 1 (by decide) (by omega)]
    exact Finset.mem_insert_self _ _
  have endV : (pair.clusterOf (embed v)).leafOrder.toFinset ≠ cluster := by
    intro eq
    have eqPairs := (pair.cluster_labels_eq_iff_boundary_eq bl br common orderNodup _ _).mp eq
    apply missingV
    rw [eqPairs]
    change hi ∈ pairs (p.getVert 1)
    rw [pairAt 1 (by decide) (by omega)]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨x, matched⟩ := edges (p.adj_getVert_succ (i := 1) (by omega))
  have sides : pair.sideOf leftInterior ≠ pair.sideOf rightInterior := by
    have matched' : pair.Matches leftInterior rightInterior x := matched
    intro eq
    have changeSide := Matches.other_side pair matched'
    rw [eq] at changeSide
    cases h : pair.sideOf rightInterior <;> simp [h, DepthAxis.other] at changeSide
  have shape := pair.irreducible_at_opposite_vertices irreducible sides (eqCluster 2 (by decide) (by omega)).symm
  have contains : cluster ⊆ kept := by
    have h := PlaneTree.subset_leafOrder_of_mem_clades
      (ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment leftInterior))
    rwa [pair.skeleton_labels leftInterior inside] at h
  obtain ⟨z, hz, extreme⟩ : ∃ z ∈ cluster, cluster = kept ∨ cluster = {z} := by
    rcases shape with all | ⟨z, singleton⟩
    · obtain ⟨z, hz⟩ := PlaneTree.nonempty_of_mem_clades
        (ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment leftInterior))
      exact ⟨z, hz, Or.inl all⟩
    · refine ⟨z, ?_, Or.inr singleton⟩
      change z ∈ (pair.clusterOf leftInterior).leafOrder.toFinset
      rw [singleton]
      exact Finset.mem_singleton_self z
  exact pair.no_long_extreme_path C.toSimpleGraph embed Subtype.val_injective edges p simple long
    inside z (inside (contains hz)) (clean z (contains hz)) cluster hz extreme eqCluster endU endV

/-- A clean irreducible protected subtree has a common lay-out and one permitted
gap for every component of the original bushes whenever all short restrictions are planar. -/
theorem irreducible_common_gaps (inside : kept ⊆ T.labels) (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (irreducible : pair.Irreducible)
    (smallPlanar : ∀ S : Finset (Unprotected T kept), S.card ≤ 2 →
      T.planarOn (kept ∪ S.image Subtype.val)) :
    ∃ bl br : AttachmentAddress → Bool,
      pair.left.protectedOrder bl = pair.right.protectedOrder br ∧
      pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br) := by
  have left := (skeleton_data T.leftNodup inside pair.leftProtect).1
  have right := (skeleton_data T.rightNodup (fun _ hx => T.sameLabels ▸ inside hx) pair.rightProtect).1
  have planar : T.planarOn kept := by simpa using smallPlanar ∅ (by simp)
  rw [Tanglegram.planarOn, left, right] at planar
  obtain ⟨order, both⟩ := planar
  obtain ⟨hl, hr⟩ := Finset.mem_inter.mp both
  obtain ⟨bl, l⟩ := pair.left.exists_protectedOrder hl
  obtain ⟨br, r⟩ := pair.right.exists_protectedOrder hr
  have nd := (PlaneTree.mem_frontiers_perm hl).nodup_iff.mpr (pair.skeletonPair inside).leftNodup
  refine ⟨bl, br, l.trans r.symm,
    pair.gap_assignment_of_irreducible inside clean irreducible bl br (l.trans r.symm) (l.symm ▸ nd) ?_ smallPlanar⟩
  intro q ql qr
  rw [l]
  exact pair.protected_frontier_unique inside irreducible ql qr hl hr

theorem irreducible_agreement (inside : kept ⊆ T.labels) (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (irreducible : pair.Irreducible)
    (smallPlanar : ∀ S : Finset (Unprotected T kept), S.card ≤ 2 →
      T.planarOn (kept ∪ S.image Subtype.val)) :
    ∃ layout ∈ T.layouts, Tanglegram.AgreementOn layout kept T.labels := by
  obtain ⟨bl, br, common, assigned⟩ := pair.irreducible_common_gaps inside clean irreducible smallPlanar
  exact pair.agreementOn_from_common_order_and_gaps inside bl br common assigned

end ProtectedPair
end Tanglegrams
