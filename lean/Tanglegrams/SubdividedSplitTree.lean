import Tanglegrams.AttachmentPlacement
import Tanglegrams.SplitTreeGraph
import Tanglegrams.UnbranchedPaths

namespace Tanglegrams

namespace ParentTree

variable {V : Type} (T : ParentTree V)

/-- Each parent edge receives one vertex at its midpoint. -/
abbrev SubdivisionVertex := V ⊕ {v : V // v ≠ T.root}

noncomputable def subdivide : ParentTree T.SubdivisionVertex := by
  classical
  refine {
    root := .inl T.root
    parent := fun node => match node with
      | .inl v => if h : v = T.root then .inl T.root else .inr ⟨v, h⟩
      | .inr e => .inl (T.parent e.val)
    depth := fun node => match node with
      | .inl v => 2 * T.depth v
      | .inr e => 2 * T.depth e.val - 1
    parent_depth_lt := ?_ }
  intro v hv
  cases v with
  | inl v =>
    have nonroot : v ≠ T.root := fun h => hv (congrArg Sum.inl h)
    have h := T.parent_depth_lt nonroot
    simp [nonroot]
    omega
  | inr e =>
    have h := T.parent_depth_lt e.property
    simp
    omega

theorem midpoint_neighbour (edge : {v : V // v ≠ T.root}) (w : T.SubdivisionVertex)
    (adjacent : T.subdivide.graph.Adj (.inr edge) w) :
    w = .inl (T.parent edge.val) ∨ w = .inl edge.val := by
  classical
  rcases adjacent with ⟨_, parent⟩ | ⟨_, parent⟩
  · cases w with
    | inl v =>
      by_cases h : v = T.root
      · simp [subdivide, h] at parent
      · have hv : v = edge.val := by
          have eq : (.inr ⟨v, h⟩ : T.SubdivisionVertex) = .inr edge := by
            simpa [subdivide, h] using parent
          exact congrArg Subtype.val (Sum.inr.inj eq)
        exact Or.inr (congrArg Sum.inl hv)
    | inr e => simp [subdivide] at parent
  · exact Or.inl parent.symm

end ParentTree

namespace Tanglegram

abbrev SplitPosition (T : Tanglegram) := T.commonSplitTree.withOuterRoot.SubdivisionVertex

noncomputable def subdividedSplitGraph (T : Tanglegram) : SimpleGraph T.SplitPosition :=
  T.commonSplitTree.withOuterRoot.subdivide.graph

theorem subdividedSplitGraph_isTree (T : Tanglegram) : T.subdividedSplitGraph.IsTree :=
  T.commonSplitTree.withOuterRoot.subdivide.isTree_graph

/-- The marked position of a cluster's attachment on the subdivided split tree. -/
def CladePlacement.position {T : Tanglegram} {D : Finset Nat} : T.CladePlacement D → T.SplitPosition
  | .virtualRoot _ => .inr ⟨some T.cladeRoot, by simp [ParentTree.withOuterRoot]⟩
  | .commonEdge child _ _ => .inr ⟨some child, by simp [ParentTree.withOuterRoot]⟩
  | .privateSplit cover _ _ _ _ => .inl (some cover.clade)

end Tanglegram

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

noncomputable def bushPosition (inside : kept ⊆ T.labels) (a : pair.BushVertex) :
    (pair.skeletonPair inside).SplitPosition := (pair.bushPlacement inside a).position

def componentPositions (inside : kept ⊆ T.labels) (a : pair.BushVertex) :
    Set (pair.skeletonPair inside).SplitPosition :=
  {p | ∃ b, pair.graph.Linked a b ∧ pair.bushPosition inside b = p}

private theorem three_in_pair {P : Type} {a b c x y : P}
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) :
    a = b ∨ a = c ∨ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-- If the permitted local corners leave at most two occupied directions at
each original vertex, the positions of one bush component lie on a path. -/
theorem component_positions_lie_on_path (inside : kept ⊆ T.labels) (a : pair.BushVertex)
    (corners : ∀ v : Option (pair.skeletonPair inside).CommonClade,
      (Sum.inl v : (pair.skeletonPair inside).SplitPosition) ∈
        UnbranchedPaths.pathSpan (pair.skeletonPair inside).subdividedSplitGraph (pair.componentPositions inside a) →
      ∃ x y, ∀ w ∈ UnbranchedPaths.pathSpan (pair.skeletonPair inside).subdividedSplitGraph
          (pair.componentPositions inside a),
        (pair.skeletonPair inside).subdividedSplitGraph.Adj (.inl v) w → w = x ∨ w = y) :
    ∃ u v, ∃ p : (pair.skeletonPair inside).subdividedSplitGraph.Walk u v, p.IsPath ∧
      ∀ w ∈ pair.componentPositions inside a, w ∈ p.support := by
  classical
  let S := pair.skeletonPair inside
  let _ : Fintype S.CommonClade := Fintype.ofFinset S.commonClades (fun _ => Iff.rfl)
  have nonempty : (pair.componentPositions inside a).Nonempty :=
    ⟨pair.bushPosition inside a, a, .refl a, rfl⟩
  apply UnbranchedPaths.exists_path_covering_marks S.subdividedSplitGraph_isTree.connected nonempty
  intro v x y z hv hx hy hz ex ey ez
  cases v with
  | inl v =>
    obtain ⟨p, q, atCorner⟩ := corners v hv
    exact three_in_pair (atCorner x hx ex) (atCorner y hy ey) (atCorner z hz ez)
  | inr e =>
    exact three_in_pair (S.commonSplitTree.withOuterRoot.midpoint_neighbour e x ex)
      (S.commonSplitTree.withOuterRoot.midpoint_neighbour e y ey)
      (S.commonSplitTree.withOuterRoot.midpoint_neighbour e z ez)

end ProtectedPair
end Tanglegrams
