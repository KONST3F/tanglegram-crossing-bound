import Tanglegrams.KuratowskiProof

namespace Tanglegrams

namespace PlaneTree

/-- The off-path branches on a root-to-anchor path are listed outside to inside. -/
inductive SpineBefore (x y : Nat) : List PlaneTree → Prop
  | head {block : PlaneTree} {tail : List PlaneTree} (here : x ∈ block.leafLabels)
      (later : ∃ t ∈ tail, y ∈ t.leafLabels) : SpineBefore x y (block :: tail)
  | skip {block : PlaneTree} {tail : List PlaneTree} (next : SpineBefore x y tail) :
      SpineBefore x y (block :: tail)

theorem spineBefore_of_getElem {spine : List PlaneTree} {x y i j : Nat}
    (hi : i < spine.length) (hj : j < spine.length) (orders : i < j)
    (hx : x ∈ spine[i].leafLabels) (hy : y ∈ spine[j].leafLabels) : SpineBefore x y spine := by
  induction spine generalizing i j with
  | nil => simp at hi
  | cons block tail ih =>
      cases j with
      | zero => omega
      | succ j =>
          have hj' : j < tail.length := by simpa using hj
          have hy' : y ∈ tail[j].leafLabels := by simpa using hy
          cases i with
          | zero =>
              exact .head (by simpa using hx) ⟨tail[j], List.getElem_mem hj', hy'⟩
          | succ i =>
              have hi' : i < tail.length := by simpa using hi
              have hx' : x ∈ tail[i].leafLabels := by simpa using hx
              exact .skip (ih hi' hj' (by omega) hx' hy')

/-- The index of the first branch containing a label, counted from the outside. -/
def spineIndex (spine : List PlaneTree) (x : Nat) : Nat :=
  spine.findIdx (fun block => decide (x ∈ block.leafLabels))

theorem spineIndex_lt_length {spine : List PlaneTree} {x : Nat}
    (hit : ∃ block ∈ spine, x ∈ block.leafLabels) : spineIndex spine x < spine.length := by
  obtain ⟨block, found, present⟩ := hit
  exact List.findIdx_lt_length_of_exists ⟨block, found, by simp [present]⟩

theorem mem_spineIndex {spine : List PlaneTree} {x : Nat}
    (hit : spineIndex spine x < spine.length) : x ∈ spine[spineIndex spine x].leafLabels := by
  let contains : PlaneTree → Bool := fun block => decide (x ∈ block.leafLabels)
  have inRange : spine.findIdx contains < spine.length := hit
  have selected : contains (spine[spine.findIdx contains]'inRange) = true :=
    List.findIdx_getElem (xs := spine) (p := contains) (w := inRange)
  change decide (x ∈ (spine[spineIndex spine x]'hit).leafLabels) = true at selected
  exact of_decide_eq_true selected

theorem spineBefore_of_index_lt {spine : List PlaneTree} {x y : Nat}
    (orders : spineIndex spine x < spineIndex spine y) (present : spineIndex spine y < spine.length) :
    SpineBefore x y spine := by
  have hitX := Nat.lt_trans orders present
  exact spineBefore_of_getElem hitX present orders (mem_spineIndex hitX) (mem_spineIndex present)

theorem HasSpine.mem_leafLabels_iff {tree : PlaneTree} {anchor x : Nat} {spine : List PlaneTree}
    (shape : HasSpine tree anchor spine) :
    x ∈ tree.leafLabels ↔ x = anchor ∨ ∃ block ∈ spine, x ∈ block.leafLabels := by
  induction shape with
  | leaf a => simp [leafLabels, leafOrder]
  | left hs ih => simp only [leafLabels_fork, Finset.mem_union, ih, List.mem_cons]; aesop
  | right hs ih => simp only [leafLabels_fork, Finset.mem_union, ih, List.mem_cons]; aesop

theorem HasSpine.spineIndex_lt_of_mem {tree : PlaneTree} {anchor x : Nat} {spine : List PlaneTree}
    (shape : HasSpine tree anchor spine) (present : x ∈ tree.leafLabels) (different : x ≠ anchor) :
    spineIndex spine x < spine.length :=
  spineIndex_lt_length ((shape.mem_leafLabels_iff.mp present).resolve_left different)

theorem HasSpine.leafOrder_perm_fromSpine {tree : PlaneTree} {anchor : Nat} {spine : List PlaneTree}
    (shape : HasSpine tree anchor spine) : tree.leafOrder.Perm (fromSpine anchor spine).leafOrder :=
  mem_frontiers_perm (shape.frontiers_eq ▸ tree.leafOrder_mem_frontiers)

/-- The cut separates `x` from both the anchor and the more inward label `y`. -/
def SeparatesTowardAnchor (cut : ForkCut) (x y anchor : Nat) : Prop :=
  (x ∈ cut.1 ∧ y ∈ cut.2 ∧ anchor ∈ cut.2) ∨ (x ∈ cut.2 ∧ y ∈ cut.1 ∧ anchor ∈ cut.1)

theorem HasSpine.cut_of_spineBefore {tree : PlaneTree} {anchor x y : Nat} {spine : List PlaneTree}
    (shape : HasSpine tree anchor spine) (before : SpineBefore x y spine) :
    ∃ cut ∈ tree.forkCuts, SeparatesTowardAnchor cut x y anchor := by
  induction shape with
  | leaf a => cases before
  | @left left right anchor tail hs ih =>
      cases before with
      | head here later =>
          exact ⟨(left.leafLabels, right.leafLabels), mem_forkCuts_fork.mpr (Or.inl rfl),
            Or.inr ⟨here, hs.mem_leafLabels_iff.mpr (Or.inr later), hs.mem_leafLabels_iff.mpr (Or.inl rfl)⟩⟩
      | skip below =>
          obtain ⟨cut, found, separates⟩ := ih below
          exact ⟨cut, mem_forkCuts_fork.mpr (Or.inr (Or.inl found)), separates⟩
  | @right left right anchor tail hs ih =>
      cases before with
      | head here later =>
          exact ⟨(left.leafLabels, right.leafLabels), mem_forkCuts_fork.mpr (Or.inl rfl),
            Or.inl ⟨here, hs.mem_leafLabels_iff.mpr (Or.inr later), hs.mem_leafLabels_iff.mpr (Or.inl rfl)⟩⟩
      | skip below =>
          obtain ⟨cut, found, separates⟩ := ih below
          exact ⟨cut, mem_forkCuts_fork.mpr (Or.inr (Or.inr found)), separates⟩

theorem SeparatesTowardAnchor.x_mem {t : PlaneTree} {cut : ForkCut} {x y anchor : Nat}
    (h : SeparatesTowardAnchor cut x y anchor) (found : cut ∈ t.forkCuts) : x ∈ t.leafLabels := by
  apply forkCut_subset found
  rcases h with ⟨xLeft, _, _⟩ | ⟨xRight, _, _⟩
  · exact Finset.mem_union_left _ xLeft
  · exact Finset.mem_union_right _ xRight

theorem SeparatesTowardAnchor.y_mem {t : PlaneTree} {cut : ForkCut} {x y anchor : Nat}
    (h : SeparatesTowardAnchor cut x y anchor) (found : cut ∈ t.forkCuts) : y ∈ t.leafLabels := by
  apply forkCut_subset found
  rcases h with ⟨_, yRight, _⟩ | ⟨_, yLeft, _⟩
  · exact Finset.mem_union_right _ yRight
  · exact Finset.mem_union_left _ yLeft

theorem SeparatesTowardAnchor.anchor_mem {t : PlaneTree} {cut : ForkCut} {x y anchor : Nat}
    (h : SeparatesTowardAnchor cut x y anchor) (found : cut ∈ t.forkCuts) : anchor ∈ t.leafLabels := by
  apply forkCut_subset found
  rcases h with ⟨_, _, aRight⟩ | ⟨_, _, aLeft⟩
  · exact Finset.mem_union_right _ aRight
  · exact Finset.mem_union_left _ aLeft

/-- A root-to-anchor cut enforces one of two opposite directions in every selected frontier. -/
theorem SeparatesTowardAnchor.orientation {t : PlaneTree} {cut : ForkCut} {x y anchor : Nat}
    (h : SeparatesTowardAnchor cut x y anchor) (found : cut ∈ t.forkCuts) {S : Finset Nat}
    (hx : x ∈ S) (hy : y ∈ S) (ha : anchor ∈ S)
    {order : List Nat} (frontier : order ∈ t.restrictedFrontiers S) :
    (Before order x y ∧ Before order x anchor) ∨ (Before order y x ∧ Before order anchor x) := by
  have selected {a : Nat} {side : Finset Nat} (ha : a ∈ side) (retain : a ∈ S) : a ∈ side ∩ S :=
    Finset.mem_inter.mpr ⟨ha, retain⟩
  rcases restricted_orientation_at_cut frontier found with forward | backward
  · rcases h with ⟨xLeft, yRight, aRight⟩ | ⟨xRight, yLeft, aLeft⟩
    · exact Or.inl ⟨forward x (selected xLeft hx) y (selected yRight hy),
        forward x (selected xLeft hx) anchor (selected aRight ha)⟩
    · exact Or.inr ⟨forward y (selected yLeft hy) x (selected xRight hx),
        forward anchor (selected aLeft ha) x (selected xRight hx)⟩
  · rcases h with ⟨xLeft, yRight, aRight⟩ | ⟨xRight, yLeft, aLeft⟩
    · exact Or.inr ⟨backward x (selected xLeft hx) y (selected yRight hy),
        backward x (selected xLeft hx) anchor (selected aRight ha)⟩
    · exact Or.inl ⟨backward y (selected yLeft hy) x (selected xRight hx),
        backward anchor (selected aLeft ha) x (selected xRight hx)⟩

end PlaneTree

namespace Tanglegram

/-- When the outside leaf on each side is a singleton, cells increasing outward-to-inward
on both sides give a forbidden quartet with those two singleton leaves. -/
theorem badQuartet_of_spine_before (T : Tanglegram) {a d x y : Nat} {leftMD rightAM : PlaneTree}
    (leftFork : T.left = .fork (.leaf a) leftMD) (rightFork : T.right = .fork rightAM (.leaf d))
    {leftSpine rightSpine : List PlaneTree}
    (leftShape : leftMD.HasSpine d leftSpine) (rightShape : rightAM.HasSpine a rightSpine)
    (leftBefore : PlaneTree.SpineBefore x y leftSpine) (rightBefore : PlaneTree.SpineBefore x y rightSpine) :
    ({a, d, x, y} : Finset Nat) ∈ T.badQuartets := by
  classical
  let S : Finset Nat := {a, d, x, y}
  obtain ⟨lc, lcMem, leftSeparates⟩ := leftShape.cut_of_spineBefore leftBefore
  obtain ⟨rc, rcMem, rightSeparates⟩ := rightShape.cut_of_spineBefore rightBefore
  have xL := leftSeparates.x_mem lcMem
  have yL := leftSeparates.y_mem lcMem
  have dL := leftSeparates.anchor_mem lcMem
  have xR := rightSeparates.x_mem rcMem
  have yR := rightSeparates.y_mem rcMem
  have uniqueL : (a :: leftMD.leafOrder).Nodup := by simpa only [leftFork, PlaneTree.leafOrder, List.singleton_append] using T.leftNodup
  have uniqueR : (rightAM.leafOrder ++ [d]).Nodup := by simpa only [rightFork, PlaneTree.leafOrder] using T.rightNodup
  have aOutside : a ∉ leftMD.leafOrder := (List.nodup_cons.mp uniqueL).1
  have dOutside : d ∉ rightAM.leafOrder := fun h => (List.nodup_append.mp uniqueR).2.2 d h d (by simp) rfl
  have ad : a ≠ d := fun h => aOutside (h.symm ▸ List.mem_toFinset.mp dL)
  have ax : a ≠ x := fun h => aOutside (h.symm ▸ List.mem_toFinset.mp xL)
  have ay : a ≠ y := fun h => aOutside (h.symm ▸ List.mem_toFinset.mp yL)
  have dx : d ≠ x := fun h => dOutside (h.symm ▸ List.mem_toFinset.mp xR)
  have dy : d ≠ y := fun h => dOutside (h.symm ▸ List.mem_toFinset.mp yR)
  have xy : x ≠ y := by
    intro same
    have disj := PlaneTree.forkCut_children_disjoint (List.nodup_cons.mp uniqueL).2 lcMem
    subst y
    rcases leftSeparates with ⟨l, r, _⟩ | ⟨r, l, _⟩
    · exact Finset.disjoint_left.mp disj l r
    · exact Finset.disjoint_left.mp disj l r
  have included : S ⊆ T.labels := by
    change S ⊆ T.left.leafLabels
    rw [leftFork, PlaneTree.leafLabels_fork]
    intro z hz
    have elem : z = a ∨ z = d ∨ z = x ∨ z = y := by simpa [S] using hz
    rcases elem with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (by simp [PlaneTree.leafLabels, PlaneTree.leafOrder])
    · exact Finset.mem_union_right _ dL
    · exact Finset.mem_union_right _ xL
    · exact Finset.mem_union_right _ yL
  have four : S.card = 4 := by simp [S, ad, ax, ay, dx, dy, xy]
  apply (T.mem_badQuartets S).mpr ⟨included, four, ?_⟩
  intro common
  change ((T.left.restrictedFrontiers S) ∩ (T.right.restrictedFrontiers S)).Nonempty at common
  rw [leftFork, rightFork] at common
  have leftOnly : (PlaneTree.leaf a).leafLabels ∩ S = {a} := by
    have present : a ∈ S := by simp [S]
    simpa [PlaneTree.leafLabels, PlaneTree.leafOrder] using Finset.singleton_inter_of_mem present
  have rightOnly : (PlaneTree.leaf d).leafLabels ∩ S = {d} := by
    have present : d ∈ S := by simp [S]
    simpa [PlaneTree.leafLabels, PlaneTree.leafOrder] using Finset.singleton_inter_of_mem present
  obtain ⟨middle, left, right⟩ := PlaneTree.exists_middle_anchored_order
    (lA := .leaf a) (rD := .leaf d) (by simp [PlaneTree.leafOrder]) (by simp [PlaneTree.leafOrder])
    ad leftOnly rightOnly common
  have ndLeft := PlaneTree.nodup_of_mem_restrictedFrontiers (List.nodup_cons.mp uniqueL).2 left
  have ndRight := PlaneTree.nodup_of_mem_restrictedFrontiers (List.nodup_append.mp uniqueR).1 right
  have inMiddleX : x ∈ middle := by
    have yes := (PlaneTree.mem_of_restricted_frontier left).mpr ⟨xL, by simp [S]⟩
    simpa [dx.symm] using yes
  have xBeforeD : Before (middle ++ [d]) x d := Before.of_append inMiddleX (by simp)
  have aBeforeX : Before ([a] ++ middle) a x := Before.of_append (by simp) inMiddleX
  have leftXY : Before (middle ++ [d]) x y := by
    rcases leftSeparates.orientation lcMem (by simp [S]) (by simp [S]) (by simp [S]) left with forward | backward
    · exact forward.1
    · exact (Before.asymm ndLeft xBeforeD backward.2).elim
  have rightYX : Before ([a] ++ middle) y x := by
    rcases rightSeparates.orientation rcMem (by simp [S]) (by simp [S]) (by simp [S]) right with forward | backward
    · exact (Before.asymm ndRight aBeforeX forward.2).elim
    · exact backward.1
  have interiorXY : Before middle x y :=
    List.Sublist.of_sublist_append_left (fun z hz => by
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · simpa using dx.symm
      · simpa using dy.symm) leftXY
  have interiorYX : Before middle y x :=
    List.Sublist.of_sublist_append_right (fun z hz => by
      rcases (show z = y ∨ z = x by simpa using hz) with rfl | rfl
      · simpa using ay.symm
      · simpa using ax.symm) rightYX
  exact Before.asymm (List.nodup_append.mp ndLeft).1 interiorXY interiorYX

theorem badQuartet_of_spine_index_lt (T : Tanglegram) {a d x y : Nat} {leftMD rightAM : PlaneTree}
    (leftFork : T.left = .fork (.leaf a) leftMD) (rightFork : T.right = .fork rightAM (.leaf d))
    {leftSpine rightSpine : List PlaneTree}
    (leftShape : leftMD.HasSpine d leftSpine) (rightShape : rightAM.HasSpine a rightSpine)
    (leftBefore : PlaneTree.spineIndex leftSpine x < PlaneTree.spineIndex leftSpine y)
    (rightBefore : PlaneTree.spineIndex rightSpine x < PlaneTree.spineIndex rightSpine y)
    (leftPresent : PlaneTree.spineIndex leftSpine y < leftSpine.length)
    (rightPresent : PlaneTree.spineIndex rightSpine y < rightSpine.length) :
    ({a, d, x, y} : Finset Nat) ∈ T.badQuartets :=
  T.badQuartet_of_spine_before leftFork rightFork leftShape rightShape
    (PlaneTree.spineBefore_of_index_lt leftBefore leftPresent)
    (PlaneTree.spineBefore_of_index_lt rightBefore rightPresent)

end Tanglegram
end Tanglegrams
