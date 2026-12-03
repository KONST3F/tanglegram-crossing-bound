import Tanglegrams.Restriction
import Tanglegrams.AnchoredLayouts

namespace Tanglegrams

abbrev AttachmentAddress := List Bool

/-- A tree decorated by its maximal subtrees that contain no kept leaves.
At an attachment, `before` records the reference order, not a restriction on layouts. -/
inductive ProtectedTree where
  | leaf (label : Nat)
  | branch (left right : ProtectedTree)
  | attach (before : Bool) (bush : PlaneTree) (main : ProtectedTree)

namespace ProtectedTree

def tree : ProtectedTree → PlaneTree
  | .leaf label => .leaf label
  | .branch left right => .fork left.tree right.tree
  | .attach before bush main =>
      if before then .fork bush main.tree else .fork main.tree bush

def skeleton : ProtectedTree → PlaneTree
  | .leaf label => .leaf label
  | .branch left right => .fork left.skeleton right.skeleton
  | .attach _ _ main => main.skeleton

def Valid (kept : Finset Nat) : ProtectedTree → Prop
  | .leaf label => label ∈ kept
  | .branch left right => left.Valid kept ∧ right.Valid kept
  | .attach _ bush main => (∀ a ∈ bush.leafOrder, a ∉ kept) ∧ main.Valid kept

def childBits (bits : AttachmentAddress → Bool) (side : Bool) : AttachmentAddress → Bool :=
  fun tail => bits (side :: tail)

private def makeBits (root : Bool) (left right : AttachmentAddress → Bool) :
    AttachmentAddress → Bool
  | [] => root
  | false :: tail => left tail
  | true :: tail => right tail

@[simp] private theorem childBits_makeBits_false (root : Bool) (left right : AttachmentAddress → Bool) :
    childBits (makeBits root left right) false = left := rfl

@[simp] private theorem childBits_makeBits_true (root : Bool) (left right : AttachmentAddress → Bool) :
    childBits (makeBits root left right) true = right := rfl

/-- Choices for kept branching nodes are independent from choices at bush attachments. -/
def render : ProtectedTree → (AttachmentAddress → Bool) → (AttachmentAddress → Bool) → List Nat
  | .leaf label, _, _ => [label]
  | .branch left right, branches, sides =>
      let a := left.render (childBits branches false) (childBits sides false)
      let b := right.render (childBits branches true) (childBits sides true)
      if branches [] then b ++ a else a ++ b
  | .attach _ bush main, branches, sides =>
      let inside := main.render (childBits branches false) (childBits sides false)
      if sides [] then bush.leafOrder ++ inside else inside ++ bush.leafOrder

def protectedOrder : ProtectedTree → (AttachmentAddress → Bool) → List Nat
  | .leaf label, _ => [label]
  | .branch left right, bits =>
      let a := left.protectedOrder (childBits bits false)
      let b := right.protectedOrder (childBits bits true)
      if bits [] then b ++ a else a ++ b
  | .attach _ _ main, bits => main.protectedOrder (childBits bits false)

def bushAt : ProtectedTree → AttachmentAddress → Option PlaneTree
  | .branch left _, false :: tail => left.bushAt tail
  | .branch _ right, true :: tail => right.bushAt tail
  | .attach _ bush _, [] => some bush
  | .attach _ _ main, false :: tail => main.bushAt tail
  | _, _ => none

/-- A bush and the protected cluster at its sibling branch. -/
def attachmentAt : ProtectedTree → AttachmentAddress → Option (PlaneTree × PlaneTree)
  | .branch left _, false :: tail => left.attachmentAt tail
  | .branch _ right, true :: tail => right.attachmentAt tail
  | .attach _ bush main, [] => some (bush, main.skeleton)
  | .attach _ _ main, false :: tail => main.attachmentAt tail
  | _, _ => none

theorem bushAt_not_kept {tree : ProtectedTree} {kept : Finset Nat} (valid : tree.Valid kept)
    {path : AttachmentAddress} {bush : PlaneTree} (found : tree.bushAt path = some bush) :
    ∀ x ∈ bush.leafOrder, x ∉ kept := by
  induction tree generalizing path with
  | leaf a => cases path <;> simp [bushAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [bushAt] at found
      | cons direction tail => cases direction <;> first | exact ihl valid.1 found | exact ihr valid.2 found
  | attach before stored main ih =>
      cases path with
      | nil =>
          simp only [bushAt, Option.some.injEq] at found
          subst bush
          exact valid.1
      | cons direction tail =>
          cases direction
          · exact ih valid.2 found
          · simp [bushAt] at found

private theorem skeleton_label_mem {tree : ProtectedTree} {label : Nat}
    (present : label ∈ tree.skeleton.leafOrder) : label ∈ tree.tree.leafOrder := by
  induction tree with
  | leaf a => exact present
  | branch left right ihl ihr =>
      simp only [skeleton, PlaneTree.leafOrder, List.mem_append] at present
      simp only [tree, PlaneTree.leafOrder, List.mem_append]
      exact present.elim (fun h => Or.inl (ihl h)) (fun h => Or.inr (ihr h))
  | attach before bush main ih =>
      have inside := ih present
      cases before <;> simp [tree, PlaneTree.leafOrder, inside]

private theorem attachment_labels {annotated : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : annotated.attachmentAt path = some (bush, cluster))
    {x z : Nat} (hx : x ∈ bush.leafOrder) (hz : z ∈ cluster.leafOrder) :
    x ∈ annotated.tree.leafOrder ∧ z ∈ annotated.tree.leafOrder := by
  induction annotated generalizing path with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · obtain ⟨xLeft, zLeft⟩ := ihl (by simpa [attachmentAt] using found)
            simp [tree, PlaneTree.leafOrder, xLeft, zLeft]
          · obtain ⟨xRight, zRight⟩ := ihr (by simpa [attachmentAt] using found)
            simp [tree, PlaneTree.leafOrder, xRight, zRight]
  | attach before stored main ih =>
      cases path with
      | nil =>
          simp only [attachmentAt, Option.some.injEq, Prod.mk.injEq] at found
          rcases found with ⟨bushEq, clusterEq⟩
          subst bush
          subst cluster
          have zInside := skeleton_label_mem hz
          cases before <;> simp [tree, PlaneTree.leafOrder, hx, zInside]
      | cons direction tail =>
          cases direction
          · obtain ⟨xInside, zInside⟩ := ih (by simpa [attachmentAt] using found)
            cases before <;> simp [tree, PlaneTree.leafOrder, xInside, zInside]
          · simp [attachmentAt] at found

private theorem not_mem_left_of_nodup_right {left right : PlaneTree} {label : Nat}
    (unique : (left.leafOrder ++ right.leafOrder).Nodup) (inRight : label ∈ right.leafOrder) :
    label ∉ left.leafOrder :=
  fun inLeft => (List.nodup_append.mp unique).2.2 label inLeft label inRight rfl

/-- If the anchor lies in a bush's protected cluster, every bush leaf has the attachment node
as its lowest common ancestor with the anchor. -/
theorem depthFrom_attachment {annotated : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : annotated.attachmentAt path = some (bush, cluster))
    (unique : annotated.tree.leafOrder.Nodup) {x z : Nat}
    (hx : x ∈ bush.leafOrder) (hz : z ∈ cluster.leafOrder) :
    annotated.tree.depthFrom z x = path.length := by
  induction annotated generalizing path with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right ihl ihr =>
      change (left.tree.leafOrder ++ right.tree.leafOrder).Nodup at unique
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · have inside : left.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨xLeft, zLeft⟩ := attachment_labels inside hx hz
            have depth := ihl inside (List.nodup_append.mp unique).1
            simp [tree, PlaneTree.depthFrom, xLeft, zLeft, depth]
          · have inside : right.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨xRight, zRight⟩ := attachment_labels inside hx hz
            have zAway := not_mem_left_of_nodup_right unique zRight
            have depth := ihr inside (List.nodup_append.mp unique).2.1
            simp [tree, PlaneTree.depthFrom, xRight, zAway, depth]
  | attach before stored main ih =>
      cases path with
      | nil =>
          simp only [attachmentAt, Option.some.injEq, Prod.mk.injEq] at found
          rcases found with ⟨bushEq, clusterEq⟩
          subst bush
          subst cluster
          have zInside := skeleton_label_mem hz
          cases before
          · change (main.tree.leafOrder ++ stored.leafOrder).Nodup at unique
            have xAway := not_mem_left_of_nodup_right unique hx
            simp [tree, PlaneTree.depthFrom, zInside, xAway]
          · change (stored.leafOrder ++ main.tree.leafOrder).Nodup at unique
            have zAway := not_mem_left_of_nodup_right unique zInside
            have xAway : x ∉ main.tree.leafOrder :=
              fun inMain => (List.nodup_append.mp unique).2.2 x hx x inMain rfl
            simp [tree, PlaneTree.depthFrom, zAway, xAway]
      | cons direction tail =>
          cases direction
          · have inside : main.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨xInside, zInside⟩ := attachment_labels inside hx hz
            cases before
            · change (main.tree.leafOrder ++ stored.leafOrder).Nodup at unique
              have depth := ih inside (List.nodup_append.mp unique).1
              simp [tree, PlaneTree.depthFrom, zInside, xInside, depth]
            · change (stored.leafOrder ++ main.tree.leafOrder).Nodup at unique
              have zAway := not_mem_left_of_nodup_right unique zInside
              have depth := ih inside (List.nodup_append.mp unique).2.1
              simp [tree, PlaneTree.depthFrom, zAway, xInside, depth]
          · simp [attachmentAt] at found

theorem bushAt_of_attachmentAt {tree : ProtectedTree} {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster)) : tree.bushAt path = some bush := by
  induction tree generalizing path with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail => cases direction <;> first | exact ihl found | exact ihr found
  | attach before stored main ih =>
      cases path with
      | nil => simpa [attachmentAt, bushAt] using (congrArg (Option.map Prod.fst) found)
      | cons direction tail =>
          cases direction
          · exact ih found
          · simp [attachmentAt] at found

theorem exists_attachment_of_unkept {tree : ProtectedTree} {kept : Finset Nat} (valid : tree.Valid kept)
    {label : Nat} (present : label ∈ tree.tree.leafOrder) (omitted : label ∉ kept) :
    ∃ path bush cluster, tree.attachmentAt path = some (bush, cluster) ∧ label ∈ bush.leafOrder := by
  induction tree with
  | leaf a =>
      simp [tree, PlaneTree.leafOrder] at present
      subst label
      exact (omitted valid).elim
  | branch left right ihl ihr =>
      simp only [tree, PlaneTree.leafOrder, List.mem_append] at present
      rcases present with inLeft | inRight
      · obtain ⟨path, bush, cluster, found, leaf⟩ := ihl valid.1 inLeft
        exact ⟨false :: path, bush, cluster, found, leaf⟩
      · obtain ⟨path, bush, cluster, found, leaf⟩ := ihr valid.2 inRight
        exact ⟨true :: path, bush, cluster, found, leaf⟩
  | attach before bush main ih =>
      have either : label ∈ bush.leafOrder ∨ label ∈ main.tree.leafOrder := by
        cases before <;> simpa [tree, PlaneTree.leafOrder, List.mem_append, or_comm] using present
      rcases either with inBush | inside
      · exact ⟨[], bush, main.skeleton, rfl, inBush⟩
      · obtain ⟨path, subBush, cluster, found, leaf⟩ := ih valid.2 inside
        exact ⟨false :: path, subBush, cluster, found, leaf⟩

theorem cluster_label_mem_skeleton {tree : ProtectedTree} {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster)) {x : Nat} (hx : x ∈ cluster.leafOrder) :
    x ∈ tree.skeleton.leafOrder := by
  induction tree generalizing path with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · have inside := ihl (by simpa [attachmentAt] using found)
            simp [skeleton, PlaneTree.leafOrder, inside]
          · have inside := ihr (by simpa [attachmentAt] using found)
            simp [skeleton, PlaneTree.leafOrder, inside]
  | attach before stored main ih =>
      cases path with
      | nil =>
          simp only [attachmentAt, Option.some.injEq, Prod.mk.injEq] at found
          rw [← found.2] at hx
          exact hx
      | cons direction tail =>
          cases direction
          · exact ih found
          · simp [attachmentAt] at found

private theorem not_mem_right_of_nodup_left {left right : PlaneTree} {label : Nat}
    (unique : (left.leafOrder ++ right.leafOrder).Nodup) (inLeft : label ∈ left.leafOrder) :
    label ∉ right.leafOrder :=
  fun inRight => (List.nodup_append.mp unique).2.2 label inLeft label inRight rfl

/-- Two attachments linked to the same anchor follow the same root-to-anchor path.
Consequently their depths are equal only when their addresses are equal. -/
theorem attachment_address_eq_of_same_depth {tree : ProtectedTree} {p q : AttachmentAddress}
    {bushP clusterP bushQ clusterQ : PlaneTree}
    (first : tree.attachmentAt p = some (bushP, clusterP))
    (second : tree.attachmentAt q = some (bushQ, clusterQ)) (unique : tree.tree.leafOrder.Nodup)
    {z : Nat} (zFirst : z ∈ clusterP.leafOrder) (zSecond : z ∈ clusterQ.leafOrder)
    (equal : p.length = q.length) : p = q := by
  induction tree generalizing p q with
  | leaf a => cases p <;> simp [attachmentAt] at first
  | branch left right ihl ihr =>
      change (left.tree.leafOrder ++ right.tree.leafOrder).Nodup at unique
      cases p with
      | nil => simp [attachmentAt] at first
      | cons directionP tailP =>
          cases q with
          | nil => simp [attachmentAt] at second
          | cons directionQ tailQ =>
              cases directionP <;> cases directionQ
              · have tails := ihl first second (List.nodup_append.mp unique).1 (by simpa using equal)
                exact congrArg (fun tail => false :: tail) tails
              · have zLeft := skeleton_label_mem (cluster_label_mem_skeleton (tree := left) first zFirst)
                have zRight := skeleton_label_mem (cluster_label_mem_skeleton (tree := right) second zSecond)
                exact (not_mem_left_of_nodup_right unique zRight zLeft).elim
              · have zLeft := skeleton_label_mem (cluster_label_mem_skeleton (tree := left) second zSecond)
                have zRight := skeleton_label_mem (cluster_label_mem_skeleton (tree := right) first zFirst)
                exact (not_mem_left_of_nodup_right unique zRight zLeft).elim
              · have tails := ihr first second (List.nodup_append.mp unique).2.1 (by simpa using equal)
                exact congrArg (fun tail => true :: tail) tails
  | attach before stored main ih =>
      have uniqueMain : main.tree.leafOrder.Nodup := by
        cases before
        · exact (List.nodup_append.mp unique).1
        · exact (List.nodup_append.mp unique).2.1
      cases p with
      | nil => cases q <;> simp at equal ⊢
      | cons directionP tailP =>
          cases q with
          | nil => simp at equal
          | cons directionQ tailQ =>
              cases directionP <;> cases directionQ <;> simp only [attachmentAt] at first second
              · have tails := ih first second uniqueMain (by simpa using equal)
                exact congrArg (fun tail => false :: tail) tails
              · contradiction
              · contradiction
              · contradiction

def AttachmentComparison (cluster : PlaneTree) (a : Nat) (station depth : Nat) : Prop :=
  (a ∈ cluster.leafOrder → station < depth) ∧ (a ∉ cluster.leafOrder → depth < station)

private theorem AttachmentComparison.succ {cluster : PlaneTree} {a station depth : Nat}
    (h : AttachmentComparison cluster a station depth) :
    AttachmentComparison cluster a (station + 1) (depth + 1) :=
  ⟨fun inside => Nat.succ_lt_succ (h.1 inside), fun outside => Nat.succ_lt_succ (h.2 outside)⟩

/-- From a protected anchor inside a cluster, LCAs with other protected leaves occur
strictly below the attachment for leaves inside and strictly above it for leaves outside. -/
theorem depth_to_protected_at_attachment {annotated : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : annotated.attachmentAt path = some (bush, cluster))
    (unique : annotated.tree.leafOrder.Nodup) {z a : Nat}
    (hz : z ∈ cluster.leafOrder) (ha : a ∈ annotated.skeleton.leafOrder) :
    AttachmentComparison cluster a path.length (annotated.tree.depthFrom z a) := by
  induction annotated generalizing path with
  | leaf label => cases path <;> simp [attachmentAt] at found
  | branch left right ihl ihr =>
      change (left.tree.leafOrder ++ right.tree.leafOrder).Nodup at unique
      simp only [skeleton, PlaneTree.leafOrder, List.mem_append] at ha
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · have inside : left.attachmentAt tail = some (bush, cluster) := found
            have zLeft := skeleton_label_mem (cluster_label_mem_skeleton inside hz)
            by_cases aLeft : a ∈ left.skeleton.leafOrder
            · have comparison := ihl inside (List.nodup_append.mp unique).1 aLeft
              simpa [tree, PlaneTree.depthFrom, zLeft, skeleton_label_mem aLeft] using comparison.succ
            · have aRight := skeleton_label_mem (ha.resolve_left aLeft)
              have aAway := not_mem_left_of_nodup_right unique aRight
              have outside : a ∉ cluster.leafOrder := fun h => aLeft (cluster_label_mem_skeleton inside h)
              simp [AttachmentComparison, tree, PlaneTree.depthFrom, zLeft, aAway, outside]
          · have inside : right.attachmentAt tail = some (bush, cluster) := found
            have zRight := skeleton_label_mem (cluster_label_mem_skeleton inside hz)
            have zAway := not_mem_left_of_nodup_right unique zRight
            by_cases aRight : a ∈ right.skeleton.leafOrder
            · have comparison := ihr inside (List.nodup_append.mp unique).2.1 aRight
              simpa [tree, PlaneTree.depthFrom, zAway, skeleton_label_mem aRight] using comparison.succ
            · have aLeft := skeleton_label_mem (ha.resolve_right aRight)
              have aAway := not_mem_right_of_nodup_left unique aLeft
              have outside : a ∉ cluster.leafOrder := fun h => aRight (cluster_label_mem_skeleton inside h)
              simp [AttachmentComparison, tree, PlaneTree.depthFrom, zAway, aAway, outside]
  | attach before stored main ih =>
      change a ∈ main.skeleton.leafOrder at ha
      have aInside := skeleton_label_mem ha
      cases path with
      | nil =>
          simp only [attachmentAt, Option.some.injEq, Prod.mk.injEq] at found
          rcases found with ⟨bushEq, clusterEq⟩
          subst cluster
          have zInside := skeleton_label_mem hz
          cases before
          · simp [AttachmentComparison, tree, PlaneTree.depthFrom, zInside, aInside, ha]
          · change (stored.leafOrder ++ main.tree.leafOrder).Nodup at unique
            have zAway := not_mem_left_of_nodup_right unique zInside
            simp [AttachmentComparison, tree, PlaneTree.depthFrom, zAway, aInside, ha]
      | cons direction tail =>
          cases direction
          · have inside : main.attachmentAt tail = some (bush, cluster) := found
            have zInside := skeleton_label_mem (cluster_label_mem_skeleton inside hz)
            cases before
            · change (main.tree.leafOrder ++ stored.leafOrder).Nodup at unique
              have comparison := ih inside (List.nodup_append.mp unique).1 ha
              simpa [tree, PlaneTree.depthFrom, zInside, aInside] using comparison.succ
            · change (stored.leafOrder ++ main.tree.leafOrder).Nodup at unique
              have comparison := ih inside (List.nodup_append.mp unique).2.1 ha
              have zAway := not_mem_left_of_nodup_right unique zInside
              simpa [tree, PlaneTree.depthFrom, zAway, aInside] using comparison.succ
          · simp [attachmentAt] at found

/-- From a protected anchor outside a cluster, a bush leaf and any leaf of its cluster
have the same LCA depth. -/
theorem depthFrom_eq_of_outside_attachment {annotated : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : annotated.attachmentAt path = some (bush, cluster))
    (unique : annotated.tree.leafOrder.Nodup) {z x a : Nat}
    (zProtected : z ∈ annotated.skeleton.leafOrder) (zOutside : z ∉ cluster.leafOrder)
    (hx : x ∈ bush.leafOrder) (ha : a ∈ cluster.leafOrder) :
    annotated.tree.depthFrom z x = annotated.tree.depthFrom z a := by
  induction annotated generalizing path with
  | leaf label => cases path <;> simp [attachmentAt] at found
  | branch left right ihl ihr =>
      change (left.tree.leafOrder ++ right.tree.leafOrder).Nodup at unique
      simp only [skeleton, PlaneTree.leafOrder, List.mem_append] at zProtected
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · have inside : left.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨xLeft, aLeft⟩ := attachment_labels inside hx ha
            by_cases zLeft : z ∈ left.skeleton.leafOrder
            · have equal := ihl inside (List.nodup_append.mp unique).1 zLeft
              simp [tree, PlaneTree.depthFrom, skeleton_label_mem zLeft, xLeft, aLeft, equal]
            · have zRight := skeleton_label_mem (zProtected.resolve_left zLeft)
              have zAway := not_mem_left_of_nodup_right unique zRight
              have xAway := not_mem_right_of_nodup_left unique xLeft
              have aAway := not_mem_right_of_nodup_left unique aLeft
              simp [tree, PlaneTree.depthFrom, zAway, xAway, aAway]
          · have inside : right.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨xRight, aRight⟩ := attachment_labels inside hx ha
            by_cases zRight : z ∈ right.skeleton.leafOrder
            · have equal := ihr inside (List.nodup_append.mp unique).2.1 zRight
              have zAway := not_mem_left_of_nodup_right unique (skeleton_label_mem zRight)
              simp [tree, PlaneTree.depthFrom, zAway, xRight, aRight, equal]
            · have zLeft := skeleton_label_mem (zProtected.resolve_right zRight)
              have xAway := not_mem_left_of_nodup_right unique xRight
              have aAway := not_mem_left_of_nodup_right unique aRight
              simp [tree, PlaneTree.depthFrom, zLeft, xAway, aAway]
  | attach before stored main ih =>
      change z ∈ main.skeleton.leafOrder at zProtected
      have zInside := skeleton_label_mem zProtected
      cases path with
      | nil =>
          simp only [attachmentAt, Option.some.injEq, Prod.mk.injEq] at found
          rw [← found.2] at zOutside
          exact (zOutside zProtected).elim
      | cons direction tail =>
          cases direction
          · have inside : main.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨xInside, aInside⟩ := attachment_labels inside hx ha
            cases before
            · change (main.tree.leafOrder ++ stored.leafOrder).Nodup at unique
              have equal := ih inside (List.nodup_append.mp unique).1 zProtected
              simp [tree, PlaneTree.depthFrom, zInside, xInside, aInside, equal]
            · change (stored.leafOrder ++ main.tree.leafOrder).Nodup at unique
              have equal := ih inside (List.nodup_append.mp unique).2.1 zProtected
              have zAway := not_mem_left_of_nodup_right unique zInside
              simp [tree, PlaneTree.depthFrom, zAway, xInside, aInside, equal]
          · simp [attachmentAt] at found

/-- Boundary positions of a bush's kept cluster, numbered by kept leaves before it. -/
def gapBounds : ProtectedTree → (AttachmentAddress → Bool) → AttachmentAddress → Option (Nat × Nat)
  | .branch left right, bits, false :: tail =>
      let offset := if bits [] then right.skeleton.leafOrder.length else 0
      (left.gapBounds (childBits bits false) tail).map (fun p => (offset + p.1, offset + p.2))
  | .branch left right, bits, true :: tail =>
      let offset := if bits [] then 0 else left.skeleton.leafOrder.length
      (right.gapBounds (childBits bits true) tail).map (fun p => (offset + p.1, offset + p.2))
  | .attach _ _ main, _, [] => some (0, main.skeleton.leafOrder.length)
  | .attach _ _ main, bits, false :: tail => main.gapBounds (childBits bits false) tail
  | _, _, _ => none

private theorem mem_frontiers_fork {left right : PlaneTree} {order : List Nat} :
    order ∈ (PlaneTree.fork left right).frontiers ↔
      ∃ a ∈ left.frontiers, ∃ b ∈ right.frontiers, a ++ b = order ∨ b ++ a = order := by
  change order ∈
    ((left.frontiers ×ˢ right.frontiers).image (fun p => p.1 ++ p.2) ∪
     (left.frontiers ×ˢ right.frontiers).image (fun p => p.2 ++ p.1)) ↔ _
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨a, b⟩, hmem, hp⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
      exact ⟨a, ha, b, hb, Or.inl hp⟩
    · obtain ⟨⟨a, b⟩, hmem, hp⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
      exact ⟨a, ha, b, hb, Or.inr hp⟩
  · rintro ⟨a, ha, b, hb, hp | hp⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hp⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hp⟩))

theorem protectedOrder_mem_frontiers (tree : ProtectedTree) (bits : AttachmentAddress → Bool) :
    tree.protectedOrder bits ∈ tree.skeleton.frontiers := by
  induction tree generalizing bits with
  | leaf a => simp [protectedOrder, skeleton, PlaneTree.frontiers]
  | branch left right ihl ihr =>
      apply mem_frontiers_fork.mpr
      refine ⟨_, ihl (childBits bits false), _, ihr (childBits bits true), ?_⟩
      by_cases flip : bits [] = true
      · exact Or.inr (by simp [protectedOrder, flip])
      · exact Or.inl (by simp [protectedOrder, flip])
  | attach before bush main ih => exact ih (childBits bits false)

theorem exists_protectedOrder (tree : ProtectedTree) {order : List Nat}
    (admissible : order ∈ tree.skeleton.frontiers) :
    ∃ bits : AttachmentAddress → Bool, tree.protectedOrder bits = order := by
  induction tree generalizing order with
  | leaf a =>
      have eq : order = [a] := by simpa [skeleton, PlaneTree.frontiers] using admissible
      exact ⟨fun _ => false, eq.symm⟩
  | attach before bush main ih =>
      obtain ⟨bits, eq⟩ := ih admissible
      exact ⟨makeBits false bits (fun _ => false), by simpa [protectedOrder] using eq⟩
  | branch left right ihl ihr =>
      obtain ⟨a, ha, b, hb, eq | eq⟩ := mem_frontiers_fork.mp admissible
      · obtain ⟨abits, ar⟩ := ihl ha
        obtain ⟨bbits, br⟩ := ihr hb
        exact ⟨makeBits false abits bbits, by simpa [protectedOrder, makeBits, ar, br] using eq⟩
      · obtain ⟨abits, ar⟩ := ihl ha
        obtain ⟨bbits, br⟩ := ihr hb
        exact ⟨makeBits true abits bbits, by simpa [protectedOrder, makeBits, ar, br] using eq⟩

theorem render_mem_frontiers (tree : ProtectedTree) (branches sides : AttachmentAddress → Bool) :
    tree.render branches sides ∈ tree.tree.frontiers := by
  induction tree generalizing branches sides with
  | leaf a => simp [render, tree, PlaneTree.frontiers]
  | branch left right ihl ihr =>
      apply mem_frontiers_fork.mpr
      refine ⟨_, ihl (childBits branches false) (childBits sides false), _,
        ihr (childBits branches true) (childBits sides true), ?_⟩
      by_cases flip : branches [] = true
      · exact Or.inr (by simp [render, flip])
      · exact Or.inl (by simp [render, flip])
  | attach before bush main ih =>
      have inside := ih (childBits branches false) (childBits sides false)
      have outside := bush.leafOrder_mem_frontiers
      cases before
      · apply mem_frontiers_fork.mpr
        refine ⟨_, inside, _, outside, ?_⟩
        by_cases flip : sides [] = true
        · exact Or.inr (by simp [render, flip])
        · exact Or.inl (by simp [render, flip])
      · apply mem_frontiers_fork.mpr
        refine ⟨_, outside, _, inside, ?_⟩
        by_cases flip : sides [] = true
        · exact Or.inl (by simp [render, flip])
        · exact Or.inr (by simp [render, flip])

theorem render_filter {tree : ProtectedTree} {kept : Finset Nat} (valid : tree.Valid kept)
    (branches sides : AttachmentAddress → Bool) :
    (tree.render branches sides).filter (fun a => decide (a ∈ kept)) = tree.protectedOrder branches := by
  induction tree generalizing branches sides with
  | leaf a => simpa [Valid, render, protectedOrder] using valid
  | branch left right ihl ihr =>
      have vl := valid.1
      have vr := valid.2
      by_cases flip : branches [] = true <;>
        simp [render, protectedOrder, flip, List.filter_append, ihl vl, ihr vr]
  | attach before bush main ih =>
      have empty : bush.leafOrder.filter (fun a => decide (a ∈ kept)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have h := List.mem_filter.mp ha
        exact valid.1 a h.1 (by simpa using h.2)
      by_cases flip : sides [] = true <;>
        simp [render, protectedOrder, flip, List.filter_append, empty, ih valid.2]

theorem protectedOrder_length (tree : ProtectedTree) (bits : AttachmentAddress → Bool) :
    (tree.protectedOrder bits).length = tree.skeleton.leafOrder.length :=
  (PlaneTree.mem_frontiers_perm (tree.protectedOrder_mem_frontiers bits)).length_eq

/-- The two gaps bound exactly one contiguous occurrence of the cluster's protected labels. -/
def ClusterAtBounds (order : List Nat) (cluster : PlaneTree) (bounds : Nat × Nat) : Prop :=
  ∃ pre middle post, order = pre ++ middle ++ post ∧ middle.Perm cluster.leafOrder ∧
    bounds = (pre.length, pre.length + middle.length)

private theorem ClusterAtBounds.prepend {order : List Nat} {cluster : PlaneTree} {bounds : Nat × Nat}
    (facts : ClusterAtBounds order cluster bounds) (prior : List Nat) :
    ClusterAtBounds (prior ++ order) cluster (prior.length + bounds.1, prior.length + bounds.2) := by
  obtain ⟨pre, middle, post, eq, perm, rfl⟩ := facts
  exact ⟨prior ++ pre, middle, post, by rw [eq]; simp [List.append_assoc], perm,
    by simp [Nat.add_assoc]⟩

private theorem ClusterAtBounds.append {order : List Nat} {cluster : PlaneTree} {bounds : Nat × Nat}
    (facts : ClusterAtBounds order cluster bounds) (after : List Nat) :
    ClusterAtBounds (order ++ after) cluster bounds := by
  obtain ⟨pre, middle, post, eq, perm, boundsEq⟩ := facts
  exact ⟨pre, middle, post ++ after, by rw [eq]; simp [List.append_assoc], perm, boundsEq⟩

theorem cluster_at_gap_bounds {tree : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : tree.attachmentAt path = some (bush, cluster))
    (branches : AttachmentAddress → Bool) {bounds : Nat × Nat}
    (exactBounds : tree.gapBounds branches path = some bounds) :
    ClusterAtBounds (tree.protectedOrder branches) cluster bounds := by
  induction tree generalizing path branches bounds with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · cases localBounds : left.gapBounds (childBits branches false) tail with
            | none => simp [gapBounds, localBounds] at exactBounds
            | some localGap =>
                have facts := ihl (by simpa [attachmentAt] using found) (childBits branches false) localBounds
                by_cases flip : branches [] = true
                · have eq : (right.skeleton.leafOrder.length + localGap.1,
                        right.skeleton.leafOrder.length + localGap.2) = bounds := by
                    simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  simpa [protectedOrder, flip, protectedOrder_length] using
                    facts.prepend (right.protectedOrder (childBits branches true))
                · have eq : localGap = bounds := by simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  simpa [protectedOrder, flip] using facts.append (right.protectedOrder (childBits branches true))
          · cases localBounds : right.gapBounds (childBits branches true) tail with
            | none => simp [gapBounds, localBounds] at exactBounds
            | some localGap =>
                have facts := ihr (by simpa [attachmentAt] using found) (childBits branches true) localBounds
                by_cases flip : branches [] = true
                · have eq : localGap = bounds := by simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  simpa [protectedOrder, flip] using facts.append (left.protectedOrder (childBits branches false))
                · have eq : (left.skeleton.leafOrder.length + localGap.1,
                        left.skeleton.leafOrder.length + localGap.2) = bounds := by
                    simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  simpa [protectedOrder, flip, protectedOrder_length] using
                    facts.prepend (left.protectedOrder (childBits branches false))
  | attach before stored main ih =>
      cases path with
      | nil =>
          simp only [attachmentAt, Option.some.injEq, Prod.mk.injEq] at found
          rcases found with ⟨bushEq, clusterEq⟩
          subst cluster
          have eq : (0, main.skeleton.leafOrder.length) = bounds := by simpa [gapBounds] using exactBounds
          subst bounds
          let word := main.protectedOrder (childBits branches false)
          have perm := PlaneTree.mem_frontiers_perm (main.protectedOrder_mem_frontiers (childBits branches false))
          exact ⟨[], word, [], by simp [protectedOrder, word], perm, by simp [word, protectedOrder_length]⟩
      | cons direction tail =>
          cases direction
          · exact ih (by simpa [attachmentAt] using found) (childBits branches false)
              (by simpa [gapBounds] using exactBounds)
          · simp [attachmentAt] at found

theorem ClusterAtBounds.cluster_is_slice {order : List Nat} {cluster : PlaneTree} {bounds : Nat × Nat}
    (facts : ClusterAtBounds order cluster bounds) :
    ((order.drop bounds.1).take (bounds.2 - bounds.1)).Perm cluster.leafOrder := by
  obtain ⟨pre, middle, post, rfl, perm, rfl⟩ := facts
  simpa [List.append_assoc, List.drop_left, List.take_left] using perm

private theorem leafOrder_length_pos (tree : PlaneTree) : 0 < tree.leafOrder.length := by
  induction tree with
  | leaf a => simp [PlaneTree.leafOrder]
  | fork left right ihl ihr => simp only [PlaneTree.leafOrder, List.length_append]; omega

/-- A bush at the full protected cluster is shallower, relative to a protected anchor,
than every bush at a proper protected cluster. -/
theorem depth_other_gt_full_attachment {tree : ProtectedTree} {fullPath otherPath : AttachmentAddress}
    {fullBush fullCluster otherBush otherCluster : PlaneTree}
    (full : tree.attachmentAt fullPath = some (fullBush, fullCluster))
    (other : tree.attachmentAt otherPath = some (otherBush, otherCluster))
    (unique : tree.tree.leafOrder.Nodup) {z x : Nat} (hz : z ∈ fullCluster.leafOrder)
    (hx : x ∈ otherBush.leafOrder)
    (containsAll : ∀ a ∈ tree.skeleton.leafOrder, a ∈ fullCluster.leafOrder)
    (proper : ∃ a ∈ tree.skeleton.leafOrder, a ∉ otherCluster.leafOrder) :
    fullPath.length < tree.tree.depthFrom z x := by
  by_cases zOther : z ∈ otherCluster.leafOrder
  · obtain ⟨a, aProtected, aOutside⟩ := proper
    have above := (depth_to_protected_at_attachment full unique hz aProtected).1 (containsAll a aProtected)
    have below := (depth_to_protected_at_attachment other unique zOther aProtected).2 aOutside
    rw [depthFrom_attachment other unique hx zOther]
    omega
  · obtain ⟨a, aInside⟩ := List.exists_mem_of_length_pos (leafOrder_length_pos otherCluster)
    have aProtected := cluster_label_mem_skeleton other aInside
    have deeper := (depth_to_protected_at_attachment full unique hz aProtected).1 (containsAll a aProtected)
    have equal := depthFrom_eq_of_outside_attachment other unique (cluster_label_mem_skeleton full hz)
      zOther hx aInside
    rwa [equal]

/-- A bush at the cluster consisting of the anchor alone is deeper than any bush whose
cluster contains a different protected leaf. -/
theorem depth_other_lt_singleton_attachment {tree : ProtectedTree} {singlePath otherPath : AttachmentAddress}
    {singleBush singleCluster otherBush otherCluster : PlaneTree}
    (single : tree.attachmentAt singlePath = some (singleBush, singleCluster))
    (other : tree.attachmentAt otherPath = some (otherBush, otherCluster))
    (unique : tree.tree.leafOrder.Nodup) {z x : Nat} (hz : z ∈ singleCluster.leafOrder)
    (hx : x ∈ otherBush.leafOrder) (singleton : ∀ a ∈ singleCluster.leafOrder, a = z)
    (containsOther : ∃ a ∈ otherCluster.leafOrder, a ≠ z) :
    tree.tree.depthFrom z x < singlePath.length := by
  obtain ⟨a, aInOther, aDifferent⟩ := containsOther
  have aProtected := cluster_label_mem_skeleton other aInOther
  have aOutside : a ∉ singleCluster.leafOrder := fun h => aDifferent (singleton a h)
  have below := (depth_to_protected_at_attachment single unique hz aProtected).2 aOutside
  by_cases zOther : z ∈ otherCluster.leafOrder
  · have above := (depth_to_protected_at_attachment other unique zOther aProtected).1 aInOther
    rw [depthFrom_attachment other unique hx zOther]
    omega
  · have equal := depthFrom_eq_of_outside_attachment other unique (cluster_label_mem_skeleton single hz)
      zOther hx aInOther
    rwa [equal]

theorem gapBounds_exists {tree : ProtectedTree} {path : AttachmentAddress} {bush : PlaneTree}
    (found : tree.bushAt path = some bush) (branches : AttachmentAddress → Bool) :
    ∃ bounds, tree.gapBounds branches path = some bounds ∧ bounds.1 < bounds.2 := by
  induction tree generalizing path branches with
  | leaf a => cases path <;> simp [bushAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [bushAt] at found
      | cons direction tail =>
          cases direction
          · obtain ⟨gap, localBounds, lt⟩ := ihl (by simpa [bushAt] using found) (childBits branches false)
            let offset := if branches [] then right.skeleton.leafOrder.length else 0
            exact ⟨(offset + gap.1, offset + gap.2), by simp [gapBounds, localBounds, offset],
              Nat.add_lt_add_left lt offset⟩
          · obtain ⟨gap, localBounds, lt⟩ := ihr (by simpa [bushAt] using found) (childBits branches true)
            let offset := if branches [] then 0 else left.skeleton.leafOrder.length
            exact ⟨(offset + gap.1, offset + gap.2), by simp [gapBounds, localBounds, offset],
              Nat.add_lt_add_left lt offset⟩
  | attach before stored main ih =>
      cases path with
      | nil => exact ⟨(0, main.skeleton.leafOrder.length), rfl, leafOrder_length_pos _⟩
      | cons direction tail =>
          cases direction
          · exact ih (by simpa [bushAt] using found) (childBits branches false)
          · simp [bushAt] at found

/-- The bush is contiguous, and precisely `gap` kept leaves occur before it. -/
def BushInGap (kept : Finset Nat) (layout : List Nat) (bush : PlaneTree) (gap : Nat) : Prop :=
  ∃ pre suffix, layout = pre ++ bush.leafOrder ++ suffix ∧
    (pre.filter (fun a => decide (a ∈ kept))).length = gap

private theorem BushInGap.prepend {kept : Finset Nat} {layout : List Nat} {bush : PlaneTree} {gap : Nat}
    (placed : BushInGap kept layout bush gap) (prior : List Nat) :
    BushInGap kept (prior ++ layout) bush ((prior.filter (fun a => decide (a ∈ kept))).length + gap) := by
  obtain ⟨pre, suffix, eq, count⟩ := placed
  exact ⟨prior ++ pre, suffix, by rw [eq]; simp [List.append_assoc],
    by simp [List.filter_append, count]⟩

private theorem BushInGap.append {kept : Finset Nat} {layout : List Nat} {bush : PlaneTree} {gap : Nat}
    (placed : BushInGap kept layout bush gap) (after : List Nat) :
    BushInGap kept (layout ++ after) bush gap := by
  obtain ⟨pre, suffix, eq, count⟩ := placed
  exact ⟨pre, suffix ++ after, by rw [eq]; simp [List.append_assoc], count⟩

theorem render_places_bush {tree : ProtectedTree} {kept : Finset Nat} (valid : tree.Valid kept)
    {path : AttachmentAddress} {bush : PlaneTree} (found : tree.bushAt path = some bush)
    (branches sides : AttachmentAddress → Bool) {bounds : Nat × Nat}
    (exactBounds : tree.gapBounds branches path = some bounds) :
    BushInGap kept (tree.render branches sides) bush (if sides path then bounds.1 else bounds.2) := by
  induction tree generalizing path branches sides bounds with
  | leaf a => cases path <;> simp [bushAt] at found
  | branch left right ihl ihr =>
      cases path with
      | nil => simp [bushAt] at found
      | cons direction tail =>
          cases direction
          · cases localBounds : left.gapBounds (childBits branches false) tail with
            | none => simp [gapBounds, localBounds] at exactBounds
            | some localGap =>
                have placed := ihl valid.1 (by simpa [bushAt] using found)
                  (childBits branches false) (childBits sides false) localBounds
                by_cases flip : branches [] = true
                · have eq : (right.skeleton.leafOrder.length + localGap.1,
                        right.skeleton.leafOrder.length + localGap.2) = bounds := by
                    simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  have addition := placed.prepend (right.render (childBits branches true) (childBits sides true))
                  rw [render_filter valid.2, protectedOrder_length] at addition
                  by_cases chosen : sides (false :: tail) = true <;>
                    simpa [render, flip, childBits, chosen] using addition
                · have eq : localGap = bounds := by
                    simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  by_cases chosen : sides (false :: tail) = true <;>
                    simpa [render, flip, childBits, chosen] using
                      placed.append (right.render (childBits branches true) (childBits sides true))
          · cases localBounds : right.gapBounds (childBits branches true) tail with
            | none => simp [gapBounds, localBounds] at exactBounds
            | some localGap =>
                have placed := ihr valid.2 (by simpa [bushAt] using found)
                  (childBits branches true) (childBits sides true) localBounds
                by_cases flip : branches [] = true
                · have eq : localGap = bounds := by
                    simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  by_cases chosen : sides (true :: tail) = true <;>
                    simpa [render, flip, childBits, chosen] using
                      placed.append (left.render (childBits branches false) (childBits sides false))
                · have eq : (left.skeleton.leafOrder.length + localGap.1,
                        left.skeleton.leafOrder.length + localGap.2) = bounds := by
                    simpa [gapBounds, flip, localBounds] using exactBounds
                  subst bounds
                  have addition := placed.prepend (left.render (childBits branches false) (childBits sides false))
                  rw [render_filter valid.1, protectedOrder_length] at addition
                  by_cases chosen : sides (true :: tail) = true <;>
                    simpa [render, flip, childBits, chosen] using addition
  | attach before stored main ih =>
      cases path with
      | nil =>
          have eqBush : stored = bush := by simpa [bushAt] using found
          have eqBounds : (0, main.skeleton.leafOrder.length) = bounds := by
            simpa [gapBounds] using exactBounds
          subst bush
          subst bounds
          by_cases chosen : sides [] = true
          · exact ⟨[], main.render (childBits branches false) (childBits sides false),
              by simp [render, chosen], by simp [chosen]⟩
          · exact ⟨main.render (childBits branches false) (childBits sides false), [],
              by simp [render, chosen], by simp [chosen, render_filter valid.2, protectedOrder_length]⟩
      | cons direction tail =>
          cases direction
          · have placed := ih valid.2 (by simpa [bushAt] using found)
              (childBits branches false) (childBits sides false) (by simpa [gapBounds] using exactBounds)
            by_cases chosen : sides [] = true
            · have empty : stored.leafOrder.filter (fun a => decide (a ∈ kept)) = [] := by
                apply List.eq_nil_iff_forall_not_mem.mpr
                intro a ha
                have h := List.mem_filter.mp ha
                exact valid.1 a h.1 (by simpa using h.2)
              by_cases pathSide : sides (false :: tail) = true <;>
                simpa [render, chosen, childBits, empty, pathSide] using placed.prepend stored.leafOrder
            · by_cases pathSide : sides (false :: tail) = true <;>
                simpa [render, chosen, childBits, pathSide] using placed.append stored.leafOrder
          · simp [bushAt] at found

/-- Fix any admissible kept order. Every assignment of sides to the bushes is realized
simultaneously, and every bush uses the selected endpoint of its own cluster. -/
theorem fixed_order_all_bush_sides {tree : ProtectedTree} {kept : Finset Nat} (valid : tree.Valid kept)
    {order : List Nat} (admissible : order ∈ tree.skeleton.frontiers) :
    ∃ branches : AttachmentAddress → Bool, ∀ sides : AttachmentAddress → Bool,
      let layout := tree.render branches sides
      layout ∈ tree.tree.frontiers ∧ layout.filter (fun a => decide (a ∈ kept)) = order ∧
      ∀ path bush, tree.bushAt path = some bush →
        ∃ bounds, tree.gapBounds branches path = some bounds ∧ bounds.1 < bounds.2 ∧
          BushInGap kept layout bush (if sides path then bounds.1 else bounds.2) := by
  obtain ⟨branches, selected⟩ := tree.exists_protectedOrder admissible
  refine ⟨branches, fun sides => ⟨tree.render_mem_frontiers branches sides, ?_, ?_⟩⟩
  · rw [render_filter valid, selected]
  · intro path bush found
    obtain ⟨bounds, exactBounds, lt⟩ := gapBounds_exists found branches
    exact ⟨bounds, exactBounds, lt, render_places_bush valid found branches sides exactBounds⟩

end ProtectedTree

namespace PlaneTree

/-- Annotate every parent with exactly one kept child. -/
def protect (kept : Finset Nat) : PlaneTree → Option ProtectedTree
  | .leaf a => if a ∈ kept then some (.leaf a) else none
  | .fork left right =>
      match left.protect kept, right.protect kept with
      | some a, some b => some (.branch a b)
      | some a, none => some (.attach false right a)
      | none, some b => some (.attach true left b)
      | none, none => none

private theorem no_protected_of_prune_none {kept : Finset Nat} {tree : PlaneTree}
    (empty : tree.prune kept = none) : ∀ a ∈ tree.leafOrder, a ∉ kept := by
  have filtered : tree.leafOrder.filter (fun a => decide (a ∈ kept)) = [] := by
    simpa [empty, emptyOrLeaves] using (tree.leafOrder_prune kept).symm
  intro a present retained
  have impossible : a ∈ tree.leafOrder.filter (fun a => decide (a ∈ kept)) :=
    List.mem_filter.mpr ⟨present, by simp [retained]⟩
  simp [filtered] at impossible

theorem protect_spec (tree : PlaneTree) (kept : Finset Nat) :
    match tree.protect kept with
    | none => tree.prune kept = none
    | some annotated => annotated.tree = tree ∧ tree.prune kept = some annotated.skeleton ∧
        annotated.Valid kept := by
  induction tree with
  | leaf a => by_cases h : a ∈ kept <;> simp [protect, prune, h, ProtectedTree.tree,
      ProtectedTree.skeleton, ProtectedTree.Valid]
  | fork left right ihl ihr =>
      cases pl : left.protect kept <;> cases pr : right.protect kept <;>
        rw [pl] at ihl <;> rw [pr] at ihr
      · simp [protect, prune, pl, pr, ihl, ihr]
      · obtain ⟨rflRight, rightPrune, rightValid⟩ := ihr
        simp [protect, prune, pl, pr, ihl, ProtectedTree.tree, rflRight, rightPrune,
          ProtectedTree.skeleton, ProtectedTree.Valid, rightValid]
        exact no_protected_of_prune_none ihl
      · obtain ⟨rflLeft, leftPrune, leftValid⟩ := ihl
        simp [protect, prune, pl, pr, ihr, ProtectedTree.tree, rflLeft, leftPrune,
          ProtectedTree.skeleton, ProtectedTree.Valid, leftValid]
        exact no_protected_of_prune_none ihr
      · obtain ⟨rflLeft, leftPrune, leftValid⟩ := ihl
        obtain ⟨rflRight, rightPrune, rightValid⟩ := ihr
        simp [protect, prune, pl, pr, ProtectedTree.tree, rflLeft, rflRight, leftPrune, rightPrune,
          ProtectedTree.skeleton, ProtectedTree.Valid, leftValid, rightValid]

end PlaneTree
end Tanglegrams
