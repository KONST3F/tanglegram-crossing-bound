import Tanglegrams.Model
import Tanglegrams.ParityTree

/-! The tree of common leaf clusters, rooted at the full protected set. -/

namespace Tanglegrams
namespace PlaneTree

/-- Every set of labels that occurs below a vertex. -/
def clades : PlaneTree → Finset (Finset Nat)
  | .leaf a => {{a}}
  | .fork left right =>
      insert (leafOrder (.fork left right)).toFinset (left.clades ∪ right.clades)

theorem leafOrder_mem_clades (tree : PlaneTree) : tree.leafOrder.toFinset ∈ tree.clades := by
  cases tree <;> simp [clades, leafOrder]

theorem leafOrder_nonempty (tree : PlaneTree) : tree.leafOrder ≠ [] := by
  induction tree with
  | leaf a => simp [leafOrder]
  | fork left right hleft _ => simp [leafOrder, hleft]

theorem nonempty_of_mem_clades {tree : PlaneTree} {C : Finset Nat}
    (hC : C ∈ tree.clades) : C.Nonempty := by
  induction tree with
  | leaf a =>
      simp [clades] at hC
      simp [hC]
  | fork left right ihl ihr =>
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact Finset.nonempty_iff_ne_empty.mpr
          (fun he => leafOrder_nonempty _ ((List.toFinset_eq_empty_iff _).mp he))
      · exact (Finset.mem_union.mp hC).elim ihl ihr

theorem subset_leafOrder_of_mem_clades {tree : PlaneTree} {C : Finset Nat}
    (hC : C ∈ tree.clades) : C ⊆ tree.leafOrder.toFinset := by
  induction tree with
  | leaf a =>
      simp [clades] at hC
      simp [hC, leafOrder]
  | fork left right ihl ihr =>
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact Finset.Subset.rfl
      · intro a ha
        rcases Finset.mem_union.mp hC with hC | hC
        · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ihl hC ha)))
        · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp (ihr hC ha)))

theorem singleton_mem_clades {tree : PlaneTree} {a : Nat} (ha : a ∈ tree.leafOrder) :
    {a} ∈ tree.clades := by
  induction tree with
  | leaf b => simpa [clades, leafOrder] using ha
  | fork left right hl hr =>
      rw [leafOrder, List.mem_append] at ha
      exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (ha.imp hl hr))

/-- With distinct labels, two clades are nested or disjoint. -/
theorem clades_laminar {tree : PlaneTree} (hn : tree.leafOrder.Nodup)
    {A B : Finset Nat} (hA : A ∈ tree.clades) (hB : B ∈ tree.clades) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  induction tree with
  | leaf a =>
      simp [clades] at hA hB
      exact Or.inl (hA.trans hB.symm ▸ Finset.Subset.rfl)
  | fork left right hl hr =>
      obtain ⟨hlN, hrN, hneq⟩ := List.nodup_append.mp hn
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact Or.inr (Or.inl (subset_leafOrder_of_mem_clades hB))
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Or.inl (subset_leafOrder_of_mem_clades (Finset.mem_insert_of_mem hA))
      rcases Finset.mem_union.mp hA with hA | hA <;>
        rcases Finset.mem_union.mp hB with hB | hB
      · exact hl hlN hA hB
      · refine Or.inr (Or.inr (Finset.disjoint_left.mpr ?_))
        intro a ha hb
        exact hneq a (List.mem_toFinset.mp (subset_leafOrder_of_mem_clades hA ha))
          a (List.mem_toFinset.mp (subset_leafOrder_of_mem_clades hB hb)) rfl
      · refine Or.inr (Or.inr (Finset.disjoint_left.mpr ?_))
        intro a ha hb
        exact hneq a (List.mem_toFinset.mp (subset_leafOrder_of_mem_clades hB hb))
          a (List.mem_toFinset.mp (subset_leafOrder_of_mem_clades hA ha)) rfl
      · exact hr hrN hA hB

end PlaneTree

namespace Tanglegram

def commonClades (T : Tanglegram) : Finset (Finset Nat) :=
  T.left.clades ∩ T.right.clades

theorem labels_mem_commonClades (T : Tanglegram) : T.labels ∈ T.commonClades := by
  refine Finset.mem_inter.mpr ⟨T.left.leafOrder_mem_clades, ?_⟩
  change T.left.leafOrder.toFinset ∈ T.right.clades
  rw [T.sameLabels]
  exact T.right.leafOrder_mem_clades

abbrev CommonClade (T : Tanglegram) := {C : Finset Nat // C ∈ T.commonClades}

def cladeRoot (T : Tanglegram) : T.CommonClade :=
  ⟨T.labels, T.labels_mem_commonClades⟩

theorem clade_subset_root (T : Tanglegram) (C : T.CommonClade) : C.val ⊆ T.labels :=
  PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp C.property).1

private theorem commonClades_comparable_of_inter {T : Tanglegram}
    (A B : T.CommonClade) {a : Nat} (ha : a ∈ A.val) (hb : a ∈ B.val) :
    A.val ⊆ B.val ∨ B.val ⊆ A.val := by
  rcases PlaneTree.clades_laminar T.leftNodup
    (Finset.mem_inter.mp A.property).1 (Finset.mem_inter.mp B.property).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (Finset.disjoint_left.mp h ha hb).elim

/-- The unique immediate parent cluster is the least proper common supercluster. -/
theorem exists_least_superclade (T : Tanglegram) (C : T.CommonClade) (hC : C ≠ T.cladeRoot) :
    ∃ P : T.CommonClade, C.val ⊂ P.val ∧ ∀ Q : T.CommonClade, C.val ⊂ Q.val → P.val ⊆ Q.val := by
  classical
  let candidates := T.commonClades.filter (fun S => C.val ⊂ S)
  have rootCandidate : T.labels ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨T.labels_mem_commonClades,
      (T.clade_subset_root C).ssubset_of_ne (fun he => hC (Subtype.ext he))⟩
  let sizes := candidates.image Finset.card
  have hSizes : sizes.Nonempty := ⟨T.labels.card, Finset.mem_image_of_mem _ rootCandidate⟩
  obtain ⟨P, hP, hPmin⟩ := Finset.mem_image.mp (Finset.min'_mem sizes hSizes)
  obtain ⟨hPCommon, hPproper⟩ := Finset.mem_filter.mp hP
  refine ⟨⟨P, hPCommon⟩, hPproper, ?_⟩
  intro Q hQ
  have hQCandidate : Q.val ∈ candidates := Finset.mem_filter.mpr ⟨Q.property, hQ⟩
  have hCard : P.card ≤ Q.val.card :=
    hPmin ▸ Finset.min'_le sizes _ (Finset.mem_image_of_mem _ hQCandidate)
  obtain ⟨a, ha⟩ := PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp C.property).1
  rcases commonClades_comparable_of_inter ⟨P, hPCommon⟩ Q (hPproper.le ha) (hQ.le ha) with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hCard).ge

/-- Orientations of common clusters can be propagated from the full common cluster. -/
noncomputable def commonSplitTree (T : Tanglegram) : ParentTree T.CommonClade where
  root := T.cladeRoot
  parent := fun C => if h : C = T.cladeRoot then T.cladeRoot
    else Classical.choose (T.exists_least_superclade C h)
  depth := fun C => T.labels.card - C.val.card
  parent_depth_lt := by
    intro C h
    simp only [dite_eq_right h]
    have hlt : C.val.card < (Classical.choose (T.exists_least_superclade C h)).val.card :=
      Finset.card_lt_card (Classical.choose_spec (T.exists_least_superclade C h)).1
    have hparent := Finset.card_le_card
      (T.clade_subset_root (Classical.choose (T.exists_least_superclade C h)))
    omega

end Tanglegram
end Tanglegrams
