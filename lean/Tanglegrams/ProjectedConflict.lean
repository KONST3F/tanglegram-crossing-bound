import Tanglegrams.ThreeTracks
import Tanglegrams.TwoProtected

namespace Tanglegrams

namespace SplitAssembly

/-! Once a physical projection supplies the bushes on the three pendants, the
existence of their gap assignment follows from the actual two-leaf result. -/
theorem conflictProjection_of_two_clean {T R : Tanglegram} {kept : Finset Nat} {c d : Nat}
    (source : ProtectedPair T kept) (reduced : ProtectedPair R {c, d})
    (inside : ({c, d} : Finset Nat) ⊆ R.labels) (distinct : c ≠ d)
    (clean : ∀ a ∈ ({c, d} : Finset Nat), a ∉ R.dirtyLabels)
    (project : source.graph.Hom reduced.graph) (bridge : ProtectedPair.Unprotected R {c, d})
    {j k jAnchor kAnchor jTrack kTrack : source.BushVertex}
    (jAnchorLinked : source.graph.Linked j jAnchor) (kAnchorLinked : source.graph.Linked k kAnchor)
    (jTrackLinked : source.graph.Linked j jTrack) (kTrackLinked : source.graph.Linked k kTrack)
    (jMeetsBridge : atLabel reduced.graph bridge (project.bush jAnchor))
    (kMeetsBridge : atLabel reduced.graph bridge (project.bush kAnchor))
    (bridgeCluster : (reduced.clusterOf (.inl (reduced.graph.left bridge))).leafOrder.toFinset = {c, d})
    (jCluster : (reduced.clusterOf (project.bush jTrack)).leafOrder.toFinset = {c})
    (kCluster : (reduced.clusterOf (project.bush kTrack)).leafOrder.toFinset = {d}) :
    Nonempty (ConflictProjection source.graph j k) := by
  have size : ({c, d} : Finset Nat).card = 2 := Finset.card_pair_eq_two_iff.mpr distinct
  obtain ⟨bl, br, common, assigned⟩ := reduced.common_gaps_of_card_two inside clean size
  let identity : source.graph.Hom source.graph := ⟨id, id, id, fun _ => rfl, fun _ => rfl⟩
  have idBush (v : source.BushVertex) : identity.bush v = v := by cases v <;> rfl
  exact ⟨{
    MidLabel := ProtectedPair.Unprotected T kept
    MidLeft := source.left.BushAddress
    MidRight := source.right.BushAddress
    EndLabel := ProtectedPair.Unprotected R {c, d}
    EndLeft := reduced.left.BushAddress
    EndRight := reduced.right.BushAddress
    middle := source.graph
    reduced := reduced.graph
    restrict := identity
    forget := project
    bridge := bridge
    jAnchor := jAnchor
    jTrack := jTrack
    kAnchor := kAnchor
    kTrack := kTrack
    j_anchor_linked := jAnchorLinked
    k_anchor_linked := kAnchorLinked
    j_track_linked := jTrackLinked
    k_track_linked := kTrackLinked
    j_joins_bridge := by simpa only [idBush] using jMeetsBridge
    k_joins_bridge := by simpa only [idBush] using kMeetsBridge
    allowed := reduced.trackAllowed c d
    onTrack := reduced.onTrack c d
    excludes := reduced.track_excludes c d
    reduced_admits := reduced.track_admits_from_common_order inside distinct rfl bl br common assigned
    bridge_on_track_zero := reduced.onTrack_full bridgeCluster
    j_on_track_one := by simpa only [idBush] using reduced.onTrack_c distinct jCluster
    k_on_track_two := by simpa only [idBush] using reduced.onTrack_d distinct kCluster }⟩

end SplitAssembly
end Tanglegrams
