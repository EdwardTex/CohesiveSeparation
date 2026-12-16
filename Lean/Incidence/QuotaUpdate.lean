import DemandCycle

namespace QuotaUpdate
open DemandCycle DeltaFamily Cone

variable {V I : Type} {G H : System V I} {x u r : V} {K : SetOf V}

-- A directed insertion changes only the tail's local test.
def one (G H : System V I) (u : V) :=
  ∀ S v, v ≠ u → (step H S v ↔ step G S v)

theorem grow (ok : ∀ S, sub (step G S) (step H S)) : sub (live G) (live H) :=
  fun _ h => ⟨live G,fun y p => ok _ y (greatest y p),h⟩

theorem global (e : one G H u) :
    (∃ v, live H v ∧ ¬live G v) ↔ live H u ∧ ¬live G u := by
  classical
  refine ⟨?_,fun h => ⟨u,h⟩⟩
  rintro ⟨v,h,n⟩
  have must : live H u := by
    apply Classical.byContradiction
    intro no
    exact n ⟨live H,fun a p => (e _ _ (fun eq => no (eq ▸ p))).mp (greatest a p),h⟩
  refine ⟨must,?_⟩
  intro old
  have both : sub (live H) (live G) := by
    intro a s
    exact ⟨union (live G) (live H),by
      rintro z (q|q)
      · exact mono (fun _ k => Or.inl k) z (greatest z q)
      by_cases eq : z = u
      · subst z
        exact mono (fun _ k => Or.inl k) _ (greatest _ old)
      exact mono (fun _ k => Or.inr k) z ((e _ _ eq).mp (greatest z q)),Or.inr s⟩
  exact n (both _ h)

-- A closed downstream region with no changed test is already solved.
theorem unchanged (same : ∀ S v, K v → (step H S v ↔ step G S v))
    (closed : ∀ v, K v → ∀ i w, H.edge v i w → K w) :
    ∀ v, K v → live H v → live G v := by
  intro v kv p
  refine ⟨fun w => K w ∧ live H w,?_,kv,p⟩
  rintro a ⟨ha,pa⟩
  apply (same _ a ha).mp
  intro i
  exact BlockTools.mono (fun w h => ⟨h.1,closed a ha i w h.1,h.2⟩) (greatest a pa i)

theorem direct (retained : sub (live G) (live H))
    (known : ∀ i w, H.edge u i w → live H w → live G w) :
    live H u ↔ step H (live G) u := by
  constructor
  · intro p i
    exact BlockTools.mono (fun w h => ⟨h.1,known i w h.1 h.2⟩) (greatest u p i)
  · intro h
    have := mono retained _ h
    rw [fixed] at this
    exact this

-- K can be just the changed SCC. All outside dependencies of K must
-- already be known. The marked neighbour may be inside or outside K.
def rest (G H : System V I) (K : SetOf V) (x : V) :=
  fun w => live G w ∨ (K w ∧ w ≠ x ∧ live H w)

theorem exterior
    (off : ∀ v, K v → v ≠ x → ∀ i w, H.edge v i w → w ≠ x →
       G.edge v i w ∧ (K w ∨ (live H w → live G w)))
    (need : ∀ v, H.need v = G.need v)
    (copy : ∀ v, K v → v ≠ x → ∀ i, H.edge v i x → live H x →
      Many (G.need v i) (fun w => G.edge v i w ∧ rest G H K x w)) :
    ∀ v, K v → v ≠ x → live H v → live G v := by
  classical
  intro v kv ne p
  refine ⟨rest G H K x,?_,Or.inr ⟨kv,ne,p⟩⟩
  rintro a (old|⟨h,z,q⟩)
  · exact mono (fun _ l => Or.inl l) _ (greatest a old)
  intro i
  by_cases hit : H.edge a i x ∧ live H x
  · exact copy a h z i hit.1 hit.2
  have m := greatest a q i
  rw [need] at m
  apply BlockTools.mono _ m
  rintro w ⟨e,t⟩
  have diff : w ≠ x := by rintro rfl; exact hit ⟨e,t⟩
  obtain ⟨f,b|b⟩ := off a h z i w e diff
  · exact ⟨f,Or.inr ⟨b,diff,t⟩⟩
  · exact ⟨f,Or.inl (b t)⟩

theorem readPeer (sym : live H x ↔ live H r)
    (keep : live G r → live H r) (external : live H r → live G r) :
    live H x ↔ live G r := sym.trans ⟨external,keep⟩

end QuotaUpdate
