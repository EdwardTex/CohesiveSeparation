import LinkQuery

namespace LinkPeel
open LinkCopy LinkRows LinkQuery DeltaFamily
variable {V : Type} {F G H : Shadow V} {ρ f : V → V} {x r : V} {R : SetOf V}

structure Rest (F : Shadow V) (R : SetOf V) : Prop where
  inside : ∀ a, R a → F.mem a
  clique : ∀ a b, R a → R b → a ≠ b → F.edge a b
  closed : ∀ a b, R a → F.mem b → ¬F.edge a b →
    (∀ i, R i → a ≠ i → F.edge b i) → b=a

def safe (R : SetOf V) (ρ : V → V) := ∀ i, R i → uniqueAt ρ i

theorem advance (p : Pull F G ρ) (e : Edit G H f x r)
    (s : second H x r) (c : Rest F R) (ok : safe R ρ) :
    safe R (ρ ∘ f) := by
  have isEdge : ∀ i j, R i → R j → i ≠ j → G.edge i j := by
    intro i j a b n
    rw [p.edge,(ok _ a _).mpr rfl,(ok _ b _).mpr rfl]
    exact c.clique _ _ a b n
  have off := incompatible (copied e)
  have noR : ¬ G.edge x r := fun z => off (e.keep _ _ z)
  have exclude : ¬R x := by
    intro a
    have u : G.mem x := (p.mem x).mpr (by rw [(ok _ a _).mpr rfl]; exact c.inside _ a)
    have active := (e.mem x).mp (e.keepMem _ u)
    rw [e.shift] at active
    have eq : ρ r = x := by
      refine c.closed _ _ a ((p.mem _).mp active) ?_ ?_
      · intro g
        apply noR
        rw [p.edge,(ok _ a _).mpr rfl]
        exact g
      intro j b n
      have g := (e.edge r j).mp ((copied e).2 j (e.keep _ _ (isEdge _ _ a b n)))
      rw [e.rest _ e.diff,e.rest _ n.symm,p.edge,(ok _ b _).mpr rfl] at g
      exact g
    exact e.diff ((ok _ a _).mp eq)
  have avoid : ¬R r := by
    intro a
    have act : G.mem r := (p.mem r).mpr (by rw [(ok _ a _).mpr rfl]; exact c.inside _ a)
    obtain ⟨y,l,k,g,h⟩ := s
    have b : G.mem y := by
      have z := (e.mem y).mp (g (e.keepMem _ act))
      rwa [e.rest _ l] at z
    have eq : ρ y = r := by
      refine c.closed _ _ a ((p.mem _).mp b) ?_ ?_
      · intro z
        have adj : G.edge r y := by
          rw [p.edge,(ok _ a _).mpr rfl]
          exact z
        exact H.strict _ (h y (e.keep _ _ adj))
      intro j d n
      have g' := (e.edge y j).mp (h j (e.keep _ _ (isEdge _ _ a d n)))
      have w : j ≠ x := fun v => exclude (v ▸ d)
      rw [e.rest _ l,e.rest _ w,p.edge,(ok _ d _).mpr rfl] at g'
      exact g'
    exact k ((ok _ a _).mp eq)
  intro a h i
  rw [Function.comp_apply,ok a h (f i)]
  by_cases d : i=x
  · subst i
    rw [e.shift]
    exact iff_of_false (fun l => avoid (l.symm ▸ h)) (fun l => exclude (l.symm ▸ h))
  rw [e.rest _ d]

theorem fixed (t : Trace F G ρ) (c : Rest F R) : safe R ρ := by
  induction t with
  | start => exact fun _ _ _ => Iff.rfl
  | step t e s ih => exact advance (invariant t).1 e s c ih

end LinkPeel
