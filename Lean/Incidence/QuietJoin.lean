import RelayJoin

namespace QuietJoin
open BlendUnit BlendScale RelayJoin
variable {V : Type} {a c z : V} {B F G : Edge V} {L : SetE V}

def across (B F G : Edge V) (x : V) := B x ∧ F x ∧ G x

structure Three (B F G : Edge V) (a c z : V) : Prop where
  ac : a ≠ c
  az : a ≠ z
  cz : c ≠ z
  left : across B F G a
  right : across B F G c
  last : across B F G z
  only : ∀ x, across B F G x → x = a ∨ x = c ∨ x = z

theorem rotate (h : Three B F G a c z) : Three F G B a c z := by
  have r : ∀ x, across B F G x → across F G B x :=
    fun _ t => ⟨t.2.1,t.2.2,t.1⟩
  exact ⟨h.ac,h.az,h.cz,r _ h.left,r _ h.right,r _ h.last,
    fun x t => h.only x ⟨t.2.2,t.1,t.2.1⟩⟩

theorem swap (h : Three B F G a c z) : Three B F G c a z := by
  refine ⟨h.ac.symm,h.cz,h.az,h.right,h.left,h.last,?_⟩
  intro x t
  rcases h.only x t with m|m|m
  · exact .inr (.inl m)
  · exact .inl m
  · exact .inr (.inr m)

theorem triangle (h : Three B F G a c z) :
    tri (drop B a) (drop F c) (drop G z) := by
  refine ⟨⟨z,⟨h.last.1,h.az.symm⟩,h.last.2.1,h.cz.symm⟩,
    ⟨a,⟨h.left.2.1,h.ac⟩,h.left.2.2,h.az⟩,
    ⟨c,⟨h.right.1,h.ac.symm⟩,h.right.2.2,h.cz⟩,?_⟩
  rintro ⟨x,d,e,f⟩
  exact (h.only x ⟨d.1,e.1,f.1⟩).elim d.2 (fun k => k.elim e.2 f.2)

theorem side (h : Three B F G a c z) (b : full L B) (f : full L F) (g : full L G)
    (paid : ∀ e, L e → e a → e c → hits L e) :
    ∀ e, facets B e → covered L e ∧ hits L e := by
  rintro _ ⟨i,t,rfl⟩
  refine ⟨⟨B,i,t,rfl,b⟩,?_⟩
  by_cases ia : i = a
  · subst i
    exact ⟨_,_,f c h.right.2.1,g z h.last.2.2,triangle h⟩
  by_cases ic : i = c
  · subst i
    exact ⟨_,_,f a h.left.2.1,g z h.last.2.2,triangle (swap h)⟩
  exact paid _ (b i t) ⟨h.left.1,Ne.symm ia⟩ ⟨h.right.1,Ne.symm ic⟩

def cluster (B F G : Edge V) : SetE V := fun e => facets B e ∨ facets F e ∨ facets G e

theorem join (h : Three B F G a c z) (b : full L B) (f : full L F) (g : full L G)
    (paid : ∀ e, L e → e a → e c → hits L e) :
    ∀ e, cluster B F G e → covered L e ∧ hits L e :=
  fun e t => t.elim (side h b f g paid e) (fun k =>
    k.elim (side (rotate h) f g b paid e) (side (rotate (rotate h)) g b f paid e))

end QuietJoin
