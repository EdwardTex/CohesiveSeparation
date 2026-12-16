import QuietHit
import RelayJoin

namespace FiveRead
open BlendUnit RelayJoin QuietHit
variable {V : Type} {A : SetE V} {B E : Edge V}

def put (A : SetE V) (E : Edge V) := BlendUnit.insert A E

def localSet (A : SetE V) (B : Edge V) : SetE V :=
  fun e => kept A e ∨ facets B e

def touch (A : SetE V) (B : Edge V) :=
  ∃ Y a c, full A Y ∧ MeetTwo B Y a c

def missing (A : SetE V) (B : Edge V) (e : Edge V) :=
  facets B e ∧ A e ∧ ¬kept A e

def many (A : SetE V) (B : Edge V) :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ missing A B x ∧ missing A B y ∧ missing A B z

def tight (A : SetE V) (B E : Edge V) :=
  ∀ e, kept (put A E) e → localSet A B e

structure Site (A : SetE V) (B E : Edge V) : Prop where
  edit : facets B E
  post : full (put A E) B
  unique : ∀ D, full (put A E) D → facets D E → D = B

def dichotomy (A : SetE V) (B E : Edge V) :=
  kept (put A E) E → tight A B E ∨ (touch A B ∧ many A B)

theorem available {L : SetE V} {e : Edge V} (k : kept L e) : L e := by
  obtain ⟨_,s,_,h⟩ := k
  exact s _ h

theorem preserve {e : Edge V} (k : kept A e) : kept (put A E) e := by
  obtain ⟨S,s,v,m⟩ := k
  exact ⟨S,fun x h => .inl (s x h),v,m⟩

theorem complete (site : Site A B E) (e : Edge V) (h : facets B e)
    (k : kept (put A E) E) : kept (put A E) e := by
  obtain ⟨D,i,u,v,w⟩ := (stable _ _ k).1
  have eq := site.unique D (fun j m => available (w _ m)) ⟨i,u,v⟩
  subst D
  obtain ⟨j,m,rfl⟩ := h
  exact w _ m

theorem read (site : Site A B E) (cert : dichotomy A B E) :
    kept (put A E) E ↔ touch A B ∨ feasible (localSet A B) := by
  constructor
  · intro k
    rcases cert k with t|h
    · right
      intro e m
      have a : kept (put A E) e := m.elim preserve (fun u => complete site e u k)
      exact ⟨extend t (stable _ e a).1,move t (stable _ e a).2⟩
    · exact .inl h.1
  · rintro (⟨Y,a,c,u,h⟩|v)
    · refine ⟨_,?_,joined h,.inl site.edit⟩
      rintro _ (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
      · exact site.post _ m
      · exact .inl (u _ m)
    · refine ⟨_,?_,v,.inr site.edit⟩
      rintro _ (k|⟨i,m,rfl⟩)
      · exact .inl (available k)
      · exact site.post _ m

theorem global (site : Site A B E) (cert : dichotomy A B E) :
    (∃ e, promoted A E e) ↔
    (touch A B ∨ feasible (localSet A B)) ∧ ∃ e, missing A B e := by
  constructor
  · rintro ⟨e,h⟩
    have k := usesEdit h
    refine ⟨(read site cert).mp k,?_⟩
    rcases cert k with t|⟨_,x,y,z,_,_,_,m,_⟩
    · exact ⟨e,(t _ h.2.2).resolve_left h.2.1,h.1,h.2.1⟩
    · exact ⟨x,m⟩
  · rintro ⟨u,e,m,v,w⟩
    exact ⟨e,v,w,complete site _ m ((read site cert).mpr u)⟩

theorem small (site : Site A B E) (cert : dichotomy A B E)
    (few : ¬many A B) (e : Edge V) :
    kept (put A E) e ↔ kept A e ∨
      (facets B e ∧ (touch A B ∨ feasible (localSet A B))) := by
  constructor
  · intro h
    by_cases o : kept A e
    · exact .inl o
    have k : kept (put A E) E := by
      rcases available h with u|rfl
      · exact usesEdit (show promoted A E e from ⟨u,o,h⟩)
      · exact h
    have t := (cert k).resolve_right (fun a => few a.2)
    exact .inr ⟨(t e h).resolve_left o,(read site cert).mp k⟩
  · rintro (o|⟨m,u⟩)
    · exact preserve o
    · exact complete site _ m ((read site cert).mpr u)

end FiveRead
