import RootPeel

namespace RootBudget
open Cone DeltaFamily RootPeel
variable {A W : Type} (G : Table A W) (k : Nat)

def enabled (S : SetOf A) (a : A) (w : W) := G.takes w a ∧ sub (G.face w) S
def test (S : SetOf A) (a : A) := Many k (enabled G S a)
def after := gfp (test G k)
def before (e : A) := gfp (fun S a => a ≠ e ∧ test G k S a)
def gain (e : A) := ∃ a, a ≠ e ∧ after G k a ∧ ¬before G k e a
def fresh (e : A) (w : W) := G.face w e

theorem mono : inc (test G k) :=
  fun h _ => BlockTools.mono (fun _ p => ⟨p.1,comp p.2 h⟩)

theorem contact {e : A} (h : gain G k e) :
    ∃ a w, a ≠ e ∧ ¬before G k e a ∧ enabled G (after G k) a w ∧ fresh G e w := by
  obtain ⟨a,n,p,d⟩ := h
  apply Classical.byContradiction
  intro no
  apply d
  let D := drop (after G k) e
  refine ⟨D,?_,p,n⟩
  rintro x ⟨u,i⟩
  refine ⟨i,?_⟩
  by_cases b : before G k e x
  · obtain ⟨T,t,q⟩ := b
    have le : sub T D := fun y r => ⟨⟨T,fun z g => (t z g).2,r⟩,(t y r).1⟩
    exact mono G k le x (t x q).2
  apply BlockTools.mono _ (sound (mono G k) x u)
  intro w r
  refine ⟨r.1,fun y v => ⟨r.2 y v,?_⟩⟩
  intro z
  subst y
  exact no ⟨x,w,i,b,r,v⟩

theorem budget {e : A} (h : gain G k e) : Many k (fresh G e) := by
  obtain ⟨_,_,_,_,r,v⟩ := contact G k h
  exact BlockTools.mono (fun w p => G.inside w e p.1) (sound (mono G k) e (r.2 e v))

theorem extra {e : A} (h : gain G k e)
    (one : ∀ w a, enabled G (after G k) a w → G.takes w e → a = e) :
    Many (k+1) (fresh G e) := by
  obtain ⟨a,w,i,_,r,v⟩ := contact G k h
  have n : ¬enabled G (after G k) e w := fun p => i (one w a r p.1)
  apply BlockTools.mono _ (BlockTools.addOne w (sound (mono G k) e (r.2 e v)) n)
  rintro z (rfl|p)
  · exact v
  exact G.inside z e p.1

end RootBudget
