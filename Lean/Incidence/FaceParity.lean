import FacePairing

namespace FaceParity
open DeltaFamily FaceCount FaceProduct FaceBranch FaceSlope FacePairing FaceLink Cone
open FaceSquare (Law only)
open FaceCube (used)
open Mass (num)
variable {V : Type} {D : List V} {C F : Family V} {X Y A B U T : SetOf V}
  {w n d k q : Nat} {x y : V}

/-- If both neighbours could only be covered through A, a cover would
    contain no matching. Some fourth row must prevent this. -/
theorem opposite (t : Tight C) (au : adj C A U) (av : adj C A T) (ut : U ≠ T) :
    ∃ B, B ≠ A ∧ adj C B U ∧ adj C B T ∧ only (adj C) B U T := by
  let X := fun x => used C x ∧ (¬A x ∨ (U x ∧ T x))
  have a := (ends (sym au)).1
  have u := (ends au).1
  have v := (ends av).1
  have occ : occurs C X := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨Y,i,h,_⟩ := t.cover X (fun _ p => p.1) bad
    have miss (W) (r : C W) : ∃ x, Y x ∧ ¬W x := by
      apply Classical.byContradiction
      exact fun l => h.1 ⟨_,r,fun _ j => Classical.byContradiction fun e => l ⟨_,j,e⟩⟩
    obtain ⟨x,j,m⟩ := miss U u
    obtain ⟨y,p,l⟩ := miss T v
    have nx := (i x j).2.resolve_right (fun b => m b.1)
    have ny := (i y p).2.resolve_right (fun b => l b.2)
    have eq : y=x := Classical.byContradiction fun e => ny (h.2 x j A ⟨a,nx⟩ y ⟨p,e⟩)
    subst y
    exact (third t.few (i x j).1 ⟨u,m⟩ ⟨v,l⟩ ut (T:=A) ⟨a,nx⟩).elim au.1 av.1
  obtain ⟨B,b,s⟩ := occ
  have diff (W) (e : adj C A W) : W ≠ B := by
    obtain ⟨_,x,i,m,r⟩ := e
    exact fun h => r.2 (h.symm ▸ s _ ⟨i,.inl m.2⟩)
  have ub := diff _ au
  have tb := diff _ av
  obtain ⟨_,x,i,m,_⟩ := au
  have ba : B ≠ A := fun e => m.2 (e ▸ s _ ⟨i,.inl m.2⟩)
  have o : only (adj C) B U T := by
    rintro W ⟨bw,y,j,r,l⟩
    have force (K) (c : C K) (kb : K ≠ B) (p : ¬K y) : W=K :=
      ((third t.few j r l bw ⟨c,p⟩).resolve_left kb).symm
    by_cases f : U y
    · exact .inr (force T v tb (fun g => r.2 (s _ ⟨j,.inr ⟨f,g⟩⟩)))
    exact .inl (force U u ub f)
  obtain ⟨R,z,e⟩ := degree t b T
  obtain ⟨L,w,l⟩ := degree t b U
  exact ⟨B,ba,(o _ z).resolve_right e ▸ z,(o _ w).resolve_left l ▸ w,o⟩

theorem parity (g : Ground D) (her : hereditary F) (l : limit D (d+q) F)
    (h : bounded D w F) (hw : 2 ≤ w) (lt : w < d+k) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (c : cert D d (d+q) k F) (eq : 2*d+k=2*w)
    (tight : ¬Many (2*d+k+1) (maximal F)) : (2*d+k)%4=0 := by
  obtain ⟨m,r⟩ := FaceJump.structureAt g her l h hw lt hd hk c
  obtain ⟨_,_,s,few⟩ := r.resolve_left tight
  have t : Tight (maximal F) := by
    refine ⟨few,s.anti,BlockTools.weaken (by omega) m,?_⟩
    intro X i b
    have bad : ¬F X := fun f => b ⟨_,NetDelta.complete her g.all f⟩
    obtain ⟨Y,o,j,p⟩ := h _ bad
    refine ⟨Y,j,disjoint g few (eq ▸ m) o (comp j i) ?_⟩
    exact fun ⟨_,v,a⟩ => p (her _ _ a v.1)
  have law : Law (maximal F) (adj (maximal F)) :=
    ⟨sym,ends,fun _ => degree t,opposite t⟩
  exact FaceSquare.multiple law (n:=2*d+k) (S:=maximal F) ⟨m,tight⟩ (reflSub _) (fun _ _ _ e => (ends e).1)
end FaceParity
