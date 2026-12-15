import UniformChange

namespace FaceSquare
open DeltaFamily Cone UniformChange
variable {V : Type} {P S : SetOf V} {G : V → V → Prop} {a b x y : V} {n : Nat}

def only (G : V → V → Prop) (a x y : V) := ∀ z, G a z → z=x ∨ z=y

structure Law (P : SetOf V) (G : V → V → Prop) : Prop where
  sym : ∀ {a x}, G a x → G x a
  ends : ∀ {a x}, G a x → P x ∧ a ≠ x
  degree : ∀ a, P a → ∀ x, ∃ y, G a y ∧ y ≠ x
  opp : ∀ {a x y}, G a x → G a y → x ≠ y →
    ∃ b, b ≠ a ∧ G b x ∧ G b y ∧ only G b x y

theorem side (l : Law P G) (ax : G a x) (bx : G b x) (ab : a ≠ b)
    (o : only G b x y) : only G y a b := by
  obtain ⟨c,e,_,cb,s⟩ := l.opp (l.sym ax) (l.sym bx) ab
  rwa [show y=c from ((o c (l.sym cb)).resolve_left e).symm]

theorem square (l : Law P G) (ax : G a x) (ay : G a y) (xy : x ≠ y) :
    ∃ b, b ≠ a ∧ G b x ∧ G b y ∧ only G b x y ∧ only G a x y ∧ only G x a b ∧ only G y a b := by
  obtain ⟨b,e,bx,by',o⟩ := l.opp ax ay xy
  have v := side l ax bx (Ne.symm e) o
  have u := side l ay by' (Ne.symm e) (fun z g => (o z g).symm)
  refine ⟨b,e,bx,by',o,?_,u,v⟩
  intro c ac
  by_cases h : c=x
  · exact .inl h
  obtain ⟨t,d,tx,tc,_⟩ := l.opp ax ac (Ne.symm h)
  have k := (u t (l.sym tx)).resolve_left d
  exact o c (k ▸ tc)

theorem erase (s : size n S) (i : S a) : 0 < n ∧ size (n-1) (drop S a) := by
  cases n with
  | zero => exact (s.2 ⟨fun _ => a,fun _ => i,fun _ _ _ => by omega⟩).elim
  | succ n => exact ⟨by omega,reduce s i⟩

theorem multiple {S : SetOf V} {n : Nat} (l : Law P G) (s : size n S) (i : sub S P)
    (closed : ∀ a x, S a → G a x → S x) : n%4=0 := by
  by_cases z : n=0
  · simp [z]
  obtain ⟨f,p,_⟩ := s.1
  let a := f ⟨0,by omega⟩
  have u : S a := p _
  obtain ⟨x,ax,_⟩ := l.degree a (i _ u) a
  obtain ⟨y,ay,yx⟩ := l.degree a (i _ u) x
  obtain ⟨b,ba,bx,by',bo,ao,xo,yo⟩ := square l ax ay (Ne.symm yx)
  have v := closed _ _ u ax
  obtain ⟨h,r⟩ := erase s u
  obtain ⟨j,t⟩ := erase r (a:=b) ⟨closed _ _ v (l.sym bx),ba⟩
  obtain ⟨k,w⟩ := erase t (a:=x) ⟨⟨v,(l.ends (l.sym ax)).2⟩,(l.ends (l.sym bx)).2⟩
  obtain ⟨q,m⟩ := erase w (a:=y)
    ⟨⟨⟨closed _ _ u ay,(l.ends (l.sym ay)).2⟩,(l.ends (l.sym by')).2⟩,yx⟩
  have g := multiple l m (fun _ j => i _ j.1.1.1.1) (by
    rintro v z ⟨⟨⟨⟨j,na⟩,nb⟩,nx⟩,ny⟩ vz
    exact ⟨⟨⟨⟨closed _ _ j vz,fun e => (ao _ (e ▸ l.sym vz)).elim nx ny⟩,
      fun e => (bo _ (e ▸ l.sym vz)).elim nx ny⟩,
      fun e => (xo _ (e ▸ l.sym vz)).elim na nb⟩,
      fun e => (yo _ (e ▸ l.sym vz)).elim na nb⟩)
  omega
termination_by n
decreasing_by omega
end FaceSquare
