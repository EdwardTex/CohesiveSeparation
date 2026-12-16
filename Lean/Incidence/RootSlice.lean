import RootPeel

namespace RootSlice
open RootPeel DeltaFamily
variable {A W : Type} {G : Table A W} {C D P : SetOf A} {x : A}

def reaches (G : Table A W) (x y : A) :=
  ∃ w, G.takes w x ∧ rest G w y

-- No path to a pin. The old bit is already sufficient.
theorem untouched (closed : ∀ x y, D x → reaches G x y → D y)
    (off : ∀ x, D x → ¬P x) (d : D x) :
    gfp (pin (step G) P) x ↔ gfp (step G) x := by
  constructor
  · intro u
    refine ⟨fun z => D z ∧ gfp (pin (step G) P) z,?_,d,u⟩
    rintro a ⟨p,q⟩
    obtain ⟨w,k,r⟩ := (sound (pinGrow (grow G) P) a q).resolve_left (off a p)
    exact ⟨w,k,fun b h => ⟨closed a b p ⟨w,k,h⟩,r b h⟩⟩
  rintro ⟨S,h,p⟩
  exact ⟨S,fun a q => .inr (h a q),p⟩

-- Solve one component with precomputed lower-component bits D.
def localOp (G : Table A W) (P C D : SetOf A) : Op A :=
  fun S a => C a ∧ (P a ∨ step G (fun y => ifC C S D y) a)
where
  ifC (C S D : SetOf A) (y : A) := (C y ∧ S y) ∨ (¬C y ∧ D y)

theorem restrict (ext : ∀ a b, C a → reaches G a b → ¬C b →
    (D b ↔ gfp (pin (step G) P) b)) (h : C x) :
    gfp (pin (step G) P) x ↔ gfp (localOp G P C D) x := by
  classical
  let L := gfp (pin (step G) P)
  constructor
  · intro u
    refine ⟨fun z => C z ∧ L z,?_,h,u⟩
    rintro a ⟨c,l⟩
    refine ⟨c,?_⟩
    rcases sound (pinGrow (grow G) P) a l with p|⟨w,r,d⟩
    · exact .inl p
    refine .inr ⟨w,r,fun b q => ?_⟩
    by_cases m : C b
    · exact .inl ⟨m,m,d b q⟩
    exact .inr ⟨m,(ext a b c ⟨w,r,q⟩ m).mpr (d b q)⟩
  rintro ⟨S,t,p⟩
  refine ⟨union S L,?_,.inl p⟩
  rintro a (s|l)
  · rcases t a s with ⟨c,u|⟨w,r,d⟩⟩
    · exact .inl u
    refine .inr ⟨w,r,fun b q => ?_⟩
    rcases d b q with ⟨_,y⟩|⟨m,y⟩
    · exact .inl y
    exact .inr ((ext a b c ⟨w,r,q⟩ m).mp y)
  exact pinGrow (grow G) P (fun _ z => .inr z) a (sound (pinGrow (grow G) P) a l)

def viable (G : Table A W) (D C : SetOf A) (w : W) :=
  ∀ b, rest G w b → ¬C b → D b

def next (G : Table A W) (P C D : SetOf A) (a b : A) :=
  C a ∧ ((P a ∧ b = a) ∨ ∃ w, G.takes w a ∧ viable G D C w ∧
    ((b = a ∧ ∀ t, rest G w t → ¬C t) ∨ (C b ∧ rest G w b)))

def serial (G : Table A W) (C : SetOf A) :=
  ∀ a w, C a → G.takes w a → ∀ b c, rest G w b → C b → rest G w c → C c → b = c

theorem linear (one : serial G C) :
    gfp (localOp G P C D) x ↔
      ∃ S : SetOf A, S x ∧ ∀ a, S a → ∃ b, next G P C D a b ∧ S b := by
  classical
  constructor
  · rintro ⟨S,h,p⟩
    refine ⟨S,p,fun a q => ?_⟩
    rcases h a q with ⟨c,t|⟨w,r,d⟩⟩
    · exact ⟨a,⟨c,.inl ⟨t,rfl⟩⟩,q⟩
    have v : viable G D C w := by
      intro b z m
      exact ((d b z).resolve_left (fun k => m k.1)).2
    by_cases u : ∃ b, rest G w b ∧ C b
    · obtain ⟨b,z,l⟩ := u
      exact ⟨b,⟨c,.inr ⟨w,r,v,.inr ⟨l,z⟩⟩⟩,((d b z).resolve_right (fun k => k.1 l)).2⟩
    exact ⟨a,⟨c,.inr ⟨w,r,v,.inl ⟨rfl,fun b z k => u ⟨b,z,k⟩⟩⟩⟩,q⟩
  rintro ⟨S,p,h⟩
  refine ⟨S,fun a q => ?_,p⟩
  obtain ⟨b,⟨c,t|⟨w,r,v,u⟩⟩,l⟩ := h a q
  · exact ⟨c,.inl t.1⟩
  refine ⟨c,.inr ⟨w,r,fun y z => ?_⟩⟩
  by_cases m : C y
  · rcases u with ⟨_,k⟩|⟨j,k⟩
    · exact absurd m (k y z)
    exact .inl ⟨m,(one a w c r b y k j z m) ▸ l⟩
  exact .inr ⟨m,v y z m⟩

end RootSlice
