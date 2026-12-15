import UniformChange

/- Suspend each graph edge over the same set of r-2 anchors.
   The ambient type includes all private vertices as isolated graph vertices. -/
namespace RankLift
open UniformChange DeltaFamily SilentCore Cone BlockTools
variable {V : Type} {r k K : Nat} {G R : Dig V} {D U : SetOf V} {x y z : V}
    {H X : Family V}

def edge (D : SetOf V) (x y : V) := put (put D x) y
theorem swap (D : SetOf V) (x y : V) : edge D x y = edge D y x := by
  funext u; apply propext; simp only [edge,put]; grind

theorem insertSize (a : size r D) (n : ¬D x) : size (r+1) (put D x) := by
  refine ⟨mono (fun _ p => p.symm) (addOne x a.1 n),fun h => a.2 ?_⟩
  exact mono (fun _ p => p.1.resolve_right p.2) (remove h x)

theorem rank (a : size r D) (p : ¬D x) (q : ¬D y) (n : x ≠ y) :
    size (r+2) (edge D x y) :=
  insertSize (insertSize a p) (fun t => q (t.resolve_right n.symm))

def back (D : SetOf V) (U : SetOf V) := ¬sub D U
def project (D : SetOf V) (X : Family V) : Dig V :=
  fun a b => ¬D a ∧ ¬D b ∧ a ≠ b ∧ X (edge D a b)

structure Frame (D : SetOf V) (H : Family V) (G : Dig V) (r K : Nat) : Prop where
  count : size r D
  read : project D H = G
  fill : ∀ x y z, G x y → G x z → G y z → clique (r+2) H (put (edge D x y) z)
  fixed : ∀ A, H A → back D A → size (r+2) A ∧
    Many K (witness (r+2) (fun B => H B ∧ back D B) A)

theorem symm (D : SetOf V) (H : Family V) : ∀ a b, project D H a b → project D H b a := by
  intro a b h
  exact ⟨h.2.1,h.1,h.2.2.1.symm,swap D a b ▸ h.2.2.2⟩

theorem faces (n : ¬D x) (l : witness (r+2) X (edge D x y) z)
    (s : size r D) : project D X x z := by
  have u : ¬D z := fun q => l.1 (.inl (.inl q))
  have t : x ≠ z := fun q => l.1 (.inl (.inr q.symm))
  exact ⟨n,u,t,l.2 _ (rank s n u t) (fun _ h => h.imp_left Or.inl)⟩

theorem down (f : Frame D H G r K) (g : good (r+2) k H X) :
    (∀ a b, project D X a b → G a b) ∧ ∀ a b, project D X a b → tri k (project D X) a b := by
  constructor
  · intro a b m
    rw [←f.read]
    exact ⟨m.1,m.2.1,m.2.2.1,(g _ m.2.2.2).2.1⟩
  intro a b m
  refine ⟨m,mono ?_ (g _ m.2.2.2).2.2⟩
  intro z w
  exact ⟨faces m.1 w f.count,faces m.2.1 (swap D a b ▸ w) f.count⟩

def keep (D : SetOf V) (H : Family V) (R : Dig V) : Family V :=
  fun A => H A ∧ (back D A ∨ ∃ x y, R x y ∧ A = edge D x y)

theorem threeFaces (p : ¬D x) (q : ¬D y) (n : x ≠ y) (s : size r D)
    (t : size (r+2) U) (a : sub D U) (b : sub U (put (edge D x y) z)) :
    U = edge D x y ∨ U = edge D x z ∨ U = edge D y z := by
  by_cases l : U x
  · by_cases h : U y
    · exact .inl (rigid (rank s p q n) t (by
        rintro i ((v|rfl)|rfl); exact a _ v; exact l; exact h)).symm
    have g : ¬put D x z := by
      intro w
      have m := insertSize s p
      have j : sub U (put D x) := by
        intro i u
        exact (b i u).elim (fun d => d.resolve_right (fun e => h (e ▸ u))) (fun e => e.symm ▸ w)
      exact m.2 (mono j t.1)
    exact .inr (.inl (rigid t (insertSize (insertSize s p) g)
      (fun i u => (b i u).imp_left (fun d => d.resolve_right (fun e => h (e ▸ u))))))
  · have j : sub U (edge D y z) := by
      intro i u
      have d := b i u
      simp only [edge,put] at *
      grind
    have g : ¬put D y z := by
      intro w
      exact (insertSize s q).2 (mono (fun i u => (j i u).elim id (fun e => e.symm ▸ w)) t.1)
    exact .inr (.inr (rigid t (insertSize (insertSize s q) g) j))

theorem up (f : Frame D H G r K) (b : k ≤ K) (inc : ∀ a b, R a b → G a b)
    (g : ∀ a b, R a b → tri k R a b) : good (r+2) k H (keep D H R) := by
  have read (a b) (h : R a b) : project D H a b := f.read.symm ▸ inc a b h
  rintro A ⟨p,e|⟨a,c,l,rfl⟩⟩
  · obtain ⟨s,m⟩ := f.fixed _ p e
    refine ⟨s,p,mono ?_ (weaken b m)⟩
    intro z h
    exact ⟨h.1,fun B t u => ⟨(h.2 B t u).1,.inl (h.2 B t u).2⟩⟩
  · obtain ⟨v,w,n,_⟩ := read _ _ l
    refine ⟨rank f.count v w n,p,mono ?_ (g _ _ l).2⟩
    rintro z ⟨j,o⟩
    have h := f.fill _ _ _ (inc _ _ l) (inc _ _ j) (inc _ _ o)
    refine ⟨?_,fun B t u => ⟨h B t u,?_⟩⟩
    · obtain ⟨_,x,y,_⟩ := read _ _ j
      have := (read _ _ o).2.2.1
      simp only [edge,put]; grind
    · by_cases d : sub D B
      · right
        rcases threeFaces v w n f.count t d u with eq|eq|eq
        · exact ⟨_,_,l,eq⟩
        · exact ⟨_,_,j,eq⟩
        · exact ⟨_,_,o,eq⟩
      exact .inl d

theorem transfer (f : Frame D H G r K) (b : k ≤ K)
    (p : ¬ D x) (q : ¬ D y) (n : x ≠ y) :
    level (r+2) H k (edge D x y) ↔ edgeAt G k x y := by
  constructor
  · rintro ⟨X,m,g⟩
    exact ⟨project D X,⟨p,q,n,m⟩,down f g⟩
  · rintro ⟨R,m,s,g⟩
    have u : project D H x y := f.read.symm ▸ s _ _ m
    exact ⟨_,⟨u.2.2.2,.inr ⟨x,y,m,rfl⟩⟩,up f b s g⟩
theorem shape (s : size r D) (m : size (r+2) U) (p : sub D U) :
    ∃ x y, ¬D x ∧ ¬D y ∧ x ≠ y ∧ U = edge D x y := by
  have l : Many 2 (fun x => U x ∧ ¬D x) :=
    outside s (by rw [Nat.add_comm]; exact m.1)
  obtain ⟨a,b,n⟩ := l
  have d : a 0 ≠ a 1 := fun h => (by decide : (0:Fin 2) ≠ 1) (n _ _ h)
  refine ⟨_,_,(b 0).2,(b 1).2,d,(rigid (rank s (b 0).2 (b 1).2 d) m ?_).symm⟩
  rintro i ((g|rfl)|rfl)
  · exact p i g
  · exact (b 0).1
  · exact (b 1).1

theorem high (f : Frame D H G r K) (b : K < k)
    (cap : ∀ a c, ¬edgeAt G (K+1) a c) :
    level (r+2) H k U ↔ level (r+2) (fun A => H A ∧ back D A) k U := by
  constructor
  · rintro ⟨X,m,g⟩
    refine ⟨X,m,fun A a => ⟨(g _ a).1,⟨(g _ a).2.1,?_⟩,(g _ a).2.2⟩⟩
    intro p
    obtain ⟨x,y,u,v,n,rfl⟩ := shape f.count (g _ a).1 p
    obtain ⟨l,t⟩ := down f g
    exact cap x y ⟨_,⟨u,v,n,a⟩,l,fun i j q => ⟨q,weaken b (t i j q).2⟩⟩
  · rintro ⟨X,m,g⟩
    exact ⟨X,m,fun A a => ⟨(g _ a).1,(g _ a).2.1.1,(g _ a).2.2⟩⟩

theorem background (f : Frame D H G r K) (b : k ≤ K) (p : H U) (a : back D U) :
    level (r+2) H k U := by
  refine ⟨fun A => H A ∧ back D A,⟨p,a⟩,?_⟩
  rintro A ⟨q,l⟩
  exact ⟨(f.fixed A q l).1,q,weaken b (f.fixed A q l).2⟩

end RankLift
