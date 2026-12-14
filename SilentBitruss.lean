import SilentTruss

/- Biadjacency matrix model. An active base edge has both off-diagonal entries.
   Two additional permanent butterflies per off-diagonal entry have been eliminated. -/
namespace SilentBitruss
open SilentCore
variable {V : Type}

structure Layout (G H K : Dig V) : Prop extends SilentTruss.Host G H where
  square : ∀ i j u v, H i j → H i v → H u j → H u v → i = u ∨ j = v
  subK : ∀ i j, K i j → H i j
  pair : ∀ i j, G i j ↔ K i j ∧ K j i

def Fly (S : Dig V) (i j : V) (z : V × V) :=
  i ≠ z.1 ∧ j ≠ z.2 ∧ S i z.2 ∧ S z.1 j ∧ S z.1 z.2

structure Stable (K S : Dig V) : Prop where
  sub : ∀ i j, S i j → i = j ∨ K i j
  center : ∀ i, S i i → Three (Fly S i i)
  cross : ∀ i j, i ≠ j → S i j → ∃ z, Fly S i j z

def High (K : Dig V) (i : V) := ∃ S, Stable K S ∧ S i i
variable {G H K S : Dig V} {i j : V}

theorem geometry (h : Layout G H K) (s : Stable K S) (m : S i j)
    {z : V × V} (f : Fly S i j z) : (i = j ∧ z.1 = z.2) ∨ (z.1 = j ∧ z.2 = i) := by
  rcases z with ⟨u,v⟩
  obtain ⟨a,b,p,q,r⟩ := f
  change i ≠ u at a
  change j ≠ v at b
  have aux : ∀ x y, S x y → x = y ∨ H x y :=
    fun x y d => (s.sub x y d).imp_right (h.subK x y)
  have free := h.free
  have sym := h.sym
  have square := h.square
  simp only
  have t := aux i j m
  have l := aux i v p
  have k := aux u j q
  have n := aux u v r
  by_cases eq : i = j
  · subst j
    left
    refine ⟨rfl,?_⟩
    exact n.resolve_right (free i u v ((sym _ _).mpr (k.resolve_left (Ne.symm a)))
      (l.resolve_left b))
  right
  have ij := t.resolve_left eq
  have uv : H u v := n.resolve_left (by
    intro e
    subst v
    exact free i u j (l.resolve_left a) ij (k.resolve_left (Ne.symm b)))
  rcases l with e|iv
  · subst v
    exact ⟨k.resolve_right (free i u j ((sym _ _).mpr uv) ij),rfl⟩
  rcases k with e|uj
  · subst u
    exact (free i j v ij iv uv).elim
  exact ((square i j u v ij iv uj uv).elim a b).elim

theorem transfer (h : Layout G H K) (i : V) : High K i ↔ Core G i := by
  constructor
  · rintro ⟨S,s,m⟩
    refine ⟨fun j => S j j,m,fun j p => ?_⟩
    have aux : ∀ z, Fly S j j z → z.1 = z.2 ∧ S z.1 z.1 ∧ G j z.1 := by
      rintro ⟨u,v⟩ f
      have eq : u = v := by
        rcases geometry h s p f with a|b
        · exact a.2
        · exact b.1.trans b.2.symm
      subst v
      obtain ⟨a,_,l,r,k⟩ := f
      exact ⟨rfl,k,(h.pair _ _).mpr ⟨(s.sub _ _ l).resolve_left a,
        (s.sub _ _ r).resolve_left (Ne.symm a)⟩⟩
    obtain ⟨a,b,c,x,y,z,ab,ac,bc⟩ := s.center j p
    have d : ∀ u v, Fly S j j u → Fly S j j v → u ≠ v → u.1 ≠ v.1 := by
      intro u v u' v' ne e
      exact ne (Prod.ext e ((aux u u').1.symm.trans (e.trans (aux v v').1)))
    exact ⟨a.1,b.1,c.1,(aux _ x).2,(aux _ y).2,(aux _ z).2,
      d _ _ x y ab,d _ _ x z ac,d _ _ y z bc⟩
  · rintro ⟨U,p,good⟩
    let S := fun u v => U u ∧ U v ∧ (u = v ∨ G u v)
    refine ⟨S,⟨?_,?_,?_⟩,p,p,Or.inl rfl⟩
    · exact fun x y m => m.2.2.imp_right fun e => ((h.pair x y).mp e).1
    · intro j m
      have mk : ∀ u, U u ∧ G j u → Fly S j j (u,u) := by
        rintro u ⟨q,e⟩
        have ne : j ≠ u := by intro d; subst u; exact h.irr j (h.sub _ _ e)
        exact ⟨ne,ne,⟨m.1,q,.inr e⟩,⟨q,m.1,.inr ((h.actual _ _).mp e)⟩,q,q,.inl rfl⟩
      obtain ⟨a,b,c,x,y,z,ab,ac,bc⟩ := good j m.1
      exact ⟨(a,a),(b,b),(c,c),mk a x,mk b y,mk c z,fun t => ab (congrArg Prod.fst t),
        fun t => ac (congrArg Prod.fst t),fun t => bc (congrArg Prod.fst t)⟩
    · rintro u v ne ⟨q,r,e⟩
      exact ⟨(v,u),ne,Ne.symm ne,⟨q,q,.inl rfl⟩,⟨r,r,.inl rfl⟩,r,q,
        .inr ((h.actual _ _).mp (e.resolve_left ne))⟩

theorem noStable (h : Layout G H K) (none : ∀ i, ¬Core G i) (s : Stable K S) :
    ∀ i j, ¬S i j := by
  intro i j m
  apply none i
  refine (transfer h i).mp ⟨S,s,?_⟩
  by_cases e : i = j
  · subst j; exact m
  obtain ⟨z,f⟩ := s.cross i j e m
  have u := (geometry h s m f).resolve_left fun d => e d.1
  exact u.2 ▸ f.2.2.1
end SilentBitruss
