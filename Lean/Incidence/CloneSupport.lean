import Keyed
import FaceBranch

/- Allow each demand at each object to have its own keys and witnesses. -/
namespace CloneSupport
open DeltaFamily Cone Keyed
variable {A I K W V : Type} {G H J : Graph A I K W} {C S : SetOf A}
  {f : A → A} {x : A} {i : I} {w : W} {k : K}

def image (f : A → A) (S : SetOf A) (y : A) := ∃ x, S x ∧ f x = y

def sim (G : Graph A I K W) (f : A → A) :=
  ∀ S x, step G S x → step G (image f S) (f x)

theorem rules (obj : ∀ a, G.obj a → G.obj (f a))
    (map : ∀ a j, G.asks (f a) j → ∃ i, G.asks a i ∧ G.need (f a) j ≤ G.need a i ∧
      ∃ h : K → K, (∀ u v, h u = h v → u = v) ∧
        ∀ u w, G.rule a i u w → ∃ t, G.rule (f a) j (h u) t ∧ sub (G.dep t) (image f (G.dep w))) :
    sim G f := by
  intro S a p
  refine ⟨obj _ p.1,fun j d => ?_⟩
  obtain ⟨i,e,l,h,b,r⟩ := map _ _ d
  apply BlockTools.weaken l
  refine BlockTools.push h b ?_ (p.2 i e)
  rintro u ⟨w,g,s⟩
  obtain ⟨t,m,n⟩ := r _ _ g
  refine ⟨t,m,fun y z => ?_⟩
  obtain ⟨v,o,q⟩ := n _ z
  exact ⟨v,s _ o,q⟩

def closed (G : Graph A I K W) (S : SetOf A) :=
  ∀ f, sim G f → ∀ a, S a → S (f a)

theorem invariant (G : Graph A I K W) : closed G (live G) := by
  intro f m a p
  refine ⟨image f (live G),?_,a,p,rfl⟩
  rintro _ ⟨v,q,rfl⟩
  exact m _ _ (greatest _ q)

def reach (G : Graph A I K W) (w : W) (y : A) :=
  ∃ f, sim G f ∧ image f (G.dep w) y

def copy (G H : Graph A I K W) (C : SetOf A) (a : A) (i : I) (w : W) (k : K) :=
  ∃ t, H.rule a i k t ∧ ∀ y, H.dep t y → C y ∧ reach G w y

structure Cover (G H : Graph A I K W) (C : SetOf A) : Prop where
  up : ∀ S, sub (step H S) (step G S)
  obj : ∀ a, C a → G.obj a → H.obj a
  demand : ∀ a i, C a → H.asks a i → G.asks a i ∧ H.need a i ≤ G.need a i
  repair : ∀ a i k w, C a → H.asks a i → G.rule a i k w →
    copy G H C a i w k ∨ Many (H.need a i) (copy G H C a i w)

/-- A physical pool permits different blocked points for every witness. -/
theorem pool {P : SetOf V} (L : List V)
    (size : Many (H.need x i + L.length) P)
    (key : V → K)
    (ok : ∀ y, P y → y ∉ L → copy G H C x i w (key y))
    (inj : ∀ y z, P y → P z → y ∉ L → z ∉ L → key y = key z → y = z) :
    Many (H.need x i) (copy G H C x i w) := by
  have avail : Many (H.need x i) (fun y => P y ∧ y ∉ L) := by
    cases eq : H.need x i with
    | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    | succ n =>
      apply Classical.byContradiction
      intro bad
      obtain ⟨T,l,t⟩ := FaceBranch.shortlist bad
      have h := BlockTools.bound (xs:=T ++ L) size (by
        intro y a
        by_cases b : y ∈ L
        · exact List.mem_append.mpr (.inr b)
        exact List.mem_append.mpr (.inl (t y ⟨a,b⟩)))
      rw [List.length_append] at h
      omega
  obtain ⟨g,h,d⟩ := avail
  exact ⟨fun j => key (g j),fun j => ok _ (h j).1 (h j).2,
    fun j l e => d _ _ (inj _ _ (h j).1 (h l).1 (h j).2 (h l).2 e)⟩

theorem transfer (h : Cover G H C) (m : closed G S) (c : C x) (p : step G S x) :
    step H (fun y => C y ∧ S y) x := by
  refine ⟨h.obj x c p.1,fun i a => ?_⟩
  obtain ⟨d,l⟩ := h.demand x i c a
  let good := fun k => ∃ t, H.rule x i k t ∧ sub (H.dep t) (fun y => C y ∧ S y)
  have useCopy : ∀ w, sub (G.dep w) S → sub (copy G H C x i w) good := by
    rintro w s k ⟨t,r,b⟩
    refine ⟨t,r,fun y z => ?_⟩
    obtain ⟨q,f,u,v,g,rfl⟩ := b y z
    exact ⟨q,m f u v (s _ g)⟩
  by_cases full : Many (H.need x i) good
  · exact full
  apply BlockTools.weaken l
  refine BlockTools.mono ?_ (p.2 i d)
  rintro k ⟨w,r,b⟩
  exact (h.repair x i k w c a r).elim (useCopy w b k)
    (fun n => (full (BlockTools.mono (useCopy w b) n)).elim)

theorem freeze (h : Cover G H C) (c : C x) : live G x ↔ live H x := by
  constructor
  · intro p
    exact ⟨fun y => C y ∧ live G y,
      fun _ a => transfer h (invariant G) a.1 (greatest _ a.2),c,p⟩
  rintro ⟨S,s,p⟩
  exact ⟨S,comp s (h.up S),p⟩

def round (G : Graph A I K W) : Nat → SetOf A
  | 0 => fun _ => True
  | n+1 => step G (round G n)

theorem rounds (h : Cover G H C) (n : Nat) :
    closed G (round G n) ∧ sub (round H n) (round G n) ∧
    ∀ a, C a → round G n a → round H n a := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => trivial,fun _ _ => trivial,fun _ _ _ => trivial⟩
  | succ n ih =>
    refine ⟨?_,comp (h.up _) (mono _ ih.2.1),?_⟩
    · intro f e a p
      refine mono G ?_ _ (e _ _ p)
      rintro _ ⟨v,q,rfl⟩
      exact ih.1 f e v q
    exact fun a c p => mono H (fun _ q => ih.2.2 _ q.1 q.2) _ (transfer h ih.1 c p)

theorem lookup (h : Cover G H C) (e : sim G f) (c : C (f x)) (b : f (f x) = x) :
    live G x ↔ live H (f x) := by
  rw [← freeze h c]
  exact ⟨invariant G f e x,fun p => b ▸ invariant G f e _ p⟩

theorem mixed (post : Cover G J C) (pre : Cover H J C)
    (e : sim G f) (c : C (f x)) (b : f (f x) = x) : live G x ↔ live H (f x) :=
  (lookup post e c b).trans (freeze pre c).symm

end CloneSupport
