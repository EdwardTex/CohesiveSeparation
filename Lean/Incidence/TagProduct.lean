import RowKeys

namespace TagProduct
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys FaceAdjoin
open FaceBlocks (left right nil)
open Mass (num)

variable {V I K L : Type} {D : List V} {P C : Family V} {T E X : SetOf V}
  {d m b : Nat} {k : I → Nat} {f : I → SetOf V → K} {tag : I → Fin b → L}
  {Q : Family (V ⊕ Fin b)} {J : SetOf (Fin b)}
  {g : I → SetOf (V ⊕ Fin b) → K × L} {j : Fin b}

def labels (f : I → SetOf V → K) (tag : I → Fin b → L)
    (g : I → SetOf (V ⊕ Fin b) → K × L) :=
  ∀ i T j, g i (mark T j)=(f i T,tag i j)

theorem extend (f : I → SetOf V → K) (tag : I → Fin b → L) (a : Fin b) :
    ∃ g, labels f tag g := by
  classical
  let choice (Y : SetOf (V ⊕ Fin b)) :=
    if h : ∃ i, right Y i then Classical.choose h else a
  refine ⟨fun i Y => (f i (left Y),tag i (choice Y)),?_⟩
  intro i T j
  have t : ∃ i, right (mark T j) i := ⟨j,rfl⟩
  have e : choice (mark T j)=j := by
    unfold choice; rw [dif_pos t]; exact Classical.choose_spec t
  dsimp; rw [e]; rfl

/-- Precisely the available full rows, independent of how shorter
    objects are represented. -/
structure Product (D : List V) (P : Family V) (m : Nat)
    (Q : Family (V ⊕ Fin b)) (J : SetOf (Fin b)) : Prop where
  out : ∀ W, Q W → num (domain D b) W=m+1 →
    ∃ T j, W=mark T j ∧ P T ∧ num D T=m ∧ J j
  back : ∀ T j, P T → num D T=m → J j → Q (mark T j)

def pool (tag : I → Fin b → L) (J : SetOf (Fin b)) (i : I) (z : L) :=
  ∃ j, J j ∧ tag i j=z

def extra (D : List V) (C : Family V) (d : Nat) (k : I → Nat) (f : I → SetOf V → K)
    (tags : I → L → Prop) :=
  ∀ X, num D X=d+1 → occurs C X → ∀ i,
    Many (k i) (fun z : K × L => credit f C X i z.1 ∧ tags i z.2)

def proj (H : Family (V ⊕ Fin b)) : Family V := fun T => ∃ j, H (mark T j)

/-- Fix a physical point. Every key through it has a constant second
    component, so discarding that component is injective. -/
theorem slice (eq : labels f tag g)
    (small : ∀ W, Q W → right W j → join P b W) :
    Stable D P (fun T => active (domain D b) Q (d+1) (m+1) k g (mark T j)) d m k f := by
  constructor
  · intro T w
    exact ⟨marked.mp (small _ w.1 rfl),Nat.succ.inj ((marks D T j).symm.trans w.2.1)⟩
  rintro X n ⟨T,w,v⟩ i
  have y := w.2.2 (mark X j) (by rw [marks,n]) (through.mpr ⟨v,rfl⟩)
  apply mapMany (fun z c => z=(c,tag i j)) _ (fun _ _ _ a e => a.trans e.symm) (extensions y i)
  rintro z ⟨W,a,l,r⟩
  obtain ⟨h,q⟩ := through.mp l
  have e := unique (small W a.1 q).2 q
  rw [e,eq] at r
  exact ⟨_,⟨left W,e ▸ a,h,rfl⟩,r.symm⟩

theorem project (eq : labels f tag g) (u : Product D P m Q J) :
    let C := proj (active (domain D b) Q (d+1) (m+1) k g)
    Stable D P C d m k f ∧ extra D C d k f (pool tag J) := by
  let H := active (domain D b) Q (d+1) (m+1) k g
  have shape (W) (a : H W) : ∃ T j, W=mark T j ∧ H (mark T j) ∧ P T ∧ num D T=m ∧ J j := by
    obtain ⟨T,j,e,h,n,y⟩ := u.out _ a.1 a.2.1
    exact ⟨_,_,e,e ▸ a,h,n,y⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro T ⟨j,a⟩
    obtain ⟨S,l,e,_,h,n,_⟩ := shape _ a
    rw [(inj e).1]; exact ⟨h,n⟩
  · rintro X n ⟨T,⟨j,a⟩,v⟩ i
    have y := a.2.2 (mark X j) (by rw [marks,n]) (through.mpr ⟨v,rfl⟩)
    apply mapMany (fun z c => z=(c,tag i j)) _ (fun _ _ _ p q => p.trans q.symm) (extensions y i)
    rintro z ⟨W,w,l,r⟩
    obtain ⟨S,t,rfl,q,_,_,_⟩ := shape W w
    obtain ⟨s,e⟩ := through.mp l
    rw [eq,←show j=t from e] at r
    exact ⟨_,⟨_,⟨_,q⟩,s,rfl⟩,r.symm⟩
  rintro X n ⟨T,⟨j,a⟩,v⟩ i
  have y := a.2.2 (bare X b) (by rw [blanks,n]) (bareSub.mpr v)
  apply BlockTools.mono _ (extensions y i)
  rintro z ⟨W,w,l,r⟩
  obtain ⟨S,t,rfl,q,_,_,j'⟩ := shape W w
  rw [eq] at r
  exact ⟨⟨_,⟨_,q⟩,bareSub.mp l,congrArg Prod.fst r⟩,_,j',congrArg Prod.snd r⟩

theorem replicate (eq : labels f tag g) (u : Product D P m Q J)
    (s : Stable D P C d m k f) (a : extra D C d k f (pool tag J)) :
    Stable (domain D b) Q (fun W => ∃ T j, C T ∧ J j ∧ W=mark T j) (d+1) (m+1) k g := by
  constructor
  · rintro W ⟨T,j,t,h,rfl⟩
    exact ⟨u.back T j (s.top _ t).1 (s.top _ t).2 h,by rw [marks,(s.top _ t).2]⟩
  rintro Y n ⟨_,⟨T,j,t,h,rfl⟩,v⟩ i
  have l : sub (left Y) T := fun x => v (.inl x)
  by_cases e : ∃ i, right Y i
  · obtain ⟨r,q⟩ := e
    have slotY : slot (right Y) := fun x z m n =>
      (show x=j from v (.inr x) m).trans (show z=j from v (.inr z) n).symm
    have p : r=j := v (.inr r) q
    subst r
    rw [unique slotY q] at n ⊢
    rw [marks] at n
    apply mapMany (fun (c : K) (z : K × L) => c=z.1) _ (fun _ _ _ x y => x.trans y.symm)
      (s.pay _ (Nat.succ.inj n) ⟨_,t,l⟩ i)
    rintro c ⟨W,w,m,rfl⟩
    exact ⟨_,⟨_,⟨_,_,w,h,rfl⟩,through.mpr ⟨m,rfl⟩,eq _ _ _⟩,rfl⟩
  rw [empty e] at n ⊢
  rw [blanks] at n
  apply BlockTools.mono _ (a _ n ⟨_,t,l⟩ i)
  rintro ⟨c,z⟩ ⟨⟨W,w,m,r⟩,q,y,p⟩
  exact ⟨_,⟨_,_,w,y,rfl⟩,bareSub.mpr m,by rw [eq]; exact Prod.ext r p⟩

/-- Exact compressed test. Repeated tags in one demand contribute once. -/
theorem quotient (h : hereditary Q) (eq : labels f tag g) (u : Product D P m Q J) :
    active (domain D b) Q (d+1) (m+1) k g (mark T j) ↔
      J j ∧ ∃ C, Stable D P C d m k f ∧ extra D C d k f (pool tag J) ∧ C T := by
  constructor
  · intro a
    obtain ⟨_,_,e,_,_,v⟩ := u.out _ a.1 a.2.1
    obtain ⟨s,x⟩ := project (d:=d) (k:=k) eq u
    exact ⟨(inj e).2.symm ▸ v,_,s,x,_,a⟩
  rintro ⟨v,C,s,x,t⟩
  exact greatest h (replicate eq u s x) _ ⟨_,_,t,v,rfl⟩

theorem after (l : limit D m P) :
    Product D P m (join P b) (fun _ => True) := by
  refine ⟨?_,fun _ _ t _ _ => marked.mpr t⟩
  intro W w n
  obtain ⟨T,j,e,p,r⟩ := full l w n
  exact ⟨_,_,e,p,r,trivial⟩

theorem before (l : limit D m P) (j : Fin b) :
    Product D P m (old (join P b) (mark (nil V) j)) (fun i => i ≠ j) := by
  refine ⟨?_,fun T i t _ v => ⟨marked.mpr t,fun q => v (through.mp q).2.symm⟩⟩
  intro W w n
  obtain ⟨T,i,rfl,p,r⟩ := full l w.1 n
  exact ⟨_,_,rfl,p,r,fun e => w.2 (through.mpr ⟨fun _ a => a.elim,e.symm⟩)⟩

end TagProduct
