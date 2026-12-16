import TagLookup
import TagProduct

namespace TagLift
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys FaceAdjoin TagProduct TagTwin
open FaceBlocks (left right)
open Mass (num)

variable {V I K : Type} {D : List V} {P : Family V} {X E : SetOf V}
  {d m b B : Nat} {k : I → Nat} {f : I → SetOf V → K} {tag : I → Fin b → Fin B}
  {Q : Family (V ⊕ Fin b)} {g : I → SetOf (V ⊕ Fin b) → K × Fin B} {j : Fin b}

def enough (D : List V) (C : Family V) (d : Nat) (k : I → Nat) (f : I → SetOf V → K)
    (b : Nat) := extra D C d k f (fun _ (_ : Fin b) => True)

theorem top (C : Family V) (D : List V) (d : Nat) (f : I → SetOf V → K)
    (bound : ∀ i, k i ≤ B) : enough D C d k f B := by
  rintro X _ ⟨T,t,v⟩ i
  apply BlockTools.weaken (bound i)
  exact ⟨fun j => (f i T,j),fun _ => ⟨⟨_,t,v,rfl⟩,trivial⟩,
    fun _ _ e => congrArg Prod.snd e⟩

/-- On the marked slice it suffices to sandwich the full product from
    below and to bound just the rows through that mark from above. -/
theorem read (h : hereditary P) (l : limit D m P)
    (pos : ∃ i, 0 < k i) (bound : ∀ i, k i ≤ B)
    (surj : ∀ i t, ∃ j, tag i j=t) (eq : labels f tag g)
    (low : sub (join P b) Q) (up : ∀ W, Q W → right W j → join P b W) :
    survives (domain D b) Q (d+1) (m+1) k g (mark X j) ↔ survives D P d m k f X := by
  constructor
  · intro t
    obtain ⟨W,w,v⟩ := TagLookup.witness pos t
    have z := through.mp v
    have a := unique (up _ w.1 z.2).2 z.2
    have q := greatest h (slice (k:=k) (d:=d) (m:=m) eq up) (left W) (a ▸ w)
    have e := (Keyed.greatest _ t).1.2
    rw [marks] at e
    exact q.2.2 X (Nat.succ.inj e) z.1
  intro t
  obtain ⟨W,w,v⟩ := TagLookup.witness pos t
  have y : extra D (active D P d m k f) d k f (pool tag (fun _ => True)) := by
    intro Y n r i
    apply BlockTools.mono _ (top _ D d f bound Y n r i)
    intro z p
    obtain ⟨l,u⟩ := surj i z.2
    exact ⟨p.1,l,trivial,u⟩
  have r := greatest (FaceAdjoin.her h)
    (replicate eq (after l) (stable D P d m k f) y)
    (mark W j) ⟨W,j,w,trivial,rfl⟩
  exact TagLookup.inclusion (r.2.2 _ (by rw [marks,(Keyed.greatest _ t).1.2]) (through.mpr ⟨v,rfl⟩)) low

theorem post (h : hereditary P) (l : limit D m P)
    (pos : ∃ i, 0 < k i) (bound : ∀ i, k i ≤ B)
    (surj : ∀ i t, ∃ j, tag i j=t) (eq : labels f tag g) :
    survives (domain D b) (join P b) (d+1) (m+1) k g (mark X j) ↔ survives D P d m k f X :=
  read h l pos bound surj eq (reflSub _) (fun _ a _ => a)

theorem pre (h : hereditary P) (l : limit D m P)
    (pos : ∃ i, 0 < k i) (bound : ∀ i, k i ≤ B)
    (surj : ∀ i t, ∃ j, tag i j=t) (eq : labels f tag g) :
    survives (domain D b) (old (join P b) (mark E j)) (d+1) (m+1) k g (mark X j) ↔
    survives D (old P E) d m k f X := by
  have o : hereditary (old P E) := fun _ _ l a => ⟨h _ _ l a.1,fun t => a.2 (comp t l)⟩
  apply read o (fun W w => l W w.1) pos bound surj eq
  · exact fun _ s => ⟨⟨s.1.1,s.2⟩,fun z => s.1.2 (through.mp z).1⟩
  exact fun _ s v => ⟨⟨s.1.1,fun z => s.2 (through.mpr ⟨z,v⟩)⟩,s.1.2⟩

theorem raiseWith (h : hereditary P) (l : limit D m P) (high : ∃ i, 2 ≤ k i)
    (bound : ∀ i, k i ≤ B) (j : Fin b) {g : I → SetOf (V ⊕ Fin b) → K × Fin B}
    {tag : I → Fin b → Fin B} (surj : ∀ i t, ∃ j, tag i j=t) (eq : labels f tag g) (u : gain D P E d m k f) :
    gain (domain D b) (join P b) (mark E j) (d+1) (m+1) k g := by
  obtain ⟨i,e⟩ := high
  have pos : ∃ i, 0 < k i := ⟨i,by omega⟩
  obtain ⟨X,w,n,t,v⟩ := u
  exact ⟨mark X j,⟨marked.mpr w.1,fun z => w.2 (through.mp z).1⟩,by rw [marks,n],
    (post h l pos bound surj eq).mpr t,fun u => v ((pre h l pos bound surj eq).mp u)⟩

/-- With one replaceable mark, every old promotion in the larger
    instance is exactly the marked copy of an original promotion. -/
theorem exact (gr : Ground D) (h : hereditary P) (l : limit D m P)
    (pos : ∃ i, 0 < k i) (bound : ∀ i, k i ≤ B)
    (surj : ∀ i t, ∃ j, tag i j=t) (eq : labels f tag g)
    (c : covered (domain D b) (join P b) (m+1) g (.inr j)) :
    gain (domain D b) (join P b) (mark E j) (d+1) (m+1) k g ↔ gain D P E d m k f := by
  constructor
  · rintro ⟨Y,w,n,t,v⟩
    have point := localize (grd gr _) (FaceAdjoin.her h) t v (.inr j) ⟨rfl,c⟩
    have e := unique w.1.2 (i:=j) point
    generalize left Y = X at e
    subst Y
    rw [marks] at n
    exact ⟨X,⟨marked.mp w.1,fun i => w.2 (through.mpr ⟨i,rfl⟩)⟩,Nat.succ.inj n,
      (post h l pos bound surj eq).mp t,fun u => v ((pre h l pos bound surj eq).mpr u)⟩
  rintro ⟨X,w,n,t,v⟩
  exact ⟨mark X j,⟨marked.mpr w.1,fun z => w.2 (through.mp z).1⟩,by rw [marks,n],
    (post h l pos bound surj eq).mpr t,fun u => v ((pre h l pos bound surj eq).mp u)⟩

end TagLift
