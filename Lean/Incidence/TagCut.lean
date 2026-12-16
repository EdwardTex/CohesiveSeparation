import TagLift

namespace TagCut
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys FaceAdjoin TagProduct
open TagLift (enough top)
open FaceBlocks (nil left)
open FaceAnchor (cut)
open Mass (num)
variable {V I K : Type} {D : List V} {P C : Family V} {X E : SetOf V}
  {d m b B : Nat} {k : I → Nat} {f : I → SetOf V → K}

/-- If one tag suffices, pinning a varying point preserves every demand.
    The pin strictly decreases the total number of maximal faces. -/
theorem weak (g : Ground D) {Ω : List (SetOf V)} (o : Ground Ω) (h : hereditary P)
    (l : limit D m P) (high : ∃ i, 2 ≤ k i) (dm : d < m) (t : passes D P d m k f)
    (minimal : ∀ A, passes D (cut P A) d m k f →
      num Ω (maximal P) ≤ num Ω (maximal (cut P A))) :
    ¬enough D (active D P d m k f) d k f 1 := by
  intro a
  let R := active D P d m k f
  obtain ⟨W,w⟩ := t
  obtain ⟨Y,_,j,n⟩ := fill g (A:=nil V) (B:=W) (r:=d)
    (fun _ i => i.elim) (by rw [FaceBlocks.zero]; omega) (by rw [w.2.1]; omega)
  obtain ⟨i,r⟩ := high
  obtain ⟨_,_,⟨A,p,_,rfl⟩,⟨T,q,_,rfl⟩,ne⟩ :=
    HubTruss.pair (BlockTools.weaken r (extensions (w.2.2 _ n j) i))
  obtain ⟨x,v,u⟩ : ∃ x, A x ∧ ¬T x := by
    apply Classical.byContradiction
    intro bad
    exact ne (congrArg (f i) (FaceBranch.same g
      (fun z l => Classical.byContradiction fun b => bad ⟨z,l,b⟩)
      (p.2.1.trans q.2.1.symm)))
  let S := put (nil V) x
  have y : Stable D (cut P S) (FaceMass.pin R x) d m k f := by
    constructor
    · rintro Z ⟨z,e⟩
      exact ⟨(FaceAnchor.reduce h (fun _ b => b.elim False.elim (fun t => t.symm ▸ e))).mpr z.1,
        z.2.1⟩
    rintro U m' ⟨Z,⟨z,e⟩,s⟩ i
    by_cases b : U x
    · apply BlockTools.mono _ (extensions (z.2.2 U m' s) i)
      rintro c ⟨H,t,v,l⟩
      exact ⟨H,⟨t,v _ b⟩,v,l⟩
    apply mapMany (fun (c : K × Fin 1) z => c.1=z) _ _
      (a (put U x) (by rw [plus g _ b,m']) ⟨Z,z,fun _ j => j.elim (s _) (fun r => r.symm ▸ e)⟩ i)
    · rintro c ⟨⟨H,t,v,l⟩,_⟩
      exact ⟨_,⟨H,⟨t,v _ (.inr rfl)⟩,fun _ j => v _ (.inl j),l⟩,rfl⟩
    exact fun _ _ _ e a => Prod.ext (e.trans a.symm) (Fin.ext (by omega))
  have z := Mass.strict (o.all T) (cap g l T q.1 q.2.1)
    (show ¬maximal (cut P S) T from fun t => u (((FaceAnchor.maximalIff h).mp t).2 _ (.inr rfl)))
    (fun _ _ t => ((FaceAnchor.maximalIff h).mp t).1)
  exact Nat.not_lt_of_ge (minimal S ⟨A,greatest (FaceAnchor.restrict h) y A ⟨p,v⟩⟩) z

theorem choose (g : Ground D) (h : hereditary P) (l : limit D m P)
    (high : ∃ i, 2 ≤ k i) (bound : ∀ i, k i ≤ B) (dm : d < m) (t : passes D P d m k f) :
    ∃ A b, P A ∧ 2 ≤ b ∧ b ≤ B ∧
      enough D (active D (cut P A) d m k f) d k f b ∧
      ¬enough D (active D (cut P A) d m k f) d k f (b-1) := by
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  have base : cut P (nil V)=P := by
    funext Y; exact propext (FaceAnchor.reduce h (fun _ t => t.elim))
  obtain ⟨A,i,e⟩ := FaceCompress.minimum (A:=fun A => passes D (cut P A) d m k f)
    (fun A => num Ω (maximal (cut P A))) (x:=nil V)
    (show passes D (cut P (nil V)) d m k f by rwa [base])
  have z (M) (y : passes D (cut (cut P A) M) d m k f) :
      num Ω (maximal (cut P A)) ≤ num Ω (maximal (cut (cut P A) M)) := by
    have j : cut (cut P A) M=cut P (union A M) := by
      funext Y
      have u : union A (union M Y) = union (union A M) Y := by
        funext x; exact propext or_assoc.symm
      unfold cut; rw [u]
    rw [j] at y ⊢
    exact e _ y
  let R := active D (cut P A) d m k f
  have capA : limit D m (cut P A) := fun W v => l _ (h _ _ (fun _ m => .inr m) v)
  have fail := weak g o (FaceAnchor.restrict h) capA high dm i z
  obtain ⟨j,r⟩ := high
  have pos := bound j
  obtain ⟨b,⟨p,a⟩,min⟩ := FaceCompress.minimum (A:=fun n => 1 ≤ n ∧ enough D R d k f n)
    (fun n => n) (x:=B) ⟨by omega,top _ _ _ _ bound⟩
  have two : 2 ≤ b := by
    by_cases x : b=1
    · subst b; exact (fail a).elim
    omega
  obtain ⟨W,w⟩ := i
  refine ⟨A,b,h _ _ (fun _ t => .inl t) w.1,two,min B ⟨by omega,top _ _ _ _ bound⟩,
    a,fun v => ?_⟩
  have : b ≤ b-1 := min (b-1) ⟨by omega,v⟩
  omega

theorem allTags (ok : enough D C d k f b) :
    extra D C d k f (pool (fun (_ : I) (x : Fin b) => x) (fun _ => True)) := by
  intro X n y i
  exact BlockTools.mono (fun z p => ⟨p.1,z.2,trivial,rfl⟩) (ok X n y i)

theorem minusOne (ok : extra D C d k f
    (pool (fun (_ : I) (x : Fin (b+1)) => x) (fun j => j ≠ Fin.last b))) :
    enough D C d k f b := by
  intro X n y i
  apply mapMany (fun (z : K × Fin (b+1)) (a : K × Fin b) => z.1=a.1 ∧ z.2.val=a.2.val)
    _ (fun _ _ _ a e => Prod.ext (a.1.trans e.1.symm) (Fin.ext (a.2.trans e.2.symm)))
    (ok X n y i)
  rintro z ⟨t,j,v,q⟩
  have l : j.val ≠ b := fun e => v (Fin.ext e)
  exact ⟨(z.1,⟨j.val,by omega⟩),⟨t,trivial⟩,rfl,congrArg Fin.val q.symm⟩


/-- A new physical point changes an old bit if the whole greatest
    family is supportable with it but cannot be supported without it. -/
theorem trigger {L : Type} {tag : I → Fin b → L}
    {g : I → SetOf (V ⊕ Fin b) → K × L}
    (h : hereditary P) (l : limit D m P) (eq : labels f tag g) (j : Fin b)
    (alt : ∃ i, i ≠ j)
    (post : extra D (active D P d m k f) d k f (pool tag (fun _ => True)))
    (pre : ¬extra D (active D P d m k f) d k f (pool tag (fun i => i ≠ j))) :
    gain (domain D b) (join P b) (mark (nil V) j) (d+1) (m+1) k g := by
  let A := mark (nil V) j
  let H := old (join P b) A
  let R := active D P d m k f
  let U := active (domain D b) H (d+1) (m+1) k g
  have y := greatest (FaceAdjoin.her h)
    (replicate eq (after l) (stable D P d m k f) post)
  obtain ⟨t,v⟩ := alt
  have q := project (d:=d) (k:=k) eq (before l j)
  apply Classical.byContradiction
  intro no
  have e : proj U=R := by
    apply antisym (greatest h q.1)
    intro T a
    have w := y (mark T t) ⟨T,t,a,trivial,rfl⟩
    have z : H (mark T t) := ⟨w.1,fun u => v (through.mp u).2.symm⟩
    refine ⟨t,z,w.2.1,?_⟩
    intro X n i
    exact Classical.byContradiction fun x => no
      ⟨X,⟨FaceAdjoin.her h _ _ i w.1,fun u => z.2 (comp u i)⟩,n,w.2.2 _ n i,x⟩
  apply pre
  change extra D R d k f _
  rw [←e]; exact q.2

theorem initial (h : hereditary P) (l : limit D m P) (hb : 2 ≤ b)
    (a : enough D (active D P d m k f) d k f b)
    (e : ¬enough D (active D P d m k f) d k f (b-1)) :
    ∃ (j : Fin b) (g : I → SetOf (V ⊕ Fin b) → K × Fin b),
      labels f (fun _ x => x) g ∧
      gain (domain D b) (join P b) (mark (nil V) j) (d+1) (m+1) k g := by
  cases b with
  | zero => omega
  | succ n =>
    let j := Fin.last n
    obtain ⟨g,q⟩ := extend f (fun _ x => x) j
    refine ⟨j,g,q,trigger h l q j ⟨⟨0,by omega⟩,?_⟩ (allTags a) (fun t => e (minusOne t))⟩
    intro t
    have : 0=n := congrArg Fin.val t
    omega

end TagCut
