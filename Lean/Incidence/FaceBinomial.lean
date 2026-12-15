import FaceSpread

namespace FaceBinomial
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceCube (used)
open FaceShadowSize (rank)
open Mass (num)
variable {V : Type} {D : List V} {P F : Family V} {E : SetOf V}
  {p w d q a k j : Nat}

theorem lower (h : bin (q+a-1) q < k) (hk : 2 ≤ k) (w d : Nat) :
    FaceExact.Lower w d q k (budget a q k d) := by
  intro V D E P g her l _ c
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨C,s,t⟩ := start g l hk (certificate.mp c)
  exact FaceLink.count.mpr (BlockTools.mono (fun _ v => (t _ v).1)
    ((many o).mpr (recurrence o s h)))

theorem support (hq : 1 ≤ q) (ha : 1 ≤ a) : 2 ≤ bin (q+a) q := by
  have := FaceFront.strict hq ha
  have := FaceSlice.pos (show q ≤ q+a-1 by omega)
  omega

theorem base (g : Ground D) (l : limit D (d+q) F) (hq : 1 ≤ q) (ha : 1 ≤ a)
    (c : cert D d (d+q) (bin (q+a) q) F) :
    Many (bin (d+q+a) (d+q)) (fun T => maximal F T ∧ num D T=d+q) := by
  obtain ⟨Ω,o⟩ := FaceMass.ground g
  obtain ⟨C,s,t⟩ := start g l (support hq ha) c
  exact BlockTools.mono t ((many o).mpr (FaceFront.full o s (FaceFront.strict hq ha) (Nat.le_refl _)))

/-- At the binomial budget the entire physical link is forced, including
    all short faces. The active rows exhaust its maximal faces. -/
theorem rigid (g : Ground D) (her : hereditary F) (l : limit D (d+q) F)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (ha : 1 ≤ a)
    (c : cert D d (d+q) (bin (q+a) q) F)
    (b : ¬Many (bin (d+q+a) (d+q)+1) (maximal F)) :
    ∃ U, num D U=d+q+a ∧ ∀ j, j ≤ d+q → rank D F j=layer D U j := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨Ω,o⟩ := FaceMass.ground g
    obtain ⟨C,s,t⟩ := start g l (support hq ha) c
    have h := FaceFront.strict hq ha
    have eq : C=maximal F := tight b (fun _ i => (t _ i).1)
      ((many o).mpr (FaceFront.full o s h (Nat.le_refl _)))
    have small := FaceSlice.upper b (BlockTools.mono (fun _ i => (t _ i).1) (enumerate o C))
    obtain ⟨n,f⟩ := FaceSpread.complete o s h (Nat.le_refl _) small
    refine ⟨used C,n,fun j le => antisym ?_ ?_⟩
    · rintro Y ⟨u,i⟩
      obtain ⟨m,v⟩ := NetDelta.complete her g.all u
      rw [← eq] at m
      exact ⟨fun _ a => ⟨_,m,v _ a⟩,i⟩
    rintro Y ⟨i,r⟩
    obtain ⟨W,v,p,e⟩ := fill g (r:=d+1+q) i (by omega) (by omega)
    have z : C W := by rw [f]; exact ⟨p,e⟩
    exact ⟨her _ _ v (t _ z).1.1,r⟩

theorem penalty (g : Ground D) (her : hereditary F) (l : limit D (d+q) F)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (ha : 1 ≤ a)
    (c : cert D d (d+q) (bin (q+a) q) F) (h : bounded D w F)
    (hw : w ≤ d+q) : Many (bin (d+q+a) (d+q)+1) (maximal F) := by
  apply Classical.byContradiction
  intro b
  obtain ⟨U,n,e⟩ := rigid g her l hd hq ha c b
  have sub : sub (layer D U (d+q)) F := by rw [← e _ (Nat.le_refl _)]; exact fun _ i => i.1
  have := FaceSpread.conflict g her l ha n sub h
  omega

theorem threshold (le : w ≤ p) (hd : 1 ≤ d) (hq : 1 ≤ q) (ha : 1 ≤ a) :
    FaceExact.Exact p w d q (bin (q+a) q) (bin (d+q+a) (d+q)) ↔ d+q+1 ≤ w := by
  constructor
  · rintro ⟨_,_,_,_,_,g,z,u,r,h,c,b⟩
    rw [← z] at r
    exact Nat.le_of_not_gt (fun n => b (FaceLink.count.mpr
      (penalty g (down (FaceShadow.her u)) (linkLimit r) hd hq ha (certificate.mp c) h (by omega))))
  intro hw
  refine ⟨?_,FaceComplete.upper le hw (Nat.le_refl _)⟩
  intro V D E P g _ r _ c
  exact FaceLink.count.mpr (BlockTools.mono (fun _ t => t.1) (base g r hq ha (certificate.mp c)))

def fresh (D : List V) (P : Family V) (E : SetOf V) (j : Nat) :=
  fun T => P T ∧ sub E T ∧ num D T=num D E+j

theorem layers : Many k (fresh D P E j) ↔ Many k (rank D (link P E) j) := by
  constructor
  · intro m
    apply mapMany (fun T Y => sub E T ∧ rest T E=Y) _ _ m
    · rintro W ⟨p,i,e⟩
      have := splitSize D i
      exact ⟨_,⟨project i p,by omega⟩,i,rfl⟩
    rintro W T _ ⟨i,rfl⟩ ⟨b,t⟩
    rw [← attach b,t,attach i]
  intro m
  apply mapMany (fun T W => away E T ∧ union E T=W) _ _ m
  · rintro T ⟨⟨i,p⟩,e⟩
    exact ⟨_,⟨p,fun _ t => .inl t,by rw [size i,e]⟩,i,rfl⟩
  rintro U T _ ⟨i,rfl⟩ ⟨b,t⟩
  exact (strip i).symm.trans ((congrArg (fun Z => rest Z E) t.symm).trans (strip b))

theorem profile (g : Ground D) (her : hereditary P) (l : limit D (d+q) (link P E))
    (hq : 1 ≤ q) (ha : 1 ≤ a)
    (c : gain P D E (num D E+d) (num D E+(d+q)) (bin (q+a) q)) (le : j ≤ d+q) :
    Many (bin (d+q+a) j) (fresh D P E j) :=
  layers.mpr (FaceShadowSize.profile g (down her) (BlockTools.mono (fun _ t => ⟨t.1.1,t.2⟩)
    (base g l hq ha (certificate.mp (extract her c)))) le)

theorem one (n : Nat) : bin n 1=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin,ih,bin]

theorem adjacent (le : w ≤ p) (hd : 1 ≤ d) (hk : 2 ≤ k) :
    FaceExact.Exact p w d 1 k (bin (d+k) (d+1)) ↔ d+2 ≤ w := by
  have t := threshold le hd (q:=1) (by omega) (a:=k-1) (by omega)
  rwa [one,show 1+(k-1)=k by omega,show d+1+(k-1)=d+k by omega] at t
end FaceBinomial
