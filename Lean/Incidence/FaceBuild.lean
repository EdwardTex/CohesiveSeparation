import FaceBlocks

namespace FaceBuild
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceRecode FaceBlocks Cone
open Mass (num)
variable {V : Type} {D : List V} {R : List (SetOf V)} {w m n a b d k p q : Nat} {f : Nat → Nat}

theorem singleton (u : Ground D) (hw : 1 ≤ w) (A : SetOf V) :
    Shape D [A] w (num D A) (fun _ => 1) := by
  refine ⟨u,⟨A,by simp⟩,by simp,?_,?_⟩
  · intro X t
    have ex : ∃ x, X x ∧ ¬A x := by
      apply Classical.byContradiction
      exact fun n => t ⟨A,by simp,fun _ i => Classical.byContradiction fun f => n ⟨_,i,f⟩⟩
    obtain ⟨x,i,j⟩ := ex
    refine ⟨put (nil V) x,?_,fun _ p => p.elim False.elim (fun e => e.symm ▸ i),?_⟩
    · rw [plus u _ (by exact fun t => t),zero]; exact hw
    rintro ⟨T,h,r⟩
    rw [List.mem_singleton.mp h] at r
    exact j (r _ (.inr rfl))
  rintro X ⟨T,l⟩
  exact ⟨fun _ => T,fun _ => l,fun _ _ _ => by omega⟩

theorem pad (u : Build w m a f) (hw : 1 ≤ w) (dec : ∀ i j, f (i+j) ≤ f i) (n : Nat) :
    Build w (m+n) a f := by
  have v := singleton (ground n) hw (full _)
  rw [allSize,List.length_finRange] at v
  have b : Build w n 1 (fun _ => 1) := ⟨_,_,_,by simp,v⟩
  simpa using combine (h:=f) u b (fun i j _ _ => by simpa using dec i j)

/-- The price counts all physical maximal births. This is the local certificate
    used by the separate wiring theorem. -/
def Realized (p w d m k a : Nat) : Prop :=
  ∃ (V : Type) (D : List V) (E : SetOf V) (P : Family V),
    Ground D ∧ num D E=p ∧ FaceShadow.uniform D p P ∧ limit D (p+m) P ∧
    bounded D w (link P E) ∧ FaceShadow.feasible D E (num D E+d) (num D E+m) k P ∧
    ¬Many (a+1) (birth P E)

theorem realize (u : Build w m a f) (hw : 1 ≤ w) (le : w ≤ p) (hk : k ≤ f d) :
    Realized p w d m k a := by
  obtain ⟨V,D,R,l,s⟩ := u
  let L := List.finRange p
  let A := merge (full (Fin p)) (nil V)
  let B := product [nil (Fin p)] R
  have v := singleton (ground p) hw (nil _)
  rw [zero] at v
  have t : Shape (both L D) B w m f := by
    simpa using pair (h:=f) v s (fun i j a _ => by simp [show i=0 by omega])
  have sizeA : num (both L D) A=p := by
    rw [add]; change num L (full _)+num D (nil _)=p
    simp [allSize,zero,L]
  have free (X) (b : faces B X) : away A X := by
    obtain ⟨T,j,i⟩ := ((split X).mp b).1
    rw [List.mem_singleton.mp j] at i
    rintro (x|y)
    · exact fun a => (i x a).elim
    exact fun _ h => h
  have eq := restore t.grd her t.width le sizeA free
  refine ⟨_,_,_,_,t.grd,sizeA,uniformHost,capped t.grd her t.width le sizeA (capSize t),?_,?_,?_⟩
  · rw [eq]; exact t.width
  · rw [certificate,eq]; exact support t hk
  rw [count,eq]
  intro big
  have z := BlockTools.bound (xs:=B) big (fun _ h => maximalRows h)
  simp [B,product] at z
  omega

theorem simplex (hw : n+1 ≤ w) :
    Build w n (n+1) (fun i => n+1-i) := by
  let D := List.finRange (n+1)
  let R := D.map fun x => drop (full _) x
  have g : Ground D := ground _
  have len : num D (full _)=n+1 := by simp [allSize,D]
  refine ⟨_,D,R,by simp [R,D],g,⟨_,List.mem_map.mpr ⟨⟨0,by omega⟩,g.all _,rfl⟩⟩,?_,?_,?_⟩
  · intro T t
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp t
    have j := FaceRows.minus g (Z:=full _) (x:=x) trivial
    omega
  · intro X b
    have z := Mass.mono D (P:=X) (Q:=full _) (fun _ _ _ => trivial)
    exact ⟨X,by omega,reflSub _,b⟩
  intro X _
  have e := splitSize D (A:=X) (B:=full _) (fun _ _ => trivial)
  apply BlockTools.weaken (show n+1-num D X ≤ num D (rest (full _) X) by omega)
  apply mapMany (fun x T => T=drop (full _) x) _ _ (enumerate g _)
  · rintro x ⟨_,j⟩
    exact ⟨_,⟨List.mem_map.mpr ⟨x,g.all _,rfl⟩,fun _ i => ⟨trivial,fun a => j (a ▸ i)⟩⟩,rfl⟩
  rintro x y _ rfl e
  apply Classical.byContradiction
  intro ne
  have i : drop (full _) y x := ⟨trivial,ne⟩
  rw [← e] at i
  exact i.2 rfl

theorem blocks (hw : 2 ≤ w) (n : Nat) :
    Build w n (rate (w-1) n) (fun i => n+1-i) := by
  by_cases lt : n < w-1
  · rw [base lt]; exact simplex (by omega)
  let r := n-(w-1)
  have z : n=r+(w-1)*1 := by dsimp [r]; omega
  have b := blocks hw r
  have y := combine (h:=fun i => n+1-i) (simplex (show w-1+1 ≤ w by omega)) b (by
    intro i j a v
    rw [show w-1+1-i=w-1-i+1 by omega, show r+1-j=r-j+1 by omega,Nat.add_mul,Nat.mul_add]
    dsimp; omega)
  rw [show w-1+r=n by omega,← Nat.pow_one (w-1+1),← shift (by omega),← z] at y
  exact y
termination_by n
decreasing_by omega

theorem upper (hw : 2 ≤ w) (le : w ≤ p) (hk : 1 ≤ k) (hq : k-1 ≤ q) (d : Nat) :
    Realized p w d (d+q) k (rate (w-1) (d+k-1)) := by
  have t := pad (blocks hw (d+k-1)) (by omega) (by intros; omega) (q-(k-1))
  rw [show d+k-1+(q-(k-1))=d+q by omega] at t
  exact realize t (by omega) le (by omega)
end FaceBuild
