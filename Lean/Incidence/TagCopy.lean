import TagBudget

namespace TagCopy
open DeltaFamily FaceCount FaceProduct FaceLink Cone RowKeys FaceAdjoin TagProduct TagTwin
open FaceBlocks (left right merge)
open Mass (num)
variable {V I K L : Type} {D : List V} {P : Family V} {T E : SetOf V}
  {x : V} {m b B : Nat} {f : I → SetOf V → K} {tag : I → Fin b → L}
  {g : I → SetOf (V ⊕ Fin b) → K × L} {s : SetOf V → SetOf V}
  {σ : Fin b → Fin b}

def mix (s : SetOf V → SetOf V) (σ : Fin b → Fin b) (W : SetOf (V ⊕ Fin b)) :=
  merge (s (left W)) (fun j => right W (σ j))

theorem flip (a : Flip s) (e : ∀ i, σ (σ i)=i) : Flip (mix s σ) := by
  constructor
  · intro X; funext z
    cases z with
    | inl x => exact congrFun (a.inv (left X)) x
    | inr j => change X (.inr (σ (σ j)))=X (.inr j); rw [e]
  intro X Y u
  rintro (x|i) v
  · exact a.mono (X:=left X) (Y:=left Y) (fun x => u (.inl x)) x v
  exact u (.inr (σ i)) v

theorem mixMark (s : SetOf V → SetOf V) (e : ∀ i, σ (σ i)=i) (T : SetOf V) (j : Fin b) :
    mix s σ (mark T j)=mark (s T) (σ j) := by
  funext x
  cases x with
  | inl x => rfl
  | inr i =>
    change (σ i=j)=(i=σ j)
    exact propext ⟨fun a => (e i).symm.trans (congrArg σ a),fun a => (congrArg σ a).trans (e j)⟩

theorem earlier (l : limit D m P) (eq : labels f tag g) (v : covered D P m f x) :
    covered (domain D b) (join P b) (m+1) g (.inl x) := by
  intro i
  obtain ⟨s,h⟩ := v i
  have a (T : SetOf V) (j : Fin b) := mixMark s (σ:=id) (fun _ => rfl) T j
  refine ⟨mix s id,flip h.toFlip (fun _ => rfl),?_,?_,?_⟩
  · intro W w n
    obtain ⟨T,j,rfl,t,e⟩ := full l w n
    rw [a]; exact marked.mpr (h.row T t e)
  · intro j W Z w n z r u
    obtain ⟨T,c,rfl,t,e⟩ := full l w n
    obtain ⟨S,d,rfl,y,p⟩ := full l z r
    rw [a,a,eq,eq] at u
    rw [eq,eq]
    exact Prod.ext (h.reflectKey j T S t e y p (congrArg Prod.fst u)) (Prod.mk.inj u).2
  intro W w n u
  obtain ⟨T,c,rfl,t,e⟩ := full l w n
  obtain ⟨no,z,y⟩ := h.replace T t e u
  rw [a,eq,eq,y]
  refine ⟨no,?_,rfl⟩
  rintro (v|v) q p
  · exact z v q (fun r => p (congrArg Sum.inl r))
  exact q

theorem recent (l : limit D m P) (eq : labels f tag g) (j : Fin b)
    (e : ∀ i, σ (σ i)=i) (same : ∀ i a, tag i (σ a)=tag i a) (ne : σ j ≠ j) :
    covered (domain D b) (join P b) (m+1) g (.inr j) := by
  have y : Flip (id : SetOf V → SetOf V) := ⟨fun _ => rfl,fun v => v⟩
  have keys (W) (w : join P b W) (n : num (domain D b) W=m+1) (i : I) :
      g i (mix id σ W)=g i W := by
    obtain ⟨T,c,rfl,t,r⟩ := full l w n
    rw [mixMark _ e,eq,eq,same]; rfl
  intro i
  refine ⟨mix id σ,flip y e,?_,?_,?_⟩
  · intro W w n
    obtain ⟨T,c,rfl,t,r⟩ := full l w n
    rw [mixMark _ e]; exact marked.mpr t
  · intro z W T w n t r h
    rwa [keys W w n,keys T t r] at h
  intro W w n q
  refine ⟨?_,?_,keys W w n i⟩
  · exact fun v => ne (w.2 _ _ v q)
  rintro (a|a) r t
  · exact r
  exact (t (congrArg Sum.inr (w.2 _ _ r q))).elim

def spare (z : Fin B) (j : Fin (B+1)) : Fin B :=
  if h : j.val < B then ⟨j.val,h⟩ else z

theorem spareCast (z x : Fin B) : spare z x.castSucc=x := by
  unfold spare
  rw [dif_pos (show x.castSucc.val < B from x.isLt)]; rfl

theorem protect (l : limit D m P) (z : Fin B)
    {g : I → SetOf (V ⊕ Fin (B+1)) → K × Fin B} (eq : labels f (fun _ => spare z) g) :
    covered (domain D (B+1)) (join P (B+1)) (m+1) g (.inr (Fin.last B)) := by
  let j := Fin.last B
  let r := z.castSucc
  have ne : r ≠ j := fun e => Nat.ne_of_lt z.isLt (congrArg Fin.val e)
  let σ := fun x => if x=j then r else if x=r then j else x
  have sj : σ j=r := by simp [σ]
  have sr : σ r=j := by simp [σ,ne]
  refine recent l eq j (σ:=σ) ?_ ?_ (by rw [sj]; exact ne)
  · intro x
    by_cases u : x=j
    · rw [u,sj,sr]
    by_cases v : x=r
    · rw [v,sr,sj]
    simp [σ,u,v]
  intro i x
  have last : spare z j=z := by simp [spare,j]
  have first : spare z r=z := spareCast _ _
  by_cases u : x=j
  · change spare z (σ x)=spare z x
    rw [u,sj,last,first]
  by_cases v : x=r
  · change spare z (σ x)=spare z x
    rw [v,sr,last,first]
  simp [σ,u,v]
end TagCopy
