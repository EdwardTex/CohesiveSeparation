import HubTruss

/- A projected triangle remembers its two vertices outside a fixed
   independent transversal. The relation R may grow during the stream. -/
namespace HubHistory
open SilentCore TriangleBlock HubTruss Cone
variable {V : Type} {R T G : Dig V} {P : V → Prop} {a b x y : V}

def touched (R : Dig V) (x : V) := ∃ y, R x y

/-- Every nontrivial component meets P, expressed by all cuts. -/
def seeded (P : V → Prop) (R : Dig V) :=
  ∀ U : V → Prop, (∀ x, U x → ¬P x) → (∀ x y, R x y → U x → U y) →
    ∀ x, U x → ¬touched R x

theorem initial (R : Dig V) : seeded (touched R) R :=
  fun _ e _ x p => e x p

theorem extend (h : seeded P R)
    (m : ∀ x y, R x y → T x y)
    (origin : ∀ x y, T x y → touched R x ∨ touched R y) :
    seeded P T := by
  rintro U e c x u ⟨y,t⟩
  have n := h U e (fun i j f => c i j (m i j f))
  exact (origin x y t).elim (n _ u) (n _ (c _ _ t u))

/-- Inductive form of the two different stream guarantees. -/
theorem frozenStep (h : ∀ x, touched R x → P x)
    (older : ∀ x, touched T x → touched R x) :
    ∀ x, touched T x → P x := fun x u => h x (older x u)

def projected (G : Dig V) (a b : V) : Dig V :=
  fun x y => outside a b x ∧ outside a b y ∧ G x y ∧
    ((G x a ∧ G y a) ∨ (G x b ∧ G y b))

def alarm (G : Dig V) (a b : V) (P : V → Prop) :=
  ∃ x y, common G a b x ∧ ¬P x ∧ P y ∧ G x y

theorem quiet (f : ∀ x, touched (projected G a b) x → P x)
    (mark : ∀ y, P y → outside a b y ∧ (G y a ∨ G y b)) :
    ¬alarm G a b P := by
  rintro ⟨x,y,⟨l,u,v⟩,n,m,e⟩
  obtain ⟨r,t⟩ := mark y m
  exact n (f _ ⟨y,l,r,e,t.imp (fun g => ⟨u,g⟩) (fun g => ⟨v,g⟩)⟩)

theorem propagate (h : Cover G a b) (d : thin G) (no : ¬G a b)
    (e : projected G a b x y) (p : core G a b x) : core G a b y := by
  have u := independent h no e.1 e.2.1
  have l : live G x y := by
    rcases e.2.2.2 with ⟨f,g⟩|⟨f,g⟩
    · exact (forced d (u.2.1.mpr p) e.2.2.1 (h.sym _ _ g)).1
    exact (forced d (u.2.2.mpr p) e.2.2.1 (h.sym _ _ g)).1
  exact (u.1.mp l).2.1

theorem confined (h : Cover G a b) (d : thin G) (no : ¬G a b)
    (root : seeded P (projected G a b)) (ok : ¬alarm G a b P)
    (p : core G a b x) : P x := by
  let U := fun z => core G a b z ∧ ¬P z
  have step : ∀ i j, projected G a b i j → U i → U j := by
    intro i j t q
    exact ⟨propagate h d no t q.1,fun m => ok ⟨i,j,(coreInfo q.1).1,q.2,m,t.2.2.1⟩⟩
  obtain ⟨y,_,⟨c,g⟩,_⟩ := pair (coreInfo p).2
  have u := (coreInfo p).1
  have v := (coreInfo c).1
  exact Classical.byContradiction fun n => root U (fun _ t => t.2) step x ⟨p,n⟩
    ⟨y,u.1,v.1,g,.inl ⟨u.2.1,v.2.1⟩⟩

theorem restricted (h : Cover G a b) (d : thin G) (no : ¬G a b)
    (root : seeded P (projected G a b)) (ok : ¬alarm G a b P) :
    core G a b x ↔ coreAt (fun i j => P i ∧ P j ∧ base G a b i j) 2 x := by
  constructor
  · intro p
    have f {i} (t : core G a b i) := confined h d no root ok t
    refine ⟨core G a b,p,fun i q => ⟨q,BlockTools.mono ?_ (coreInfo q).2⟩⟩
    exact fun _ t => ⟨t.1,f q,f t.1,(coreInfo q).1,(coreInfo t.1).1,t.2⟩
  rintro ⟨S,p,u⟩
  exact ⟨S,p,fun _ q => ⟨q,BlockTools.mono (fun _ t => ⟨t.1,t.2.2.2⟩) (u _ q).2⟩⟩
end HubHistory
