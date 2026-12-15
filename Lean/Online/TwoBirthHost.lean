import OnlineReduction

/- Two permanent K5's overlap in a private triangle. Closing the missing
   endpoint pair creates one more K5 and a triangle through the hub. -/
namespace TwoBirthHost
open SilentCore Cone BlockTools TriangleBlock
variable {V : Type} {G H : Dig V} {S : V → Prop} {k : Nat}

abbrev Key (H : Dig V) := ButterflyBlock.Mark H
abbrev Tag := Sum (Fin 3) Bool
abbrev Node (H : Dig V) := Sum (Option V) (Key H × Tag)
abbrev hub (H : Dig V) : Node H := .inl none
abbrev port (H : Dig V) (x : V) : Node H := .inl (some x)
abbrev inner (e : Key H) (i : Fin 3) : Node H := .inr (e,.inl i)
abbrev guard (e : Key H) (b : Bool) : Node H := .inr (e,.inr b)
def tip (e : Key H) (b : Bool) := if b then e.val.2 else e.val.1

def attached (e : Key H) (x : V) : Tag → Prop
  | .inl _ => x = e.val.1 ∨ x = e.val.2
  | .inr b => x = tip e b
def linked : Tag → Tag → Prop
  | .inl i, .inl j => i ≠ j
  | .inr _, .inr _ => False
  | _, _ => True

def net (H G : Dig V) (S : V → Prop) : Dig (Node H)
  | .inl x, .inl y => TriangleCap.star G S x y
  | .inl none, .inr _ | .inr _, .inl none => False
  | .inl (some x), .inr (e,i) | .inr (e,i), .inl (some x) => attached e x i
  | .inr (e,i), .inr (f,j) => e = f ∧ linked i j
abbrev host (H G : Dig V) := net H G (fun _ => True)

theorem symmetry (s : Sym G) : Sym (net H G S) := by
  rintro (x|⟨e,i⟩) (y|⟨f,j⟩) m
  · cases x <;> cases y <;> first | exact m | exact s _ _ m
  · cases x <;> exact m
  · cases y <;> exact m
  · exact ⟨m.1.symm,by cases i <;> cases j <;> simp_all [net,linked,ne_comm]⟩

theorem simple (ir : Simple G) : Simple (net H G S) := by
  rintro (x|⟨e,i|b⟩)
  · cases x <;> first | exact id | exact ir _
  · exact fun m => m.2 rfl
  · exact fun m => m.2

theorem attachedTip (e : Key H) (b : Bool) (i : Fin 3) :
    attached e (tip e b) (.inl i) := by cases b <;> simp [attached,tip]

theorem outerSupport (e : Key H) (b : Bool) :
    Many 3 (fun z => net H G S (port H (tip e b)) z ∧ net H G S (guard e b) z) :=
  ⟨inner e,fun i => ⟨attachedTip e b i,⟨rfl,trivial⟩⟩,by simp [inner]⟩

theorem swapSupport (e : Key H) (i : Fin 3) (a b : Node H)
    (n : ∀ j, b ≠ inner e j) (u : net H G S a b) (v : net H G S (inner e i) b)
    (w : ∀ j, net H G S a (inner e j)) :
    Many 3 (fun z => net H G S a z ∧ net H G S (inner e i) z) := by
  refine ⟨fun j => if j = i then b else inner e j,?_,?_⟩
  · intro j; dsimp only; split
    · exact ⟨u,v⟩
    · exact ⟨w j,⟨rfl,Ne.symm (by assumption)⟩⟩
  · intro l r; dsimp only
    split <;> split <;> simp_all [inner,ne_comm] <;> grind

theorem innerSupport (e : Key H) (i j : Fin 3) (_n : i ≠ j) :
    Many 3 (fun z => net H G S (inner e i) z ∧ net H G S (inner e j) z) := by
  obtain ⟨l,p,q⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    by_cases h : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,h⟩
    by_cases g : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,g⟩
    exact ⟨2,by omega⟩
  apply (three _).mpr
  exact ⟨guard e false,guard e true,inner e l,
    ⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩⟩,⟨⟨rfl,trivial⟩,⟨rfl,trivial⟩⟩,
    ⟨⟨rfl,p⟩,⟨rfl,q⟩⟩,by simp [guard,inner]⟩

theorem privateSupport (e : Key H) (t : Tag) (x : Node H)
    (m : net H G S x (.inr (e,t))) :
    Many 3 (fun z => net H G S x z ∧ net H G S (.inr (e,t)) z) := by
  rcases x with (_|y)|⟨f,l⟩
  · exact False.elim m
  · cases t with
    | inl i =>
      obtain ⟨b,rfl⟩ : ∃ b, y = tip e b := by
        rcases (show y = e.val.1 ∨ y = e.val.2 from m) with rfl|rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
      exact swapSupport e i _ (guard e b) (by simp [inner,guard]) rfl
        ⟨rfl,trivial⟩ (attachedTip e b)
    | inr b =>
      change y = tip e b at m
      subst y
      exact outerSupport e b
  · have eq : f = e := m.1
    subst f
    rcases l with j|b <;> rcases t with i|c
    · exact innerSupport e j i m.2
    · exact mono (fun _ u => u.symm) (swapSupport e j (guard e c) (port H (tip e c))
        (by simp [port,inner]) rfl (attachedTip e c j) (fun _ => ⟨rfl,trivial⟩))
    · exact swapSupport e i (guard e b) (port H (tip e b))
        (by simp [port,inner]) rfl (attachedTip e b i) (fun _ => ⟨rfl,trivial⟩)
    · exact False.elim m.2

def Hosted (H G : Dig V) := ∀ x y, G x y → H x y ∨ H y x

theorem ordinary (s : Sym G) (inc : Hosted H G)
    {a b : Node H} (m : net H G S a b) (x : a ≠ hub H) (y : b ≠ hub H) :
    Many 3 (fun z => net H G S a z ∧ net H G S b z) := by
  rcases b with (_|v)|⟨e,t⟩
  · exact (y rfl).elim
  · rcases a with (_|u)|⟨e,t⟩
    · exact (x rfl).elim
    · rcases inc u v m with p|p
      · let e : Key H := ⟨(u,v),p⟩
        exact ⟨inner e,fun _ => ⟨Or.inl rfl,Or.inr rfl⟩,by simp [inner]⟩
      · let e : Key H := ⟨(v,u),p⟩
        exact ⟨inner e,fun _ => ⟨Or.inr rfl,Or.inl rfl⟩,by simp [inner]⟩
    · exact mono (fun _ z => z.symm) (privateSupport e t _ (symmetry s _ _ m))
  · exact privateSupport e t _ m

def rank : Node H → Nat
  | .inr (_,.inr _) => 0
  | .inr (_,.inl _) => 1
  | .inl (some _) => 2
  | .inl none => 4

def order (H : Dig (Vertex V)) (x : Node H) :=
  match x with
  | .inl (some y) => if y.2.2 = 0 then 3 else 2
  | a => rank a

variable {A : Dig V} {E : Dig (Vertex V)}

theorem baseBound (a : Thin A) (b : Thin (rev A)) (x : Vertex V) :
    ∃ xs : List (Vertex V), xs.length ≤ 3 ∧
    ∀ y, graph A x y → order E (port E x) ≤ order E (port E y) → y ∈ xs := by
  obtain ⟨s,i,j⟩ := x
  by_cases z : j = 0
  · subst j
    obtain ⟨⟨l,r⟩,h⟩ := HostSize.twoCover (A:=if s then rev A else A)
      (by cases s <;> assumption) i
    refine ⟨[(!s,l,0),(!s,r,0)],by simp,?_⟩
    rintro ⟨t,m,k⟩ adj le
    have u := h m
    cases s <;> cases t <;> simp [graph,order,port,SilentCore.row] at adj le u ⊢ <;> grind
  · refine ⟨[(!s,i,0),(!s,i,1),(!s,i,2)],by simp,?_⟩
    rintro ⟨t,m,k⟩ adj _
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    cases s <;> cases t <;> simp [graph,SilentCore.row,z] at adj ⊢ <;> grind

theorem boundLater (a : Thin A) (b : Thin (rev A)) (x : Node E) :
    ∃ xs : List (Node E), xs.length ≤ 4 ∧
      ∀ y, host E (graph A) x y → order E x ≤ order E y → y ∈ xs := by
  rcases x with (_|x)|⟨e,i|c⟩
  · refine ⟨[],by simp,?_⟩
    rintro ((_ | y)|⟨f,j|d⟩) m h <;> simp [host,net,TriangleCap.star,order,rank] at m h
    split at h <;> omega
  · obtain ⟨xs,n,h⟩ := baseBound (E:=E) a b x
    refine ⟨hub E :: xs.map (port E),by simp; omega,?_⟩
    rintro ((_ | y)|⟨f,j|d⟩) m l
    · exact .head _
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨y,h y m l,rfl⟩))
    all_goals simp [order,rank] at l; split at l <;> omega
  · refine ⟨[port E e.val.1,port E e.val.2] ++
      ((List.finRange 3).erase i).map (inner e),?_,?_⟩
    · have mem : i ∈ List.finRange 3 := List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
      simp [List.length_erase_of_mem mem]
    rintro ((_ | y)|⟨f,j|d⟩) m l
    · exact False.elim m
    · rcases (show y = e.val.1 ∨ y = e.val.2 from m) with rfl|rfl <;> simp [port]
    · have eq : e = f := m.1
      subst f
      have mem : j ∈ List.finRange 3 := List.mem_iff_getElem.mpr ⟨j.val,by simp,by simp⟩
      exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨j,(List.mem_erase_of_ne (Ne.symm m.2)).mpr mem,rfl⟩))
    · exact False.elim (by simp [order,rank] at l)
  · refine ⟨[port E (tip e c),inner e 0,inner e 1,inner e 2],by simp,?_⟩
    rintro ((_ | y)|⟨f,j|d⟩) m _
    · exact False.elim m
    · change y = tip e c at m
      subst y; simp
    · have eq : e = f := m.1
      subst f
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl|rfl|rfl <;> simp
    · exact False.elim m.2

theorem upperCore (a : Thin A) (b : Thin (rev A)) {x : Node E}
    (p : coreAt (host E (graph A)) k x) : k ≤ 4 := by
  obtain ⟨U,m,h⟩ := p
  induction x using (measure (order E)).wf.induction with
  | h x ih =>
    by_cases sub : ∃ y, order E y < order E x ∧ U y
    · obtain ⟨y,l,q⟩ := sub
      exact ih y l q
    obtain ⟨xs,n,r⟩ := boundLater (E:=E) a b x
    exact Nat.le_trans (bound (xs:=xs) (h x m).2 (fun y p =>
      r y p.2 (Nat.le_of_not_gt fun l => sub ⟨y,l,p.1⟩))) n

theorem trussCore (s : Sym G) (ir : Simple G) {x y : V}
    (m : edgeAt G k x y) : coreAt G (k+1) x := by
  obtain ⟨D,p,l,h⟩ := m
  refine ⟨fun v => ∃ w, D v w ∨ D w v,⟨y,.inl p⟩,fun v q => ⟨q,?_⟩⟩
  obtain ⟨w,q⟩ := q
  have e : G v w ∧ Many k (fun z => D v z ∧ D w z) := by
    rcases q with q|q
    · exact ⟨l _ _ q,(h _ _ q).2⟩
    · exact ⟨s _ _ (l _ _ q),mono (fun _ t => t.symm) (h _ _ q).2⟩
  apply mono _ (addOne w e.2 (fun t => ir w (l _ _ t.2)))
  rintro z (rfl|t)
  · exact ⟨⟨v,q.symm⟩,e.1⟩
  · exact ⟨⟨v,.inr t.1⟩,l _ _ t.1⟩

theorem graphSym (A : Dig V) : Sym (graph A) := fun i j => (symm i j).mp
theorem graphSimple (A : Dig V) : Simple (graph A) := fun _ h => h.1 rfl

theorem lowerDegree (i : V) (inc : Hosted E (graph A)) (x : Node E) :
    Many 4 (host E (graph A) x) := by
  by_cases eq : x = hub E
  · subst x
    have t : Many 3 (fun z => z = port E (false,i,0) ∨ z = port E (false,i,1) ∨
        z = port E (false,i,2)) := by
      apply (three _).mpr
      exact ⟨port E (false,i,0),port E (false,i,1),port E (false,i,2),by simp [port]⟩
    apply mono _ (addOne (port E (true,i,0)) t (by simp [port]))
    rintro z (rfl|rfl|rfl|rfl) <;> trivial
  obtain ⟨y,m,n⟩ : ∃ y, host E (graph A) x y ∧ y ≠ hub E := by
    rcases x with (_|v)|⟨e,j|c⟩
    · exact (eq rfl).elim
    · obtain ⟨a,_,p,_⟩ := SilentCore.base (A:=A) v
      exact ⟨port E a,p,by simp [port,hub]⟩
    · exact ⟨guard e false,⟨rfl,trivial⟩,by simp [guard,hub]⟩
    · exact ⟨inner e 0,⟨rfl,trivial⟩,by simp [inner,hub]⟩
  have t := ordinary (graphSym A) inc m eq n
  apply mono _ (addOne y t (fun p => simple (graphSimple A) _ p.2))
  rintro z (rfl|p)
  · exact m
  · exact p.1

theorem coreFlat (i : V) (inc : Hosted E (graph A)) (a : Thin A) (b : Thin (rev A))
    (k : Nat) (x : Node E) : coreAt (host E (graph A)) k x ↔ k ≤ 4 := by
  refine ⟨upperCore a b,fun le => ⟨fun _ => True,trivial,fun y _ => ⟨trivial,?_⟩⟩⟩
  exact mono (fun _ t => ⟨trivial,t⟩) (weaken le (lowerDegree i inc y))

theorem lift (s : Sym G) (inc : Hosted H G) (le : k ≤ 3)
    (ok : ∀ x, S x → peel G k S x) : Feasible (host H G) (net H G S) k := by
  constructor
  · rintro ((_ | x)|_) ((_ | y)|_) p <;> first | exact p | trivial
  intro a b m
  refine ⟨m,?_⟩
  by_cases h : a = hub H
  · subst a
    rcases b with (_|y)|_
    · exact False.elim m
    · exact push (port H) (by simp [port]) (fun _ t => t) (ok y m).2
    · exact False.elim m
  by_cases q : b = hub H
  · subst b
    rcases a with (_|x)|_
    · exact False.elim m
    · exact push (port H) (by simp [port]) (fun _ t => t.symm) (ok x m).2
    · exact False.elim m
  exact weaken le (ordinary s inc m h q)

theorem project {D : Dig (Node H)} (h : Feasible (host H G) D k)
    (a b : Node H) (p : D a b) : net H G (coreAt G k) a b := by
  let U := fun x => D (hub H) (port H x) ∨ D (port H x) (hub H)
  have valid : ∀ x, U x → peel G k U x := by
    intro x q
    have m : Many k (fun z => D (hub H) z ∧ D (port H x) z) := by
      rcases q with u|u
      · exact (h.2 _ _ u).2
      · exact mono (fun _ t => t.symm) (h.2 _ _ u).2
    refine ⟨q,mapMany (fun z w => z = port H w) ?_ ?_ m⟩
    · rintro ((_ | y)|_) ⟨t,r⟩
      · exact False.elim (h.1 _ _ t)
      · exact ⟨y,⟨Or.inl t,h.1 _ _ r⟩,rfl⟩
      · exact False.elim (h.1 _ _ t)
    · exact fun _ _ _ l r => l.trans r.symm
  have w := h.1 _ _ p
  rcases a with (_ | x)|_ <;> rcases b with (_ | y)|_ <;> try exact w
  · exact ⟨U,Or.inl p,valid⟩
  · exact ⟨U,Or.inr p,valid⟩

theorem labels (inc : Hosted E (graph A)) (a : Thin A) (b : Thin (rev A)) (k : Nat)
    (x y : Node E) : edgeAt (host E (graph A)) k x y ↔
    k ≤ 3 ∧ net E (graph A) (coreAt (graph A) k) x y := by
  constructor
  · intro m
    have le := upperCore a b (trussCore (symmetry (graphSym A)) (simple (graphSimple A)) m)
    obtain ⟨D,p,l,h⟩ := m
    exact ⟨by omega,project ⟨l,h⟩ x y p⟩
  · rintro ⟨le,m⟩
    have h := lift (graphSym A) inc le (TriangleCap.greatest _ _)
    exact ⟨_,m,h.1,h.2⟩
end TwoBirthHost
