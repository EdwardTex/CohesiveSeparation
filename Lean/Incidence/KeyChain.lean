import TagWalk

namespace KeyChain
open TagCone
variable {A V K : Type} {W : A → A → A → Prop} {a b c : A}

def sub (W : A → A → A → Prop) (a b : A) :=
  ∀ p q, W a p q → W b p q
def near (W : A → A → A → Prop) (a b : A) := ∃ p, W a b p
def meet (W : A → A → A → Prop) (a b : A) :=
  ∃ p, near W p a ∧ near W p b
def chain (W : A → A → A → Prop) :=
  ∀ a b, meet W a b → sub W a b ∨ sub W b a

structure Sym (W : A → A → A → Prop) : Prop where
  swap : ∀ a b c, W a b c → W b a c
  rot : ∀ a b c, W a b c → W c a b

theorem common (s : Sym W) (r : near W a b) : meet W a b := by
  obtain ⟨p,h⟩ := r
  exact ⟨p,⟨b,s.rot _ _ _ h⟩,⟨a,s.swap _ _ _ (s.rot _ _ _ (s.rot _ _ _ h))⟩⟩

theorem join (s : Sym W) (h : chain W) (u : meet W a b) (v : meet W b c) :
    meet W a c := by
  obtain ⟨p,⟨i,x⟩,⟨j,y⟩⟩ := u
  obtain ⟨q,⟨k,z⟩,⟨l,t⟩⟩ := v
  rcases h p q ⟨b,⟨j,s.swap _ _ _ y⟩,⟨k,s.swap _ _ _ z⟩⟩ with r|r
  · exact ⟨q,⟨i,r _ _ x⟩,⟨l,t⟩⟩
  exact ⟨p,⟨i,x⟩,⟨l,r _ _ t⟩⟩

inductive Walk (W : A → A → A → Prop) (a : A) : A → Prop
  | nil : Walk W a a
  | step {p q} : Walk W a p → near W p q → Walk W a q

theorem comparable (s : Sym W) (h : chain W) (w : Walk W a b) :
    sub W a b ∨ sub W b a := by
  have t : a = b ∨ meet W a b := by
    induction w with
    | nil => exact Or.inl rfl
    | step _ e ih =>
      right
      rcases ih with rfl|r
      · exact common s e
      exact join s h r (common s e)
  rcases t with rfl|r
  · exact .inl (fun _ _ x => x)
  exact h _ _ r

theorem fork (bad : ¬ chain W) :
    ∃ a b p i j l r m t, W p a i ∧ W p b j ∧
      W a l r ∧ ¬W b l r ∧ W b m t ∧ ¬W a m t := by
  classical
  unfold chain at bad
  obtain ⟨a,h⟩ := Classical.not_forall.mp bad
  obtain ⟨b,n⟩ := Classical.not_forall.mp h
  have u := Classical.byContradiction (p := meet W a b) (fun e => n (fun v => (e v).elim))
  obtain ⟨p,⟨i,x⟩,⟨j,y⟩⟩ := u
  have witness : ∀ x y, ¬sub W x y → ∃ l r, W x l r ∧ ¬W y l r := by
    intro z w e
    apply Classical.byContradiction
    intro deny
    exact e (fun l r k => Classical.byContradiction (fun f => deny ⟨l,r,k,f⟩))
  obtain ⟨l,r,d,e⟩ := witness a b (fun v => n (fun _ => .inl v))
  obtain ⟨m,t,f,g⟩ := witness b a (fun v => n (fun _ => .inr v))
  exact ⟨a,b,p,i,j,l,r,m,t,x,y,d,e,f,g⟩

-- r chooses a dominating representative of each endpoint in one component.
variable {G : Rel V} {tag : V → K} {r : V → V} {bnd : Nat}
def dominated (G : Rel V) (tag : V → K) (r : V → V) :=
  (∀ v, tag (r v) = tag v) ∧ ∀ v w, G v w → G (r v) (r w)

theorem compress (h : dominated G tag r) (v : V) :
    core G (fun _ : Unit => bnd) (fun _ => tag) (fun _ => True) v →
    core G (fun _ : Unit => bnd) (fun _ => tag) (fun w => ∃ a, r a = w) (r v) := by
  rintro ⟨S,d,p⟩
  refine ⟨fun w => ∃ a, S a ∧ r a = w,?_,v,p,rfl⟩
  rintro _ ⟨a,q,rfl⟩
  refine ⟨⟨a,rfl⟩,fun i => BlockTools.mono ?_ ((d a q).2 i)⟩
  rintro k ⟨w,⟨e,t⟩,m⟩
  exact ⟨r w,⟨h.2 _ _ e,w,t,rfl⟩,(h.1 _).trans m⟩

theorem recover (h : dominated G tag r) (up : ∀ v w, G v w → G v (r w)) (v : V) :
    core G (fun _ : Unit => bnd) (fun _ => tag) (fun _ => True) v ↔
    quota (fun _ : Unit => bnd) (fun _ => tag) (fun w => G v w ∧
      core G (fun _ : Unit => bnd) (fun _ => tag) (fun z => ∃ a, r a = z) w) := by
  constructor
  · rintro ⟨S,d,p⟩ i
    apply BlockTools.mono _ ((d v p).2 i)
    rintro k ⟨w,⟨e,t⟩,m⟩
    exact ⟨r w,⟨up _ _ e,compress h w ⟨S,d,t⟩⟩,(h.1 _).trans m⟩
  intro q
  refine ⟨fun w => w = v ∨ core G (fun _ : Unit => bnd) (fun _ => tag)
    (fun z => ∃ a, r a = z) w,?_,Or.inl rfl⟩
  rintro a (rfl|⟨S,d,p⟩)
  · exact ⟨trivial,mono (fun w k => ⟨k.1,.inr k.2⟩) q⟩
  exact ⟨trivial,mono (fun w k => ⟨k.1,.inr ⟨S,d,k.2⟩⟩) (d a p).2⟩

end KeyChain
