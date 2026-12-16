import FanStrip
import FanPrune

namespace FanRead
open BlendUnit RelayJoin FiveRead FanStrip QuietHit

variable {V : Type} {A W : SetE V} {E B f : Edge V}

def FiniteBirths (A : SetE V) (E : Edge V) :=
  ∃ xs : List (Edge V), ∀ D, born A E D → D ∈ xs

def predicted (A : SetE V) (E : Edge V) : SetE V := fun e =>
  kept A e ∨ ∃ D, born A E D ∧ (touch A D ∨ feasible (localSet A D)) ∧ facets D e

def delta (A : SetE V) (E e : Edge V) := A e ∧ ¬kept A e ∧ predicted A E e

def three (S : SetE V) :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S x ∧ S y ∧ S z

theorem sound (h : predicted A E f) : kept (put A E) f := by
  rcases h with k|⟨D,b,(⟨Y,a,c,u,t⟩|v),r⟩
  · exact preserve k
  · refine ⟨_,?_,joined t,.inl r⟩
    rintro _ (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
    · exact b.1 _ m
    · exact .inl (u _ m)
  · refine ⟨_,?_,v,.inr r⟩
    rintro _ (k|⟨i,m,rfl⟩)
    · exact .inl (available k)
    · exact b.1 _ m

theorem cleanup (finite : FiniteBirths A E) (step : Withdraw A E)
    (no : ¬excepted A E) (legal : allowed A E W) (ok : paid W)
    (m : W B) (old : full A B) : full (kept A) B := by
  obtain ⟨xs,h⟩ := finite
  obtain ⟨U,v,i,j⟩ := strip step no (fun _ => False) xs legal ok
    (fun D u => (casesOf (legal D u)).imp id (fun b => .inr (h D b)))
  exact fun x a => oldValue v (fun D w => (j D w).resolve_right (fun p => p.2))
    ⟨B,i B m (.inl old),x,a,rfl⟩

theorem isolate (finite : FiniteBirths A E) (step : Withdraw A E)
    (no : ¬excepted A E) (legal : allowed A E W) (ok : paid W)
    (m : W B) : feasible (localSet A B) := by
  obtain ⟨xs,h⟩ := finite
  obtain ⟨U,v,i,j⟩ := strip step no (fun D => D = B) xs legal ok
    (fun D u => (casesOf (legal D u)).imp id (fun b => .inr (h D b)))
  have inside : allowed A E U := by
    intro D d
    rcases j D d with a|a
    · exact fun x y => .inl (a x y)
    · exact legal _ a.1
  have sub : ∀ e, records U e → localSet A B e := by
    rintro _ ⟨D,d,x,y,rfl⟩
    rcases j D d with a|⟨_,eq⟩
    · exact .inl (cleanup ⟨xs,h⟩ step no inside v d a x y)
    · subst D
      exact .inr ⟨x,y,rfl⟩
  have inc : ∀ e, kept A e → localSet A B e := fun _ k => .inl k
  rintro e (k|r)
  · exact ⟨extend inc (stable _ e k).1,move inc (stable _ e k).2⟩
  · have u := unionFeasible v e ⟨B,i B m (.inr rfl),r⟩
    exact ⟨extend sub u.1,move sub u.2⟩

theorem exactTable (finite : FiniteBirths A E) (step : Withdraw A E)
    (no : ¬excepted A E) (e : Edge V) :
    kept (put A E) e ↔ predicted A E e := by
  refine ⟨fun k => ?_,sound⟩
  let W : SetE V := full (kept (put A E))
  have legal : allowed A E W := fun _ m i u => available (m i u)
  have allKept : ∀ x, kept (put A E) x → records W x := by
    intro x h
    obtain ⟨D,i,a,r,m⟩ := (stable _ x h).1
    exact ⟨D,m,i,a,r⟩
  have ok : paid W := by
    rintro _ ⟨D,m,i,a,rfl⟩
    exact move allKept (stable _ _ (m i a)).2
  obtain ⟨B,m,i,a,rfl⟩ := allKept e k
  rcases casesOf (legal _ m) with old|new
  · exact .inl (cleanup finite step no legal ok m old i a)
  · exact .inr ⟨B,new,.inr (isolate finite step no legal ok m),i,a,rfl⟩

theorem alternative (finite : FiniteBirths A E) (step : Withdraw A E) :
    (∀ e, kept (put A E) e ↔ predicted A E e) ∨
    (predicted A E E ∧ three (delta A E)) := by
  by_cases h : excepted A E
  · obtain ⟨B,b,t,x,y,z,d,e,g,u,v,w⟩ := h
    have lift (a) (r : missing A B a) : delta A E a :=
      ⟨r.2.1,r.2.2,.inr ⟨B,b,.inl t,r.1⟩⟩
    exact .inr ⟨.inr ⟨B,b,.inl t,b.2⟩,x,y,z,d,e,g,lift x u,lift y v,lift z w⟩
  · exact .inl (exactTable finite step h)

theorem detection (finite : FiniteBirths A E) (step : Withdraw A E) :
    (kept (put A E) E ↔ predicted A E E) ∧
    ((∃ e, promoted A E e) ↔ ∃ e, delta A E e) ∧
    (¬three (delta A E) → ∀ e, kept (put A E) e ↔ predicted A E e) := by
  have up : (∃ e, delta A E e) → ∃ e, promoted A E e :=
    fun ⟨e,a,n,h⟩ => ⟨e,a,n,sound h⟩
  rcases alternative finite step with t|⟨a,s⟩
  · exact ⟨t E,⟨fun ⟨e,h,n,k⟩ => ⟨e,h,n,(t e).mp k⟩,up⟩,fun _ => t⟩
  · have original := s
    obtain ⟨x,_,_,_,_,_,m,_⟩ := s
    exact ⟨⟨fun _ => a,sound⟩,⟨fun _ => ⟨x,m⟩,up⟩,fun none => (none original).elim⟩

theorem fromTrials {S : Type} (finite : FiniteBirths A E)
    (plans : ∀ W, allowed A E W → paid W →
      ∀ B, W B → born A E B → Nonempty (FanPrune.Trial A W B S)) :
    (kept (put A E) E ↔ predicted A E E) ∧
    ((∃ e, promoted A E e) ↔ ∃ e, delta A E e) ∧
    (¬three (delta A E) → ∀ e, kept (put A E) e ↔ predicted A E e) :=
  detection finite (FanPrune.withdraw plans)

end FanRead
