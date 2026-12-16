import FiveCap

namespace FanStrip
open BlendUnit RelayJoin FiveRead

variable {V : Type} {A W : SetE V} {B E f : Edge V}

def born (A : SetE V) (E B : Edge V) := full (put A E) B ∧ facets B E

def records (W : SetE V) : SetE V :=
  fun e => ∃ D, W D ∧ facets D e

def paid (W : SetE V) := ∀ e, records W e → hits (records W) e

def allowed (A : SetE V) (E : Edge V) (W : SetE V) :=
  ∀ D, W D → full (put A E) D

def excepted (A : SetE V) (E : Edge V) :=
  ∃ D, born A E D ∧ touch A D ∧ many A D

-- One local withdrawal can add old witnesses. Every other witness
-- survives, and a withdrawn new witness cannot be reintroduced.
def Withdraw (A : SetE V) (E : Edge V) :=
  ∀ W, allowed A E W → paid W → ∀ B, W B → born A E B →
    (touch A B ∧ many A B) ∨
    ∃ U, paid U ∧ (∀ D, W D → D ≠ B → U D) ∧
      (∀ D, U D → full A D ∨ (W D ∧ D ≠ B))

theorem unionFeasible (ok : paid W) : feasible (records W) := by
  intro e h
  refine ⟨?_,ok e h⟩
  obtain ⟨D,m,i,u,rfl⟩ := h
  exact ⟨D,i,u,rfl,fun j k => ⟨D,m,j,k,rfl⟩⟩

theorem oldValue (ok : paid W) (old : ∀ D, W D → full A D)
    (h : records W f) : kept A f := by
  refine ⟨_,?_,unionFeasible ok,h⟩
  rintro _ ⟨D,m,i,u,rfl⟩
  exact old D m i u

theorem casesOf (h : full (put A E) B) : full A B ∨ born A E B := by
  by_cases t : facets B E
  · exact .inr ⟨h,t⟩
  · exact .inl fun i u => (show BlendUnit.insert A E _ from h i u).resolve_right
      (fun eq => t ⟨i,u,eq.symm⟩)

theorem strip (step : Withdraw A E) (no : ¬excepted A E)
    (keep : SetE V) (todo : List (Edge V))
    (legal : allowed A E W) (ok : paid W)
    (bound : ∀ D, W D → full A D ∨ keep D ∨ D ∈ todo) :
    ∃ U, paid U ∧ (∀ D, W D → full A D ∨ keep D → U D) ∧
      (∀ D, U D → full A D ∨ (W D ∧ keep D)) := by
  induction todo generalizing W with
  | nil =>
    refine ⟨W,ok,fun _ m _ => m,fun D m => ?_⟩
    rcases bound D m with h|h|h
    · exact .inl h
    · exact .inr ⟨m,h⟩
    · simp at h
  | cons B rest ih =>
    by_cases remove : W B ∧ ¬full A B ∧ ¬keep B
    · have birth := (casesOf (legal B remove.1)).resolve_left remove.2.1
      obtain ⟨T,t,p,q⟩ := (step W legal ok B remove.1 birth).resolve_left
        (fun h => no ⟨B,birth,h⟩)
      have inside : allowed A E T := by
        intro D m
        rcases q D m with a|a
        · exact fun i v => .inl (a i v)
        · exact legal D a.1
      have sub (D) (m : T D) : full A D ∨ keep D ∨ D ∈ rest := by
        rcases q D m with a|⟨a,d⟩
        · exact .inl a
        rcases bound D a with h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ((List.mem_cons.mp h).resolve_left d))
      obtain ⟨U,v,i,j⟩ := ih inside t sub
      refine ⟨U,v,fun D m a => i D (p D m ?_) a,fun D m => ?_⟩
      · intro eq
        subst D
        exact a.elim remove.2.1 remove.2.2
      · rcases j D m with h|⟨b,c⟩
        · exact .inl h
        · exact (q D b).imp id (fun w => ⟨w.1,c⟩)
    · apply ih legal ok
      intro D m
      rcases bound D m with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      rcases List.mem_cons.mp h with rfl|h
      · by_cases a : full A D
        · exact .inl a
        · exact .inr (.inl (Classical.byContradiction fun n => remove ⟨m,a,n⟩))
      · exact .inr (.inr h)

end FanStrip
