import Incidence

namespace CauseHub
open Cone
variable {V : Type}

-- x is the permanent center. Only its switch edges lack permanent support.
structure Ring (V : Type) where
  x : V
  base : V → V → Prop
  enabled : V → Prop

def core (r : Ring V) (S : V → Prop) := S r.x ∧
  ∀ v, S v → v ≠ r.x →
    Many 3 (fun u => S u ∧ (r.base v u ∨ (u = r.x ∧ r.enabled v)))

-- S lists live spokes. P lists live switch edges xz.
-- xz has one fixed triangle, a second when xy is present, and a third
-- through the hub exactly when the spoke hz participates.
def hub (r : Ring V) (S P : V → Prop) :=
  S r.x ∧ (∀ v, P v → r.enabled v ∧ S v) ∧
  ∀ v, S v → v ≠ r.x →
    Many 3 (fun u => S u ∧ (r.base v u ∨ (u = r.x ∧ P v)))

theorem needBoth (a b : Nat) (u : a ≤ 1) (v : b ≤ 1) :
    3 ≤ 1 + a + b ↔ a = 1 ∧ b = 1 := by omega

variable {r : Ring V} {S P : V → Prop}

theorem project (h : hub r S P) : core r S := by
  refine ⟨h.1,fun v m n => BlockTools.mono ?_ (h.2.2 v m n)⟩
  rintro u ⟨a,b|⟨c,d⟩⟩
  · exact ⟨a,.inl b⟩
  · exact ⟨a,.inr ⟨c,(h.2.1 v d).1⟩⟩

theorem lift (h : core r S) : hub r S (fun v => r.enabled v ∧ S v) := by
  refine ⟨h.1,fun _ k => k,fun v m n => BlockTools.mono ?_ (h.2 v m n)⟩
  rintro u ⟨a,b|⟨c,d⟩⟩
  · exact ⟨a,.inl b⟩
  · exact ⟨a,.inr ⟨c,d,m⟩⟩

theorem spoke (r : Ring V) (q : V) :
    (∃ S P, hub r S P ∧ S q) ↔ ∃ S, core r S ∧ S q :=
  ⟨fun ⟨S,_,a,b⟩ => ⟨S,project a,b⟩,fun ⟨S,a,b⟩ => ⟨S,_,lift a,b⟩⟩

-- Signed Core projection. The embedding need only preserve negative
-- neighbors at noncentral vertices. Positive pads and center are permanent.
structure Signed (A : Type) where
  neg : A → A → Prop
  pos : A → A → Prop

variable {A : Type} {g : Signed A}

def good (g : Signed A) (T : A → Prop) :=
  ∀ a, T a → Many 3 (fun b => T b ∧ g.neg a b) ∧ ∃ b, T b ∧ g.pos a b

structure Frame (r : Ring V) (g : Signed A) (f : V → A) (fix : A → Prop) : Prop where
  perm : good g fix
  center : fix (f r.x)
  plus : ∀ v, ∃ a, fix a ∧ g.pos (f v) a
  inject : ∀ u v, f u = f v → u = v
  reflect : ∀ v, v ≠ r.x → ∀ a, g.neg (f v) a →
    ∃ u, a = f u ∧ (r.base v u ∨ (u = r.x ∧ r.enabled v))
  realize : ∀ v, v ≠ r.x → ∀ u, r.base v u ∨ (u = r.x ∧ r.enabled v) →
    g.neg (f v) (f u)

theorem signed {f : V → A} {fix : A → Prop} (h : Frame r g f fix) (q : V) :
    (∃ T, good g T ∧ T (f q)) ↔ ∃ S, core r S ∧ S q := by
  constructor
  · rintro ⟨T,d,t⟩
    refine ⟨fun u => u = r.x ∨ T (f u),⟨.inl rfl,?_⟩,.inr t⟩
    intro v m n
    refine mapMany (fun a u => a = f u) ?_ (fun _ _ _ l b => l.trans b.symm)
      (d _ (m.resolve_left n)).1
    rintro a ⟨j,k⟩
    obtain ⟨u,rfl,w⟩ := h.reflect v n a k
    exact ⟨u,⟨.inr j,w⟩,rfl⟩
  · rintro ⟨Z,c,z⟩
    let T := fun a => fix a ∨ ∃ u, Z u ∧ a = f u
    have perm : ∀ a, fix a → Many 3 (fun b => T b ∧ g.neg a b) ∧ ∃ b, T b ∧ g.pos a b := by
      intro a m
      obtain ⟨l,b,v,u⟩ := h.perm a m
      exact ⟨BlockTools.mono (fun _ p => ⟨.inl p.1,p.2⟩) l,b,.inl v,u⟩
    refine ⟨T,?_,.inr ⟨q,z,rfl⟩⟩
    rintro a (k|⟨v,m,rfl⟩)
    · exact perm a k
    · by_cases eq : v = r.x
      · subst v
        exact perm _ h.center
      obtain ⟨b,u,w⟩ := h.plus v
      exact ⟨BlockTools.push f h.inject (fun i p =>
        ⟨.inr ⟨i,p.1,rfl⟩,h.realize v eq i p.2⟩) (c.2 v m eq),b,.inl u,w⟩

end CauseHub
