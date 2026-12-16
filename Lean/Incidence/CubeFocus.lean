import CubeBlock

open ChainDepth
namespace CubeDepth

-- After a restriction the guard is one literal OR five conjoined literals,
-- or the dual. Either row or either column can carry the two data bits.
def mask (b : Bool) (x : Six) :=
  op (!b) x.1 (op b x.2.1 (op b x.2.2.1
    (op b x.2.2.2.1 (op b x.2.2.2.2.1 x.2.2.2.2.2))))

theorem maskHard (b : Bool) : hard (mask b) 6 :=
  prefixBit (!b) (prefixBit b (prefixBit b (prefixBit b (prefixBit b one))))

def fill (b : Bool) : Six := (b,b,b,b,b,b)
def priv (b k : Bool) (x : Six) : Six :=
  if k then (x.1,x.2.1,!b,!b,x.2.2.2.2)
  else (x.2.1,x.1,x.2.2.2.2.1,x.2.2.2.2.2,!b,!b)
def focus (b k : Bool) (x : Six) : Block :=
  let d := (x.2.2.1,x.2.2.2.1)
  let f := (!b,!b)
  (orient b (if k then (f,d) else (d,f)),
    if b then (fill false,priv b k x) else (priv b k x,fill true))

theorem focusQ (b k : Bool) : mapQ (focus b k) := by
  have last : mapQ (fun x : Six => x.2.2.2.2) := compQ (compQ (compQ sndQ sndQ) sndQ) sndQ
  have p : mapQ (priv b k) := by
    cases k
    · exact pairQ (compQ sndQ fstQ) (pairQ fstQ (pairQ (compQ last fstQ)
        (pairQ (compQ last sndQ) (constQ (!b,!b)))))
    exact pairQ fstQ (pairQ (compQ sndQ fstQ)
      (pairQ (constQ (!b)) (pairQ (constQ (!b)) last)))
  have d : mapQ (fun x : Six => (x.2.2.1,x.2.2.2.1)) :=
    pairQ (compQ (compQ sndQ sndQ) fstQ) (compQ (compQ (compQ sndQ sndQ) sndQ) fstQ)
  have z : mapQ (fun x : Six => if k then ((!b,!b),(x.2.2.1,x.2.2.2.1))
      else ((x.2.2.1,x.2.2.2.1),(!b,!b))) := by
    cases k
    · exact pairQ d (constQ _)
    exact pairQ (constQ _) d
  cases b
  · exact pairQ z (pairQ p (constQ _))
  exact pairQ (compQ z (pairQ (pairQ (compQ fstQ fstQ) (compQ sndQ fstQ))
    (pairQ (compQ fstQ sndQ) (compQ sndQ sndQ)))) (pairQ (constQ _) p)

theorem focused (b k : Bool) (x : Six) :
    guardBit b (focus b k x) = mask b x ∧ guardBit (!b) (focus b k x) = !b := by
  rcases x with ⟨a,c,d,e,f,g⟩
  decide +revert

theorem avoid {q : Block → Bool} (t : test q) :
    ∃ b k c, ∀ x, q (focus b k x) = c := by
  rcases t with ⟨_,⟨v,_,rfl⟩|⟨v,_,rfl⟩,rfl⟩|⟨_,⟨v,_,rfl⟩|⟨v,_,rfl⟩,rfl⟩
  · exact ⟨false,true,v (true,true),fun _ => rfl⟩
  · exact ⟨false,false,v (true,true),fun _ => rfl⟩
  · exact ⟨true,false,v (fill false),fun _ => rfl⟩
  · exact ⟨false,false,v (fill true),fun _ => rfl⟩

def switch (s : Bool) (z : Block) (u v : Bool) :=
  if s then guardBit true z || v else guardBit false z && u

theorem focusEq (b k : Bool) (x : Six) (s u v : Bool) :
    switch s (focus b k x) u v =
      op (!b) s (op b (mask b x) (if b then v else u)) := by
  have h := focused b k x
  cases b <;> simp only [Bool.not_false,Bool.not_true] at h <;> cases s <;> simp [switch,op,h.1,h.2]

theorem switchUp {s t : Bool} {u v : Block} {a b c d : Bool}
    (ctl : s ≤ t) (rail : u ≤ v)
    (l : s = false → t = false → a ≤ c)
    (r : s = true → t = true → b ≤ d) :
    switch s u a b ≤ switch t v c d := by
  cases s <;> cases t
  · exact andUp (guardUp false rail) (l rfl rfl)
  · have up : ∀ i j a d : Bool, i ≤ j → (i && a) ≤ (j || d) := by decide
    exact up _ _ _ _ (Bool.le_trans (order u) (guardUp true rail))
  · contradiction
  · exact orUp (guardUp true rail) (r rfl rfl)

end CubeDepth
