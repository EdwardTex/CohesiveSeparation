import ChainGame

open ChainDepth
namespace CubeDepth

-- An AND/OR description of the residual truth table follows each restriction.
-- The k-th branch fixes query k and permutes the unasked bits.

def f0 (z : Bool × Bool) :=
  (z.1 && z.2)

theorem lower0 : hard f0 2 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨u,_,rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ true) ident)
      (by intro b; cases b <;> rfl) (b := u true) (fun _ => rfl) one
  · exact wasted hp (pairQ ident (constQ true))
      (by intro b; cases b <;> rfl) (b := u true) (fun _ => rfl) one

def f1 (z : Bool × Bool × Bool) :=
  (z.1 && z.2.1 && z.2.2)

theorem lower1 : hard f1 3 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ true) (pairQ fstQ sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower0
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower0
  · exact wasted hp (pairQ fstQ (pairQ sndQ (constQ true)))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower0

def f2 (z : Bool × Bool) :=
  (z.1) || (z.2)

theorem lower2 : hard f2 2 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨u,_,rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) ident)
      (by intro b; cases b <;> rfl) (b := u false) (fun _ => rfl) one
  · exact wasted hp (pairQ ident (constQ false))
      (by intro b; cases b <;> rfl) (b := u false) (fun _ => rfl) one

def f3 (z : Bool × Bool × Bool) :=
  (z.1) || (z.2.1 && z.2.2)

theorem lower3 : hard f3 3 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ fstQ sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u false) (fun _ => rfl) lower0
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower2
  · exact wasted hp (pairQ fstQ (pairQ sndQ (constQ true)))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower2

def f4 (z : Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.1 && z.2.2)

theorem lower4 : hard f4 3 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ true) (pairQ fstQ sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower2
  · exact wasted hp (pairQ fstQ (pairQ (constQ false) sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u false) (fun _ => rfl) lower0
  · exact wasted hp (pairQ fstQ (pairQ sndQ (constQ false)))
      (by rintro ⟨a,b⟩; decide +revert) (b := u false) (fun _ => rfl) lower0

def f5 (z : Bool × Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.1 && z.2.2.1) || (z.2.1 && z.2.2.1 && z.2.2.2)

theorem lower5 : hard f5 4 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ fstQ (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u false) (fun _ => rfl) lower1
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower3
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (constQ true) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower3
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ sndQ) (constQ false))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u false) (fun _ => rfl) lower4

def f6 (z : Bool × Bool × Bool) :=
  (z.1) || (z.2.1) || (z.2.2)

theorem lower6 : hard f6 3 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ fstQ sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u false) (fun _ => rfl) lower2
  · exact wasted hp (pairQ fstQ (pairQ (constQ false) sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u false) (fun _ => rfl) lower2
  · exact wasted hp (pairQ fstQ (pairQ sndQ (constQ false)))
      (by rintro ⟨a,b⟩; decide +revert) (b := u false) (fun _ => rfl) lower2

def f7 (z : Bool × Bool × Bool × Bool) :=
  (z.1) || (z.2.1) || (z.2.2.1 && z.2.2.2)

theorem lower7 : hard f7 4 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ fstQ (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u false) (fun _ => rfl) lower3
  · exact wasted hp (pairQ fstQ (pairQ (constQ false) (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u false) (fun _ => rfl) lower3
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (constQ true) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower6
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ sndQ) (constQ true))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower6

def f8 (z : Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.1 && z.2.2) || (z.2.1 && z.2.2)

theorem lower8 : hard f8 3 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ true) (pairQ fstQ sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower2
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) sndQ))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower2
  · exact wasted hp (pairQ fstQ (pairQ sndQ (constQ true)))
      (by rintro ⟨a,b⟩; decide +revert) (b := u true) (fun _ => rfl) lower2

def f9 (z : Bool × Bool × Bool × Bool) :=
  (z.1) || (z.2.1 && z.2.2.1) || (z.2.1 && z.2.2.2) || (z.2.2.1 && z.2.2.2)

theorem lower9 : hard f9 4 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ fstQ (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u false) (fun _ => rfl) lower8
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower6
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (constQ true) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower6
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ sndQ) (constQ true))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower6

def f10 (z : Bool × Bool × Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.1 && z.2.2.1) || (z.1 && z.2.2.2.1) || (z.2.1 && z.2.2.1) || (z.2.1 && z.2.2.2.1 && z.2.2.2.2) || (z.2.2.1 && z.2.2.2.2)

theorem lower10 : hard f10 5 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ (compQ sndQ fstQ) (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ sndQ)) (compQ sndQ (compQ sndQ fstQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u false) (fun _ => rfl) lower5
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (constQ false) (pairQ (compQ sndQ (compQ sndQ fstQ)) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u false) (fun _ => rfl) lower5
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (constQ true) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower9
  · exact wasted hp (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ sndQ)) (constQ true)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower9

def f11 (z : Bool × Bool × Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.1 && z.2.2.1) || (z.1 && z.2.2.2.1) || (z.2.1 && z.2.2.1 && z.2.2.2.1) || (z.2.1 && z.2.2.2.2) || (z.2.2.1 && z.2.2.2.2)

theorem lower11 : hard f11 5 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (compQ sndQ (compQ sndQ sndQ)) fstQ))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u false) (fun _ => rfl) lower5
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (compQ sndQ (compQ sndQ sndQ)) (compQ sndQ fstQ)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (constQ true) (pairQ (compQ sndQ (compQ sndQ sndQ)) (compQ sndQ fstQ)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (constQ true) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower9
  · exact wasted hp (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ sndQ)) (constQ true)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7

def f12 (z : Bool × Bool × Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.1 && z.2.2.1) || (z.2.1 && z.2.2.2.1) || (z.2.2.1 && z.2.2.2.2) || (z.2.2.2.1 && z.2.2.2.2)

theorem lower12 : hard f12 5 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ true) (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (compQ sndQ fstQ) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (constQ true) (pairQ (compQ sndQ (compQ sndQ sndQ)) (compQ sndQ fstQ)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ sndQ)) (pairQ (constQ true) (compQ sndQ fstQ)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (compQ sndQ (compQ sndQ sndQ)) (pairQ fstQ (pairQ (compQ sndQ fstQ) (constQ true)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7

def f13 (z : Bool × Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.2.2.1 && z.2.2.2)

theorem lower13 : hard f13 4 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ true) (pairQ fstQ (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower3
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ fstQ) (compQ sndQ sndQ))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower3
  · exact wasted hp (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ sndQ) (pairQ (constQ true) fstQ)))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower3
  · exact wasted hp (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ sndQ) (pairQ fstQ (constQ true))))
      (by rintro ⟨a,b,c⟩; decide +revert) (b := u true) (fun _ => rfl) lower3

def f14 (z : Bool × Bool × Bool × Bool × Bool) :=
  (z.1 && z.2.1) || (z.1 && z.2.2.1) || (z.1 && z.2.2.2.1) || (z.2.1 && z.2.2.1) || (z.2.2.2.1 && z.2.2.2.2)

theorem lower14 : hard f14 5 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ false) (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u false) (fun _ => rfl) lower13
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (constQ true) (pairQ (compQ sndQ (compQ sndQ fstQ)) (compQ sndQ (compQ sndQ sndQ))))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (compQ sndQ (compQ sndQ sndQ)) (pairQ (constQ true) (compQ sndQ fstQ)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower7
  · exact wasted hp (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (compQ sndQ (compQ sndQ sndQ)) (pairQ fstQ (constQ true)))))
      (by rintro ⟨a,b,c,d⟩; decide +revert) (b := u true) (fun _ => rfl) lower9

def f15 (z : Bool × Bool × Bool × Bool × Bool × Bool) :=
  (z.1 && z.2.1 && z.2.2.1) || (z.1 && z.2.1 && z.2.2.2.1) || (z.1 && z.2.1 && z.2.2.2.2.1) || (z.1 && z.2.2.1 && z.2.2.2.1) || (z.1 && z.2.2.1 && z.2.2.2.2.2) || (z.2.1 && z.2.2.2.1 && z.2.2.2.2.2) || (z.2.1 && z.2.2.2.2.1 && z.2.2.2.2.2) || (z.2.2.1 && z.2.2.2.1 && z.2.2.2.2.1) || (z.2.2.1 && z.2.2.2.2.1 && z.2.2.2.2.2) || (z.2.2.2.1 && z.2.2.2.2.1 && z.2.2.2.2.2)

theorem lower15 : hard f15 6 := by
  apply costs _ (by decide)
  rintro _ (⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨_,(⟨u,_,rfl⟩|⟨u,_,rfl⟩),rfl⟩),rfl⟩),rfl⟩),rfl⟩) _ hp
  · exact wasted hp (pairQ (constQ true) (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) (compQ sndQ (compQ sndQ (compQ sndQ sndQ))))))))
      (by rintro ⟨a,b,c,d,e⟩; decide +revert) (b := u true) (fun _ => rfl) lower10
  · exact wasted hp (pairQ fstQ (pairQ (constQ true) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (compQ sndQ (compQ sndQ (compQ sndQ sndQ))))))))
      (by rintro ⟨a,b,c,d,e⟩; decide +revert) (b := u true) (fun _ => rfl) lower11
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) (pairQ (constQ true) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ sndQ))) (compQ sndQ (compQ sndQ fstQ)))))))
      (by rintro ⟨a,b,c,d,e⟩; decide +revert) (b := u true) (fun _ => rfl) lower11
  · exact wasted hp (pairQ fstQ (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (constQ true) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ sndQ))) (compQ sndQ (compQ sndQ (compQ sndQ fstQ))))))))
      (by rintro ⟨a,b,c,d,e⟩; decide +revert) (b := u true) (fun _ => rfl) lower12
  · exact wasted hp (pairQ (compQ sndQ (compQ sndQ (compQ sndQ sndQ))) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ (constQ true) fstQ)))))
      (by rintro ⟨a,b,c,d,e⟩; decide +revert) (b := u true) (fun _ => rfl) lower14
  · exact wasted hp (pairQ (compQ sndQ (compQ sndQ (compQ sndQ sndQ))) (pairQ (compQ sndQ fstQ) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) (pairQ (compQ sndQ (compQ sndQ fstQ)) (pairQ fstQ (constQ true))))))
      (by rintro ⟨a,b,c,d,e⟩; decide +revert) (b := u true) (fun _ => rfl) lower14

abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool

-- Nine triples, with bcd restored only when the seventh bit is true.
def nine (z : Six) :=
  (z.1 && z.2.2.1 && z.2.2.2.2.1) || (z.2.1 && z.2.2.1 && z.2.2.2.2.1) || (z.1 && z.2.2.2.1 && z.2.2.2.2.1) || (z.2.1 && z.2.2.2.1 && z.2.2.2.2.1) || (z.1 && z.2.1 && z.2.2.2.2.2) || (z.1 && z.2.2.1 && z.2.2.2.2.2) || (z.2.1 && z.2.2.2.1 && z.2.2.2.2.2) || (z.2.2.1 && z.2.2.2.1 && z.2.2.2.2.2) || (z.1 && z.2.2.2.2.1 && z.2.2.2.2.2)

def six (z : Six) := nine z || (z.2.1 && z.2.2.1 && z.2.2.2.1)

theorem sixHard : hard six 6 := by
  apply lower lower15 (pairQ fstQ (pairQ (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ sndQ)))) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ))) (pairQ (compQ sndQ (compQ sndQ (compQ sndQ (compQ sndQ fstQ)))) (pairQ (compQ sndQ fstQ) (compQ sndQ (compQ sndQ fstQ)))))))
  rintro ⟨a,b,c,d,e,f⟩
  decide +revert

end CubeDepth
