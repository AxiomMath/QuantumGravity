import QG.Scalar.Scattering.LateTime.Angles.LateLocalFactors

/-! The two boost maps use a mass and an energy floor. At a screen
one also needs a floor for the energy after the boost. -/

noncomputable section
open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.LateLocal
open ScalarModel Canonical.HardShift

variable {X : Type} [NormedAddCommGroup X] {S : ℝ → Set X}
    {P q : ℝ → X → Four} {v a b : ℝ → X → Space3}

theorem null (hv : LateLocal S v) : LateLocal S (fun η x => nullVec (v η x)) :=
  hv.norm.pair hv

theorem total_momenta {n : ℕ} {k : ℝ → X → Shell n} (h : LateLocal S k) :
    LateLocal S (fun η x => total (k η x)) :=
  LateLocal.sum Finset.univ (fun i => (h.leg i).null)

theorem unit (hv : LateLocal S v) (h : LateFloor S (fun η x => ‖v η x‖)) :
    LateLocal S (fun η x => unitDirection (v η x)) :=
  (hv.norm.inv h).smul hv

theorem mass (h : LateLocal S P) (hm : LateFloor S (fun η x => invariantMass (P η x))) :
    LateLocal S (fun η x => invariantMass (P η x)) :=
  ((h.fst.neg.mul h.fst).add (h.snd.inner h.snd)).neg.sqrt_of_floor hm

theorem boost (h : LateLocal S P) (he : LateFloor S (fun η x => (P η x).1))
    (hm : LateFloor S (fun η x => invariantMass (P η x))) (hq : LateLocal S q) :
    LateLocal S (fun η x => boostTo (P η x) (q η x)) := by
  have m := h.mass hm
  have d := h.snd.inner hq.snd
  have hf : LateFloor S (fun η x => (P η x).1 + invariantMass (P η x)) :=
    he.mono fun _ _ _ => le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact (((h.fst.mul hq.fst).add d).div m hm).pair
    (hq.snd.add (((hq.fst.add (d.div (h.fst.add m) hf)).div m hm).smul h.snd))

omit [NormedAddCommGroup X] in
theorem reverse_floor (hm : LateFloor S (fun η x => invariantMass (P η x))) :
    LateFloor S (fun η x => invariantMass ((P η x).1,-(P η x).2)) := by
  simpa only [invariantMass,minkowski,inner_neg_left,inner_neg_right,neg_neg] using hm

theorem rest_frame (h : LateLocal S P) (he : LateFloor S (fun η x => (P η x).1))
    (hm : LateFloor S (fun η x => invariantMass (P η x))) (hq : LateLocal S q) :
    LateLocal S (fun η x => rest (P η x) (q η x)) :=
  (h.fst.pair h.snd.neg).boost he (reverse_floor hm) hq

theorem rest_leg (h : LateLocal S P) (hm : LateFloor S (fun η x => invariantMass (P η x)))
    (hv : LateLocal S v) (j : Fin 2) : LateLocal S (fun η x => restLeg (P η x) (v η x) j) := by
  have m := h.mass hm
  fin_cases j
  · exact (m.div_const 2).pair ((m.div_const 2).smul hv)
  · exact (m.div_const 2).pair ((m.neg.div_const 2).smul hv)

theorem rotate (ha : LateLocal S a) (hb : LateLocal S b)
    (ht : LateFloor S (fun η x => 1 + ⟪a η x,b η x⟫_ℝ)) (hv : LateLocal S v) :
    LateLocal S (fun η x => turn (a η x) (b η x) (v η x)) := by
  have skew {w : ℝ → X → Space3} (hw : LateLocal S w) :
      LateLocal S (fun η x => ⟪a η x,w η x⟫_ℝ • b η x - ⟪b η x,w η x⟫_ℝ • a η x) :=
    ((ha.inner hw).smul hb).sub ((hb.inner hw).smul ha)
  exact (hv.add (skew hv)).add ((((const 1).add (ha.inner hb)).inv ht).smul (skew (skew hv)))

theorem screen (h : LateLocal S P) (he : LateFloor S (fun η x => (P η x).1))
    (hm : LateFloor S (fun η x => invariantMass (P η x))) (hq : LateLocal S q)
    (hb : LateFloor S (fun η x => (boostTo (P η x) (q η x)).1)) (hv : LateLocal S v) :
    LateLocal S (fun η x => screenBoost (P η x) (q η x) (v η x)) := by
  have u := h.boost he hm ((const (0 : ℝ)).pair hv)
  have w := h.boost he hm hq
  exact u.snd.sub ((u.fst.div w.fst hb).smul w.snd)

end QG.Scalar.Scattering.LateLocal
