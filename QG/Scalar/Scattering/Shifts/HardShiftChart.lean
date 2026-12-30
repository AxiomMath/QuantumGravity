import QG.Canonical.HardShift
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz

/-! The exact double-boost output chart for the lower hard shift.  The
angular integration is the invariant two-body sphere of the complement
in the rest frame of the full marked total. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

def hardShiftComplement (P : Four) (q : Space3) : Four :=
  rest P (P - nullVec q)

def hardShiftTriple (P : Four) (q : Space3) (n : Angle) : Shell 3 :=
  Fin.snoc (fun j : Fin 2 => (boostTo P (nullVec (boostedRestPair (hardShiftComplement P q) n j))).2) q

private theorem hardShift_chart_complement_cone {P : Four} (hP : P ∈ futureCone)
    {q : Space3} (hq : P - nullVec q ∈ futureCone) : hardShiftComplement P q ∈ futureCone := by
  have hPr : ‖-P.2‖ < P.1 := by simpa only [norm_neg, futureCone, mem_ofPred_eq] using hP
  exact lorentz_mem_futureCone (pairBoost (P.1, -P.2) hPr) hq

theorem hardShiftTriple_total {P : Four} (hP : P ∈ futureCone)
    {q : Space3} (hq : P - nullVec q ∈ futureCone) (n : Angle) :
    total (hardShiftTriple P q n) = P := by
  let Q := hardShiftComplement P q
  have hQ := hardShift_chart_complement_cone hP hq
  have hnull (j : Fin 2) : nullVec (boostTo P (nullVec (boostedRestPair Q n j))).2 =
      boostTo P (nullVec (boostedRestPair Q n j)) :=
    Prod.ext (boostTo_null_energy P hP _).symm rfl
  rw [hardShiftTriple, total_shell_snoc]
  change total (fun j : Fin 2 => (boostTo P (nullVec (boostedRestPair Q n j))).2) + nullVec q = P
  have hsum : total (fun j : Fin 2 => (boostTo P (nullVec (boostedRestPair Q n j))).2) =
      boostTo P Q := by
    calc
      _ = (pairBoost P hP).L (∑ j : Fin 2, nullVec (boostedRestPair Q n j)) := by
        simp only [total, hnull, map_sum]
        rfl
      _ = _ := congrArg (boostTo P) (total_boostedRestPair Q hQ n)
  rw [hsum]
  change boostTo P (rest P (P - nullVec q)) + nullVec q = P
  rw [boostTo_rest P hP, sub_add_cancel]

theorem hardShiftTriple_direction {P : Four} (hP : P ∈ futureCone)
    {q : Space3} (hq : P - nullVec q ∈ futureCone) (n : Angle) :
    direction (hardShiftTriple P q n) = n.val := by
  let Q := hardShiftComplement P q
  let m := invariantMass Q
  have hQ := hardShift_chart_complement_cone hP hq
  have hm : 0 < m := invariantMass_pos_of_future Q hQ
  have hn : ‖n.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using n.property
  have hlast : hardShiftTriple P q n 2 = q := Fin.snoc_last _ _
  have hfirst : hardShiftTriple P q n 0 =
      (boostTo P (nullVec ((boostTo Q (nullVec ((m/2) • n.val))).2))).2 := by
    rw [hardShiftTriple, show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, Fin.snoc_castSucc]
    rfl
  unfold direction recoil
  rw [hardShiftTriple_total hP hq, hlast, hfirst]
  rw [show ∀ v : Space3, nullVec (boostTo P (nullVec v)).2 = boostTo P (nullVec v)
    from fun v => Prod.ext (boostTo_null_energy P hP v).symm rfl, rest_boostTo P hP]
  change unitDirection (rest Q
    (nullVec (boostTo Q (nullVec ((m / 2) • n.val))).2)).2 = n.val
  rw [show ∀ v : Space3, nullVec (boostTo Q (nullVec v)).2 = boostTo Q (nullVec v)
    from fun v => Prod.ext (boostTo_null_energy Q hQ v).symm rfl, rest_boostTo Q hQ]
  change unitDirection ((m / 2) • n.val) = n.val
  rw [unitDirection, norm_smul, Real.norm_of_nonneg (half_pos hm).le, hn, mul_one, smul_smul,
    inv_mul_cancel₀ (half_pos hm).ne', one_smul]

/-- The full invariant occupation-three fibre in the two successive
rotationless boosts used by the canonical raising kernel. -/
theorem hardShiftTriple_fibre (P : Four) (hP : P ∈ futureCone)
    {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral 1 P F =
      ∫⁻ q in {q : Space3 | P - nullVec q ∈ futureCone},
        ∫⁻ n : Angle, F (hardShiftTriple P q n) ∂phaseTwo ∂occupationLegMeasure := by
  have hdomain : MeasurableSet {q : Space3 | P - nullVec q ∈ futureCone} := by
    apply isOpen_futureCone.measurableSet.preimage
    unfold nullVec
    fun_prop
  simp only [occupationFibreIntegral]
  rw [← lintegral_indicator hdomain]
  refine lintegral_congr fun q => ?_
  by_cases hq : P - nullVec q ∈ futureCone
  · have hq' : q ∈ {q : Space3 | P - nullVec q ∈ futureCone} := hq
    rw [ite_eq_left hq, indicator_of_mem hq']
    let Q := hardShiftComplement P q
    have hQ := hardShift_chart_complement_cone hP hq
    have hFq : Measurable (fun p : Shell 2 => F (Fin.snoc p q)) :=
      hF.comp ((measurable_shell_snoc 2).comp (measurable_id.prodMk measurable_const))
    have h := lintegral_boostedRestPair_lorentz (pairBoost P hP) Q hQ hFq
    change (∫⁻ n : Angle, F (Fin.snoc (boostedRestPair (boostTo P Q) n) q) ∂phaseTwo) = _ at h
    rw [show boostTo P Q = P - nullVec q from boostTo_rest P hP _] at h
    exact h
  · have hq' : q ∉ {q : Space3 | P - nullVec q ∈ futureCone} := hq
    rw [ite_eq_right hq, indicator_of_notMem hq']

end QG.Scalar.Scattering
