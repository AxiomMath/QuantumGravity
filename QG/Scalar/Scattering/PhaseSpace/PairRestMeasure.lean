import QG.Scalar.Scattering.Collision.Angular.AngularBoostMeasure
import QG.Scalar.Scattering.PhaseSpace.PairPhaseSpace

/-! Rest-frame coordinates identify the invariant two-body fibres. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- A rest pair of invariant mass `invariantMass P` transported to the lab. -/
def boostedRestPair (P : Four) (n : Angle) : Shell 2 :=
  fun j => (boostTo P (nullVec (opposite (invariantMass P) n.val j))).2

@[simp] theorem boostAngle_val (P : Four) (hP : ‖P.2‖ < P.1) (n : Angle) :
    (boostAngle P hP n).val = unitDirection (boostMomentum P n.val) := by
  change ((homeomorphUnitSphereProd Space3 _).1).val = _
  simp [unitDirection, homeomorphUnitSphereProd_apply_fst_coe]

private theorem norm_angle (n : Angle) : ‖n.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using n.property

theorem boostTo_add (P q r : Four) :
    boostTo P (q + r) = boostTo P q + boostTo P r := by
  let m := invariantMass P
  apply Prod.ext
  · change (P.1 * (q.1 + r.1) + ⟪P.2, q.2 + r.2⟫_ℝ) / m =
      (P.1 * q.1 + ⟪P.2, q.2⟫_ℝ) / m + (P.1 * r.1 + ⟪P.2, r.2⟫_ℝ) / m
    rw [inner_add_right]
    ring
  · change q.2 + r.2 + (((q.1 + r.1) + ⟪P.2, q.2 + r.2⟫_ℝ / (P.1 + m)) / m) • P.2 =
      q.2 + ((q.1 + ⟪P.2, q.2⟫_ℝ / (P.1 + m)) / m) • P.2 +
        (r.2 + ((r.1 + ⟪P.2, r.2⟫_ℝ / (P.1 + m)) / m) • P.2)
    rw [inner_add_right, show ((q.1 + r.1) + (⟪P.2, q.2⟫_ℝ + ⟪P.2, r.2⟫_ℝ) / (P.1 + m)) / m =
      (q.1 + ⟪P.2, q.2⟫_ℝ / (P.1 + m)) / m + (r.1 + ⟪P.2, r.2⟫_ℝ / (P.1 + m)) / m by ring,
      add_smul]
    abel

private theorem boostMomentum_smul_nonneg (P : Four) {r : ℝ} (hr : 0 ≤ r) (x : Space3) :
    boostMomentum P (r • x) = r • boostMomentum P x := by
  let m := invariantMass P
  change r • x + ((‖r • x‖ + ⟪P.2, r • x⟫_ℝ / (P.1 + m)) / m) • P.2 =
    r • (x + ((‖x‖ + ⟪P.2, x⟫_ℝ / (P.1 + m)) / m) • P.2)
  rw [norm_smul, Real.norm_of_nonneg hr, real_inner_smul_right, smul_add, smul_smul]
  congr 2
  ring

theorem total_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1) (n : Angle) :
    total (boostedRestPair P n) = P := by
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hn (j : Fin 2) : nullVec (boostedRestPair P n j) =
      boostTo P (nullVec (opposite m n.val j)) := by
    exact Prod.ext (boostTo_null_energy P hP (opposite m n.val j)).symm rfl
  simp only [total, hn, Fin.sum_univ_two, ← boostTo_add]
  have ht := opposite_total m hm n
  simp only [total, Fin.sum_univ_two] at ht
  rw [ht]
  simp [boostTo, m, hm.ne']

/-- Lab coordinates recover both boosted rest momenta from the direction of
the first leg. -/
theorem boostedRestPair_eq_pairAtTotal (P : Four) (hP : ‖P.2‖ < P.1) (n : Angle) :
    boostedRestPair P n = pairAtTotal P (boostAngle P hP n) := by
  let m := invariantMass P
  let a := boostAngle P hP n
  let k := boostedRestPair P n
  let u := boostMomentum P n.val
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hlab : a.val = ‖u‖⁻¹ • u := boostAngle_val P hP n
  have hu : ‖u‖ ≠ 0 := by
    intro h
    have ha := norm_angle a
    simp [hlab, h] at ha
  have h₀ : k 0 = ‖k 0‖ • a.val := by
    rw [hlab]
    change boostMomentum P ((m / 2) • n.val) =
      ‖boostMomentum P ((m / 2) • n.val)‖ • (‖u‖⁻¹ • u)
    rw [boostMomentum_smul_nonneg P (half_pos hm).le]
    change (m / 2) • u = ‖(m / 2) • u‖ • (‖u‖⁻¹ • u)
    rw [norm_smul, Real.norm_of_nonneg (half_pos hm).le, smul_smul, mul_assoc,
      mul_inv_cancel₀ hu, mul_one]
  have ht := total_boostedRestPair P hP n
  have hv : k 0 + k 1 = P.2 := by
    simpa only [k, total, nullVec, Fin.sum_univ_two, Prod.snd_add] using congrArg Prod.snd ht
  have he : ‖k 0‖ + ‖k 1‖ = P.1 := by
    simpa only [k, total, nullVec, Fin.sum_univ_two, Prod.fst_add] using congrArg Prod.fst ht
  have h₁ : k 1 = P.2 - k 0 := eq_sub_of_add_eq' hv
  have hr : ‖k 0‖ = pairRadius P a := by
    apply pairRadius_unique hP a
    rwa [← h₀, ← h₁]
  funext j
  change k j = pairAtTotal P a j
  fin_cases j
  · exact h₀.trans (congrArg (fun r : ℝ => r • a.val) hr)
  · exact h₁.trans (congrArg (P.2 - ·) (h₀.trans (congrArg (fun r : ℝ => r • a.val) hr)))

private theorem measurable_pairAtTotal_fixed (P : Four) : Measurable (pairAtTotal P) := by
  have hr : Measurable (pairRadius P) := by
    unfold pairRadius
    fun_prop
  rw [measurable_pi_iff]
  intro j
  fin_cases j
  · exact hr.smul measurable_subtype_coe
  · exact measurable_const.sub (hr.smul measurable_subtype_coe)

/-- The lab-direction fibre with the angular density equals the unweighted
rest-frame fibre in the canonical phase-space measure. -/
theorem lintegral_pairAtTotal_eq_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ n : Angle, boostAngleDensity P n * F (pairAtTotal P n) ∂phaseTwo) =
      ∫⁻ n : Angle, F (boostedRestPair P n) ∂phaseTwo := by
  let G := fun n : Angle => F (pairAtTotal P n)
  have hG : Measurable G := hF.comp (measurable_pairAtTotal_fixed P)
  have hD : Measurable (boostAngleDensity P) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  calc
    _ = ∫⁻ n, G n ∂phaseTwo.withDensity (boostAngleDensity P) :=
      (lintegral_withDensity_eq_lintegral_mul phaseTwo hD hG).symm
    _ = ∫⁻ n, G (boostAngle P hP n) ∂phaseTwo := by
      rw [← map_boostAngle_phaseTwo P hP, lintegral_map hG (boostAngle_continuous P hP).measurable]
    _ = _ := lintegral_congr fun n => congrArg F (boostedRestPair_eq_pairAtTotal P hP n).symm

/-- Both legs of the boosted rest pair are nonzero and its total is timelike. -/
theorem massShell_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1) (n : Angle) :
    massShell (boostedRestPair P n) := by
  refine ⟨?_, ?_⟩
  · rw [boostedRestPair_eq_pairAtTotal P hP]
    obtain ⟨h₀, h₁⟩ := pairAtTotal_energies hP (boostAngle P hP n)
    intro j
    fin_cases j
    · exact norm_pos_iff.mp ((pairRadius_pos hP _).trans_eq h₀.symm)
    · exact norm_pos_iff.mp ((sub_pos.mpr (pairRadius_lt hP _)).trans_eq h₁.symm)
  · rw [total_boostedRestPair P hP]
    exact invariantMass_pos_of_future P hP

end QG.Scalar.Scattering
