import QG.Scalar.Scattering.Collision.Angular.ScalarHard
import QG.Scalar.Scattering.Collision.Angular.ScalarPairEdgeSchur
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure

/-! The interior Born comparison and the absolute row bound at small scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel
open private angularSS_unwindowed scalar_direction_norm from QG.Scalar.Scattering.Collision.Angular.ScalarHard
open private scalarEdge_angle_scales from QG.Scalar.Scattering.Collision.Angular.ScalarPairEdgeSchur
open private edgeLong_le_pow from QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure

def subleadingRow (c : Constants) (A : CollisionData) (ξ r : ℝ) : ℝ :=
  angularSS c A ξ r / (4*Real.pi*ξ)

def subleadingBorn (r : ℝ) : ℝ :=
  (r*(1-r))⁻¹-2+r*(1-r)

theorem measurable_subleadingRow (c : Constants) (A : CollisionData) :
    Measurable (fun z : ℝ × ℝ => subleadingRow c A z.1 z.2) := by
  let n (r : ℝ) := (1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0
  let m (ξ : ℝ) := c.mass * Real.sqrt ξ
  let e (z : ℝ × ℝ) := (opposite (m z.1) (axis 2), opposite (m z.1) (n z.2))
  have he : Continuous e := by unfold e m n opposite; fun_prop
  have hK := (measurable_pairKernel A c true (fun _ => sc) (fun _ => sc)).comp he.measurable
  exact (Complex.continuous_re.measurable.comp hK).div (measurable_const.mul measurable_fst)

private theorem subleading_direction_norm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖(1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0‖ = 1 := by
  rcases hr.1.eq_or_lt with h | h
  · subst r
    simp [axis]
  rcases hr.2.eq_or_lt with h' | h'
  · subst r
    norm_num [norm_smul, axis]
  exact scalar_direction_norm ⟨h, h'⟩

/-- At sufficiently small physical scale the scalar charge part vanishes,
including at the two endpoints of the closed angular interval. -/
theorem subleadingRow_eq_scalarEdgePairValue (c : Constants) (A : CollisionData)
    {ξ r : ℝ} (hξ : 0 < ξ) (hsmall : ξ ≤ A.edge / 2) (hr : r ∈ Icc (0 : ℝ) 1) :
    subleadingRow c A ξ r = scalarEdgePairValue A ξ r / (4*Real.pi*ξ) := by
  let m := c.mass * Real.sqrt ξ
  let n := (1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0
  let u : Angle := ⟨axis 2, by simp [axis]⟩
  let v : Angle := ⟨n, by
    simpa only [Metric.mem_sphere, dist_zero_right] using subleading_direction_norm hr⟩
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hScale : c.G * invariantMass (total (opposite m u.val)) ^ 2 / c.hbar = ξ := by
    rw [opposite_total m hm u, invariantMass_rest m hm.le]
    dsimp only [m, Constants.mass]
    rw [mul_pow, Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le), Real.sq_sqrt hξ.le]
    field_simp [c.gravity.ne', c.quantum.ne']
  have hDir (a : Angle) : unitDirection (opposite m a.val 0) = a.val := by
    have ha := mem_sphere_zero_iff_norm.mp a.property
    change unitDirection ((m / 2) • a.val) = a.val
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (half_pos hm).le, ha, mul_one,
      inv_smul_smul₀ (half_pos hm).ne']
  have hLead : lead (fun _ : Fin 2 => sc) = 0 := by simp [lead]
  have hCos : pairCos (opposite m u.val) (opposite m v.val) (fun _ => sc) (fun _ => sc) =
      1 - 2*r := by
    simp only [pairCos, opposite_total m hm u, rest_at_rest m hm, hLead, nullVec, hDir]
    change ⟪axis 2, n⟫_ℝ = _
    have h22 : ⟪axis 2, axis 2⟫_ℝ = 1 := by simp [axis]
    have h20 : ⟪axis 2, axis 0⟫_ℝ = 0 := by
      norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp only [n, inner_add_right, real_inner_smul_right, h22, h20, mul_one, mul_zero, add_zero]
  have hW := (scalarEdge_angle_scales hξ hr).2.2.1.2.trans hsmall
  have hz : 2 * (ξ * Real.sqrt (1 - r*(1-r)) / A.edge) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ A.small.2.1, one_mul]
    linarith
  change (pairKernel A c true (opposite m u.val) (opposite m v.val)
    (fun _ => sc) (fun _ => sc)).re / (4*Real.pi*ξ) = _
  unfold pairKernel
  dsimp only
  rw [hScale, hCos, show (1 - (1 - 2*r))/2 = r by ring]
  have hScalar : allScalar (fun _ : Fin 2 => sc) := fun _ => rfl
  simp only [hScalar, true_and, ite_true, Complex.ofReal_re]
  unfold scalarEdgePairValue
  dsimp only
  rw [CollisionData.zeta, A.step.2.1 _ hz, sub_zero, sub_self]
  simp only [zero_mul, add_zero]

private theorem subleading_interior_error_bound (A : CollisionData) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1,
      t * (1152 * (scalarLoopLogBound (t^8) (t^2) A.μ)^2 +
        96 * scalarLoopLogBound (t^8) (t^2) A.μ + 3*|A.contact|) ≤ M := by
  let K := 10 + |Real.log (A.μ^2)| + Real.pi
  let L := 1152*K^2 + 96*K + 3*|A.contact|
  let J₀ := (2 : ℝ)^2 * (Nat.factorial 2 : ℝ) * Real.sqrt (2 * Real.exp 1)
  refine ⟨L*J₀, by positivity, fun t ht => ?_⟩
  let J := 1+Real.log (2/t)
  have hJ : 1 ≤ J := by
    have h := Real.log_nonneg ((one_le_div ht.1).mpr (ht.2.trans (by norm_num : (1 : ℝ) ≤ 2)))
    dsimp only [J]
    linarith
  have hl : |Real.log t| ≤ Real.log (2/t) := by
    rw [Real.log_div two_ne_zero ht.1.ne', abs_of_nonpos (Real.log_nonpos ht.1.le ht.2)]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hH : scalarLoopLogBound (t^8) (t^2) A.μ ≤ K * J := by
    unfold scalarLoopLogBound
    rw [Real.log_pow, abs_mul, Real.log_inv, Real.log_pow]
    norm_num only [Nat.cast_ofNat, abs_of_nonneg (show 0 ≤ (8 : ℝ) by norm_num)]
    have hn := neg_le_abs (Real.log t)
    have hJ0 : 1+|Real.log t| ≤ J := add_le_add_right hl 1
    calc
      _ ≤ K * (1 + |Real.log t|) := by
        dsimp only [K]
        nlinarith [abs_nonneg (Real.log t),
          mul_nonneg Real.pi_pos.le (abs_nonneg (Real.log t)),
          mul_nonneg (abs_nonneg (Real.log (A.μ^2))) (abs_nonneg (Real.log t))]
      _ ≤ K * J := mul_le_mul_of_nonneg_left hJ0 (by positivity)
  have hH₀ := scalarLoopLogBound_nonneg (ξ := t^8) (μ := A.μ) (pow_pos ht.1 2)
    (by simpa only [one_pow] using pow_le_pow_left₀ ht.1.le ht.2 2)
  have hJ₂ : J ≤ J^2 := by nlinarith [mul_nonneg (show 0 ≤ J by linarith) (sub_nonneg.mpr hJ)]
  have hJ₁ : 1 ≤ J^2 := hJ.trans hJ₂
  have hP : 1152 * (scalarLoopLogBound (t^8) (t^2) A.μ)^2 +
      96 * scalarLoopLogBound (t^8) (t^2) A.μ + 3*|A.contact| ≤ L*J^2 := by
    have hsq : (scalarLoopLogBound (t^8) (t^2) A.μ)^2 ≤ K^2 * J^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hH₀ hH 2
    have hlin := hH.trans (mul_le_mul_of_nonneg_left hJ₂ (show 0 ≤ K by positivity))
    calc
      _ ≤ 1152 * (K^2*J^2) + 96 * (K*J^2) + (3*|A.contact|)*J^2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (mul_le_mul_of_nonneg_left hlin (by norm_num)))
          (le_mul_of_one_le_right (by positivity) hJ₁)
      _ = _ := by dsimp only [L]; ring
  have htSqrt : t ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by nlinarith [mul_le_of_le_one_right ht.1.le ht.2])
  have hLog : t * J^2 ≤ J₀ := (mul_le_mul_of_nonneg_right htSqrt (sq_nonneg _)).trans
    (sqrt_mul_one_add_log_two_div_pow_le ht 2)
  exact (mul_le_mul_of_nonneg_left hP ht.1.le).trans (by
    rw [show t * (L * J^2) = L * (t * J^2) by ring]
    exact mul_le_mul_of_nonneg_left hLog (by positivity))

theorem subleadingRow_interior (c : Constants) (A : CollisionData) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) 1, t^2 ≤ r*(1-r) →
      |subleadingRow c A (t^8) r - subleadingBorn r| ≤ t := by
  obtain ⟨M, _, hM⟩ := subleading_interior_error_bound A
  have hCont : Continuous (fun t : ℝ => t^8) := continuous_id.pow 8
  have hScale : ∀ᶠ t in 𝓝[>] (0 : ℝ), t^8 < min (A.edge/2) (Real.exp (-1)) := by
    have hp : (fun t : ℝ => t^8) 0 < (fun _ : ℝ => min (A.edge/2) (Real.exp (-1))) 0 := by
      simpa only [zero_pow (by decide : (8 : ℕ) ≠ 0)] using
        lt_min (half_pos A.small.2.1) (Real.exp_pos (-1))
    exact (hCont.continuousAt.eventually_lt continuousAt_const hp).filter_mono nhdsWithin_le_nhds
  have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), M*t^4 ≤ 4*Real.pi := by
    have hc : Continuous (fun t : ℝ => M*t^4) := continuous_const.mul (continuous_id.pow 4)
    have hp : (fun t : ℝ => M*t^4) 0 < (fun _ : ℝ => 4*Real.pi) 0 := by
      change M*(0 : ℝ)^4 < 4*Real.pi
      simp [Real.pi_pos]
    exact ((hc.continuousAt.eventually_lt continuousAt_const hp).filter_mono nhdsWithin_le_nhds).mono
      (fun _ h => h.le)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : 0 < (1/2 : ℝ)), hScale, hSmall] with t ht hScale hSmall
  intro r hr hFloor
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hξ := pow_pos ht.1 8
  let d := r*(1-r)
  let w := t^8 * Real.sqrt (1-d)
  let v := d/(1-d)^(3/2 : ℝ)
  obtain ⟨_, _, hw, hv, _⟩ := scalarEdge_angle_scales hξ (Ioo_subset_Icc_self hr)
  have hwPos : 0 < w := (half_pos hξ).trans_le hw.1
  have hwEdge : w ≤ A.edge/2 := hw.2.trans (hScale.le.trans (min_le_left _ _))
  have hLong : edgeLong w ≤ w := by
    have hWE : w ≤ Real.exp (-1) :=
      hw.2.trans (hScale.le.trans (min_le_right (A.edge/2) (Real.exp (-1))))
    simpa only [pow_one] using edgeLong_le_pow 1 hwPos (by simpa only [Nat.cast_one] using hWE)
  have hPow : 2*t^8 ≤ t^2 := by
    have h6 : t^6 ≤ (1/2 : ℝ)^6 := pow_le_pow_left₀ ht.1.le ht.2 6
    calc
      _ = (2*t^6)*t^2 := by ring
      _ ≤ t^2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith only [h6])
  have hQ := edgeQ_one A ⟨hwPos, hwEdge.trans (half_le_self A.small.2.1.le)⟩
    (show 2*edgeLong w ≤ v from
      (mul_le_mul_of_nonneg_left (hLong.trans hw.2) (by norm_num)).trans (hPow.trans (hFloor.trans hv)))
  have hα : A.zeta (w/A.edge) = 1 := by
    have hz : 2*(w/A.edge) ≤ 1 := by rw [← mul_div_assoc, div_le_iff₀ A.small.2.1, one_mul]; linarith
    rw [CollisionData.zeta, A.step.2.1 _ hz, sub_zero]
  have hRow := angularSS_unwindowed c A hξ hr
    ⟨hwEdge.trans (half_le_self A.small.2.1.le), hα, hQ⟩
  let L := 1152*(scalarLoopLogBound (t^8) (t^2) A.μ)^2 +
    96*scalarLoopLogBound (t^8) (t^2) A.μ + 3*|A.contact|
  let p := 4*Real.pi
  have hp : 0 < p := by positivity
  have hP := norm_loopInput_le_fraction_floor A.contact hξ hr (pow_pos ht.1 2) hFloor A.small.1
  have hD : 0 < d := (pow_pos ht.1 2).trans_le hFloor
  have hL : 0 ≤ L := by
    have : 0 ≤ scalarLoopLogBound (t^8) (t^2) A.μ :=
      scalarLoopLogBound_nonneg (pow_pos ht.1 2)
        (by simpa only [one_pow] using pow_le_pow_left₀ ht.1.le ht'.2 2)
    positivity
  have hDiff : subleadingRow c A (t^8) r - subleadingBorn r =
      (loopInput (t^8) r A.μ A.contact).re / (p*t^8) := by
    rw [subleadingRow, hRow]
    unfold subleadingBorn
    dsimp only [p]
    field_simp [Real.pi_ne_zero, ht.1.ne']
    ring
  rw [hDiff, abs_div, abs_of_pos (mul_pos hp hξ)]
  calc
    _ ≤ ‖loopInput (t^8) r A.μ A.contact‖ / (p*t^8) :=
      div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (mul_pos hp hξ).le
    _ ≤ ((t^8)^2 / d * L) / (p*t^8) := div_le_div_of_nonneg_right hP (mul_pos hp hξ).le
    _ ≤ ((t^8)^2 / t^2 * L) / (p*t^8) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
          (pow_pos ht.1 2) hFloor) hL) (mul_pos hp hξ).le
    _ = (t * (t*L) * t^4) / p := by field_simp [hp.ne', ht.1.ne']
    _ ≤ t := by
      apply (div_le_iff₀ hp).mpr
      have hLM : (t*L)*t^4 ≤ p := (mul_le_mul_of_nonneg_right (hM t ht') (by positivity)).trans hSmall
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hLM ht.1.le

theorem subleadingRow_angular_integrable (c : Constants) (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : Angle,
      let H := fun l : Angle => subleadingRow c A (t^8) ((1-⟪a.val,l.val⟫_ℝ)/2)
      Integrable H phaseTwo ∧
        8*Real.pi*(∫ l, |H l| ∂phaseTwo) ≤ C*(1+|Real.log t|)^6 := by
  obtain ⟨C, hC, hEdge⟩ := scalarEdgePairValue_angular_integral_small A
  let K := 9+|Real.log (2 : ℝ)|
  refine ⟨2*C*K^6, by positivity, ?_⟩
  have hCont : Continuous (fun t : ℝ => t^8) := continuous_id.pow 8
  have hScale : ∀ᶠ t in 𝓝[>] (0 : ℝ), t^8 < A.edge/2 := by
    have hp : (fun t : ℝ => t^8) 0 < (fun _ : ℝ => A.edge/2) 0 := by
      simpa only [zero_pow (by decide : (8 : ℕ) ≠ 0)] using half_pos A.small.2.1
    exact (hCont.continuousAt.eventually_lt continuousAt_const hp).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hScale] with t ht hScale
  intro a H
  let f := fun l : Angle => (1-⟪a.val,l.val⟫_ℝ)/2
  let E := fun l : Angle => scalarEdgePairValue A (t^8) (f l)
  let J := 1+Real.log (2/(t^8))
  let p := 4*Real.pi*t^8
  have hξ : t^8 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos ht.1 8, by
    simpa only [one_pow] using pow_le_pow_left₀ ht.1.le ht.2 8⟩
  have hp : 0 < p := mul_pos (by positivity) hξ.1
  have hEq (l : Angle) : H l = E l / p := by
    have hb := abs_le.mp (angle_fraction a l).1
    exact subleadingRow_eq_scalarEdgePairValue c A hξ.1 hScale.le ⟨by change 0 ≤ (1-⟪a.val,l.val⟫_ℝ)/2; linarith [hb.2],
      by change (1-⟪a.val,l.val⟫_ℝ)/2 ≤ 1; linarith [hb.1]⟩
  have hf : Continuous f := by unfold f; fun_prop
  have hArgs : Measurable (fun l : Angle => (t^8, f l)) :=
    measurable_const.prodMk hf.measurable
  have hH : Measurable H := by
    change Measurable ((fun z : ℝ × ℝ => subleadingRow c A z.1 z.2) ∘
      (fun l : Angle => (t^8, f l)))
    exact (measurable_subleadingRow c A).comp hArgs
  have hEeq : E = fun l => H l * p := by
    funext l
    rw [hEq l, div_mul_cancel₀ _ hp.ne']
  have hEmeas : Measurable E := by rw [hEeq]; exact hH.mul_const p
  have hEb : (∫⁻ l, ENNReal.ofReal |E l| ∂phaseTwo) ≤ ENNReal.ofReal (C*t^8*J^6) :=
    hEdge (t^8) hξ a
  have hIntE : Integrable E phaseTwo := by
    refine ⟨hEmeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simp_rw [← ofReal_norm, Real.norm_eq_abs]
    exact hEb.trans_lt ENNReal.ofReal_lt_top
  have hInt : Integrable H phaseTwo := by
    rw [show H = fun l => E l / p from funext hEq]
    exact hIntE.div_const p
  have hReal : (∫ l, |E l| ∂phaseTwo) ≤ C*t^8*J^6 := by
    have hb : (∫⁻ l, ‖E l‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C*t^8*J^6) := by
      simpa only [← ofReal_norm, Real.norm_eq_abs] using hEb
    rw [← ofReal_integral_norm_eq_lintegral_enorm hIntE] at hb
    simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hJ : J ≤ K*(1+|Real.log t|) := by
    dsimp only [J]
    rw [Real.log_div two_ne_zero (pow_ne_zero 8 ht.1.ne'), Real.log_pow]
    dsimp only [K]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [le_abs_self (Real.log (2 : ℝ)), neg_le_abs (Real.log t), abs_nonneg (Real.log t),
      mul_nonneg (abs_nonneg (Real.log (2 : ℝ))) (abs_nonneg (Real.log t))]
  have hJ0 : 0 ≤ J := by
    have := Real.log_nonneg ((one_le_div hξ.1).2 (hξ.2.trans (by norm_num : (1 : ℝ) ≤ 2)))
    dsimp only [J]
    linarith
  refine ⟨hInt, ?_⟩
  simp_rw [hEq, abs_div, abs_of_pos hp]
  rw [integral_div]
  calc
    _ ≤ 8*Real.pi*((C*t^8*J^6)/p) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hReal hp.le) (by positivity)
    _ = 2*C*J^6 := by dsimp only [p]; field_simp [Real.pi_ne_zero, ht.1.ne']; ring
    _ ≤ 2*C*K^6*(1+|Real.log t|)^6 := by
      rw [mul_assoc (2*C), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0 hJ 6) (by positivity)

end QG.Scalar.Scattering
