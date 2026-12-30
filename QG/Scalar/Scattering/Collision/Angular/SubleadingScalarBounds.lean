import QG.Scalar.Scattering.Collision.Angular.SubleadingInterior
import QG.Scalar.Scattering.Collision.Angular.ScalarPairLogSchur

/-! Uniform and weighted bounds for the scalar angular row and its exchange symmetry. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel
open private subleading_direction_norm from QG.Scalar.Scattering.Collision.Angular.SubleadingInterior
open private abs_scalarEdgePairValue_le scalarEdgeCoeff scalarEdgeCoeff_nonneg
  from QG.Scalar.Scattering.Collision.Angular.ScalarPairEdgeSchur

private def scalarBoundsCharge (A : CollisionData) (ξ r : ℝ) : ℝ :=
  let d := r*(1-r)
  let w := ξ * Real.sqrt (1-d)
  let v := d / (1-d)^(3/2 : ℝ)
  (1-A.zeta (w/A.edge))*Real.pi*A.u (4*w/v)

private theorem scalarBounds_angular_split (c : Constants) (A : CollisionData)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : r ∈ Icc (0 : ℝ) 1) :
    angularSS c A ξ r = scalarEdgePairValue A ξ r + scalarBoundsCharge A ξ r ∧
    (let m := c.mass * Real.sqrt ξ
     let n := (1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0
     (scalarChargePairEntry A c (opposite m (axis 2)) (opposite m n)
       (fun _ => sc) (fun _ => sc)).re = scalarBoundsCharge A ξ r) := by
  let m := c.mass * Real.sqrt ξ
  let n := (1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0
  let u : Angle := ⟨axis 2, by simp [axis]⟩
  let v : Angle := ⟨n, by
    simpa only [Metric.mem_sphere, dist_zero_right] using subleading_direction_norm hr⟩
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hP : ‖((m, 0) : Four).2‖ < ((m, 0) : Four).1 := by simpa only [norm_zero] using hm
  have hScale : c.G * invariantMass (total (opposite m u.val))^2 / c.hbar = ξ := by
    rw [opposite_total m hm u, invariantMass_rest m hm.le]
    dsimp only [m, Constants.mass]
    rw [mul_pow, Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le), Real.sq_sqrt hξ.le]
    field_simp [c.gravity.ne', c.quantum.ne']
  have hCos : pairCos (opposite m u.val) (opposite m v.val) (fun _ => sc) (fun _ => sc) = 1-2*r := by
    rw [← boostedRestPair_at_rest hm u, ← boostedRestPair_at_rest hm v,
      pairCos_boostedRestPair _ hP]
    simp only [lead]
    change ⟪axis 2, n⟫_ℝ = _
    have h22 : ⟪axis 2, axis 2⟫_ℝ = 1 := by simp [axis]
    have h20 : ⟪axis 2, axis 0⟫_ℝ = 0 := by
      norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp only [n, inner_add_right, real_inner_smul_right, h22, h20, mul_one, mul_zero, add_zero]
  have hScalar : allScalar (fun _ : Fin 2 => sc) := fun _ => rfl
  have hFrac : (1 - (1-2*r))/2 = r := by ring
  have hCharge : (scalarChargePairEntry A c (opposite m u.val) (opposite m v.val)
      (fun _ => sc) (fun _ => sc)).re = scalarBoundsCharge A ξ r := by
    simp only [scalarChargePairEntry, hScalar, and_self, ite_true, scalarPairArgs, hScale, hCos,
      hFrac, Complex.ofReal_re]
    rfl
  refine ⟨?_, hCharge⟩
  change (pairKernel A c true (opposite m u.val) (opposite m v.val) (fun _ => sc) (fun _ => sc)).re = _
  rw [pairKernel_split_scalarCharge A c _ _ _ _ _ hScalar hScalar]
  simp only [Complex.add_re, Complex.ofReal_re, hScale, hCos, hFrac, hCharge]
  rfl

/-- The absolute scalar angular row is bounded on the full angular interval
at each positive scale. -/
theorem subleadingRow_bounded (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C ≥ (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, |subleadingRow c A ξ r| ≤ C := by
  obtain ⟨B, hB, hCharge⟩ := norm_scalarChargePairEntry_le A c
  obtain ⟨ε, hε, hShort⟩ := edgeShort_lower A (half_pos hξ) (half_le_self hξ.le)
  let η := min 1 (fractionPower*ε)
  let p := 4*Real.pi*ξ
  have hp : 0 < p := by positivity
  have hη : 0 < η := lt_min one_pos (mul_pos fractionPower_pos hε)
  have hCoeff : 0 ≤ scalarEdgeCoeff A ξ η := scalarEdgeCoeff_nonneg A hξ.le hη (min_le_left _ _)
  refine ⟨(scalarEdgeCoeff A ξ η * η⁻¹ + B) / p, by positivity, fun r hr => ?_⟩
  let d := r*(1-r)
  have hFloor (w : ℝ) (hw : w ∈ Icc (ξ/2) ξ) (_ : w ≤ A.edge) :
      η ≤ fractionPower * edgeShort A w :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hShort w hw) fractionPower_pos.le)
  have hEdge : |scalarEdgePairValue A ξ r| ≤ scalarEdgeCoeff A ξ η * η⁻¹ := by
    have h := abs_scalarEdgePairValue_le A hξ hr hη hFloor
    change |scalarEdgePairValue A ξ r| ≤ if η ≤ d then scalarEdgeCoeff A ξ η*d⁻¹ else 0 at h
    by_cases hd : η ≤ d
    · rw [ite_eq_left hd] at h
      exact h.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hη hd) hCoeff)
    · rw [ite_eq_right hd] at h
      exact h.trans (mul_nonneg hCoeff (inv_nonneg.mpr hη.le))
  obtain ⟨hSplit, hRe⟩ := scalarBounds_angular_split c A hξ hr
  have hCharge' : |scalarBoundsCharge A ξ r| ≤ B := by
    rw [← hRe]
    exact (Complex.abs_re_le_norm _).trans (hCharge _ _ _ _)
  change |angularSS c A ξ r / p| ≤ _
  rw [abs_div, abs_of_pos hp, hSplit]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hEdge hCharge')) hp.le

private def scalarLoopBranch (μ s : ℝ) : ℂ :=
  (Real.log (|s|/μ^2) : ℂ) - if 0 < s then Complex.I*Real.pi else 0

private def scalarLoopPair (μ s t : ℝ) : ℂ :=
  ((s^4+t^4)/(8*s*t) : ℝ) * (scalarLoopBranch μ s - scalarLoopBranch μ t)^2

private def scalarLoopSingle (s t : ℝ) : ℝ :=
  (163*(s^2+t^2) + 43*s*t)/960

private theorem scalarLoopPair_comm (μ s t : ℝ) : scalarLoopPair μ s t = scalarLoopPair μ t s := by
  unfold scalarLoopPair
  rw [show s^4+t^4 = t^4+s^4 by ring, show 8*s*t = 8*t*s by ring]
  congr 1
  ring

private theorem scalarLoopSingle_comm (s t : ℝ) : scalarLoopSingle s t = scalarLoopSingle t s := by
  unfold scalarLoopSingle
  ring

private theorem scalarLoopInput_formula (ξ r μ C : ℝ) :
    let b := -ξ*r
    let d := -ξ*(1-r)
    loopInput ξ r μ C =
      -16*(scalarLoopPair μ ξ b + scalarLoopPair μ ξ d + scalarLoopPair μ b d) -
        32*(scalarLoopSingle b d * scalarLoopBranch μ ξ +
            scalarLoopSingle d ξ * scalarLoopBranch μ b +
            scalarLoopSingle ξ b * scalarLoopBranch μ d) +
        C * (ξ^2+b^2+d^2 : ℝ) := by
  intro b d
  have i01 : (0 : Fin 3) + 1 = 1 := by decide
  have i02 : (0 : Fin 3) + 2 = 2 := by decide
  have i11 : (1 : Fin 3) + 1 = 2 := by decide
  have i12 : (1 : Fin 3) + 2 = 0 := by decide
  have i21 : (2 : Fin 3) + 1 = 0 := by decide
  have i22 : (2 : Fin 3) + 2 = 1 := by decide
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h10 : ¬ (1 : Fin 3) < 0 := by decide
  have h20 : ¬ (2 : Fin 3) < 0 := by decide
  have h21 : ¬ (2 : Fin 3) < 1 := by decide
  simp only [loopInput, Fin.sum_univ_three, i01, i02, i11, i12, i21, i22, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    ite_eq_left h01, ite_eq_left h02, ite_eq_left h12, ite_eq_right h10,
    ite_eq_right h20, ite_eq_right h21, ite_eq_right (lt_irrefl _), zero_add, add_zero,
    scalarLoopPair, scalarLoopSingle, scalarLoopBranch, b, d]
  rfl

private theorem scalarLoopInput_exchange (ξ r μ C : ℝ) :
    loopInput ξ (1-r) μ C = loopInput ξ r μ C := by
  rw [scalarLoopInput_formula, scalarLoopInput_formula]
  rw [show 1-(1-r) = r by ring]
  let b := -ξ*r
  let d := -ξ*(1-r)
  change -16*(scalarLoopPair μ ξ d + scalarLoopPair μ ξ b + scalarLoopPair μ d b) -
      32*(scalarLoopSingle d b * scalarLoopBranch μ ξ +
          scalarLoopSingle b ξ * scalarLoopBranch μ d +
          scalarLoopSingle ξ d * scalarLoopBranch μ b) +
      C * (ξ^2+d^2+b^2 : ℝ) = _
  rw [scalarLoopPair_comm μ d b, scalarLoopSingle_comm d b, scalarLoopSingle_comm b ξ,
    scalarLoopSingle_comm ξ d, show ξ^2+d^2+b^2 = ξ^2+b^2+d^2 by ring]
  ring

/-- Exchanging the two outgoing scalar labels preserves the exact angular row. -/
theorem angularSS_exchange (c : Constants) (A : CollisionData)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : r ∈ Icc (0 : ℝ) 1) :
    angularSS c A ξ (1-r) = angularSS c A ξ r := by
  have hr' : 1-r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
  rw [(scalarBounds_angular_split c A hξ hr').1, (scalarBounds_angular_split c A hξ hr).1]
  unfold scalarEdgePairValue scalarBoundsCharge
  dsimp only
  rw [show (1-r)*(1-(1-r)) = r*(1-r) by ring, scalarLoopInput_exchange]

theorem subleadingRow_weighted (c : Constants) (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
      r*(1-r)*|subleadingRow c A (t^8) r| ≤ C*(1+|Real.log t|)^6 := by
  obtain ⟨B, hB, hEdge⟩ := exists_iteratedDeriv_scalarEdgePairValue_exp_le A 0
  refine ⟨B*8^5/(4*Real.pi), by positivity, ?_⟩
  have hCont : Continuous (fun t : ℝ => t^8) := continuous_id.pow 8
  have hScale : ∀ᶠ t in 𝓝[>] (0 : ℝ), t^8 < A.edge/2 := by
    have hp : (fun t : ℝ => t^8) 0 < (fun _ : ℝ => A.edge/2) 0 := by
      simpa only [zero_pow (by decide : (8 : ℕ) ≠ 0)] using half_pos A.small.2.1
    exact (hCont.continuousAt.eventually_lt continuousAt_const hp).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hScale] with t ht hScale
  intro r hr
  let ξ := t^8
  let x := Real.log ξ
  let d := r*(1-r)
  let J := 1+|Real.log t|
  have hξ : 0 < ξ := pow_pos ht.1 8
  have hξ₁ : ξ ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1.le ht.2 8
  have hExp : Real.exp x = ξ := Real.exp_log hξ
  have h := hEdge r hr x (hExp.symm ▸ hScale) (hExp.symm ▸ hξ₁)
  simp only [iteratedDeriv_zero, hExp, zero_add] at h
  change |scalarEdgePairValue A ξ r| ≤
    if edgeFloor A ξ ≤ d then B*(ξ*(1+|x|)^5)*d⁻¹ else 0 at h
  rw [subleadingRow_eq_scalarEdgePairValue c A hξ hScale.le hr, abs_div,
    abs_of_pos (mul_pos (by positivity : 0 < 4*Real.pi) hξ)]
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hb : d*|scalarEdgePairValue A ξ r| ≤ B*(ξ*(1+|x|)^5) := by
    by_cases hCut : edgeFloor A ξ ≤ d
    · rw [ite_eq_left hCut] at h
      have hD := (edgeFloor_pos A ξ).trans_le hCut
      exact (mul_le_mul_of_nonneg_left h hd).trans_eq (by field_simp [hD.ne'])
    · rw [ite_eq_right hCut] at h
      simpa only [mul_zero] using (mul_le_mul_of_nonneg_left h hd).trans
        (show d*0 ≤ B*(ξ*(1+|x|)^5) by rw [mul_zero]; positivity)
  have hLog : 1+|x| ≤ 8*J := by
    dsimp only [x, ξ, J]
    simp only [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (8 : ℝ))]
    linarith
  have hJ : 1 ≤ J := le_add_of_nonneg_right (abs_nonneg _)
  have hPow : (1+|x|)^5 ≤ 8^5*J^6 := by
    rw [show (8:ℝ)^5*J^6 = (8*J)^5*J by ring]
    exact (pow_le_pow_left₀ (by positivity) hLog 5).trans
      (le_mul_of_one_le_right (by positivity) hJ)
  change d * (|scalarEdgePairValue A ξ r| / (4*Real.pi*ξ)) ≤ B*8^5/(4*Real.pi)*J^6
  rw [← mul_div_assoc]
  calc
    _ ≤ (B*(ξ*(1+|x|)^5))/(4*Real.pi*ξ) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = B*(1+|x|)^5/(4*Real.pi) := by field_simp [hξ.ne', Real.pi_ne_zero]
    _ ≤ _ := by
      rw [show B*8^5/(4*Real.pi)*J^6 = B*(8^5*J^6)/(4*Real.pi) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hB) (by positivity)

end QG.Scalar.Scattering
