import QG.Scalar.Geometry.Flow.CutFlowMultiplier
import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity

/-! Bounded multipliers between adjacent weighted Fourier coordinates. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private theorem bracket_one_le (k : Space3) : 1 ≤ bracket k :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem bracket_pos (k : Space3) : 0 < bracket k := zero_lt_one.trans_le (bracket_one_le k)

private theorem bracket_norm_le (k : Space3) : ‖k‖ ≤ bracket k :=
  Real.le_sqrt_of_sq_le (by linarith)

private def phaseRatio (w : Space3 → ℝ) (c : ℂ) : Space3 → ℂ :=
  fun k => c * (w k / bracket k : ℝ)

private theorem phaseRatio_measurable {w : Space3 → ℝ} (hw : Measurable w) (c : ℂ) :
    Measurable (phaseRatio w c) := by
  unfold phaseRatio bracket
  fun_prop

private theorem phaseRatio_bound {w : Space3 → ℝ} (hw : ∀ k, |w k| ≤ bracket k)
    {c : ℂ} (hc : ‖c‖ ≤ 1) (k : Space3) : ‖phaseRatio w c k‖ ≤ 1 := by
  rw [phaseRatio, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (bracket_pos k)]
  exact (mul_le_mul hc ((div_le_one (bracket_pos k)).mpr (hw k))
    (div_nonneg (abs_nonneg _) (bracket_pos k).le) zero_le_one).trans_eq (one_mul _)

private theorem component_bracket_bound (j : Axis) (k : Space3) : |k j| ≤ bracket k :=
  (show |k j| ≤ ‖k‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j).trans
    (bracket_norm_le k)

/-- The axis generator from order `m+1` coordinates to order `m`. -/
def scaleAxis (j : Axis) : Phase →L[ℝ] Phase :=
  mulPhase (phaseRatio_measurable (w := fun k : Space3 => k j) (by fun_prop) (-Complex.I))
    (phaseRatio_bound (component_bracket_bound j) (by simp))

/-- The Hamiltonian generator from order `m+1` coordinates to order `m`. -/
def scaleHamiltonian : Phase →L[ℝ] Phase :=
  mulPhase (phaseRatio_measurable measurable_norm (-Complex.I))
    (phaseRatio_bound (fun k => by rw [abs_of_nonneg (norm_nonneg _)]; exact bracket_norm_le k) (by simp))

/-- The undifferentiated term of the order-raising reconstruction. -/
def scaleBase : Phase →L[ℝ] Phase :=
  mulPhase (phaseRatio_measurable (w := fun _ => 1) measurable_const 1)
    (phaseRatio_bound (fun k => by rw [abs_one]; exact bracket_one_le k) (by simp))

/-- The directional term of the order-raising reconstruction. -/
def scaleAxisLift (j : Axis) : Phase →L[ℝ] Phase :=
  mulPhase (phaseRatio_measurable (w := fun k : Space3 => k j) (by fun_prop) Complex.I)
    (phaseRatio_bound (component_bracket_bound j) (by simp))

private theorem coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

private theorem mulPhase_lower {m : ℕ} {w : Space3 → ℂ} {R : ℝ}
    (hw : Measurable w) (hR : ∀ k, ‖w k‖ ≤ R) {y z : Amp}
    (hy : X (m + 1) y) (hz : X m z)
    (he : ∀ k i, w k * xWeight (m + 1) y k i = xWeight m z k i) :
    coordinates m z = mulPhase hw hR (coordinates (m + 1) y) := by
  funext i
  apply Lp.ext
  filter_upwards [coordinates_ae hz i, coordinates_ae hy i,
    mulPhase_ae hw hR (coordinates (m + 1) y) i] with k hk hyk hm
  rw [hk, hm, hyk, he]

private theorem phaseRatio_mul_bracket (w : Space3 → ℝ) (c : ℂ) (k : Space3) :
    phaseRatio w c k * (bracket k : ℂ) = c * (w k : ℂ) := by
  rw [phaseRatio, mul_assoc]
  exact congrArg (c * ·) (by exact_mod_cast div_mul_cancel₀ (w k) (bracket_pos k).ne')

theorem coordinates_lower {m : ℕ} {y : Amp} (hy : X (m + 1) y) :
    coordinates m y = scaleBase (coordinates (m + 1) y) := by
  apply mulPhase_lower _ _ hy (lower_X (Nat.le_succ m) hy).1
  intro k i
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, pow_succ, Complex.ofReal_mul]
  calc
    _ = (bracket k ^ m : ℝ) * (phaseRatio (fun _ => 1) 1 k * (bracket k : ℂ)) * y k i := by ring
    _ = _ := by rw [phaseRatio_mul_bracket]; norm_num

theorem coordinates_spatialAxis {m : ℕ} {y : Amp} (hy : X (m + 1) y) (j : Axis) :
    coordinates m (spatialAxis j y) = scaleAxis j (coordinates (m + 1) y) := by
  apply mulPhase_lower _ _ hy (spatialAxis_bound m j hy).1
  intro k i
  simp only [xWeight, weightedAmp, spatialAxis, Pi.smul_apply, Complex.real_smul,
    pow_succ, Complex.ofReal_mul]
  calc
    _ = (bracket k ^ m : ℝ) * (phaseRatio (fun u : Space3 => u j) (-Complex.I) k * (bracket k : ℂ)) * y k i := by ring
    _ = _ := by rw [phaseRatio_mul_bracket]; ring

theorem coordinates_vectorField {m : ℕ} {y : Amp} (hy : X (m + 1) y) :
    coordinates m (vectorField y) = scaleHamiltonian (coordinates (m + 1) y) := by
  apply mulPhase_lower _ _ hy (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j hy).1)).1
  intro k i
  simp only [xWeight, weightedAmp, vectorField, Pi.smul_apply, Complex.real_smul,
    pow_succ, Complex.ofReal_mul]
  calc
    _ = (bracket k ^ m : ℝ) * (phaseRatio (fun u : Space3 => ‖u‖) (-Complex.I) k * (bracket k : ℂ)) * y k i := by ring
    _ = _ := by rw [phaseRatio_mul_bracket]; ring

private theorem lift_symbol_sum (k : Space3) :
    (phaseRatio (fun _ => 1) 1 k) + (∑ j : Axis, ((k j) ^ 2 / bracket k : ℝ) : ℂ) = (bracket k : ℂ) := by
  have hs : ∑ j : Axis, (k j) ^ 2 = ‖k‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ) k).symm
  have hsum : 1 / bracket k + ∑ j : Axis, (k j) ^ 2 / bracket k = bracket k := by
    rw [← Finset.sum_div, hs, ← add_div]
    have hbr : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [← hbr, pow_two, mul_div_cancel_right₀ _ (bracket_pos k).ne']
  simpa only [phaseRatio, one_mul, Complex.ofReal_add, Complex.ofReal_sum] using
    congrArg (fun x : ℝ => (x : ℂ)) hsum

private theorem reconstruct_pointwise (m : ℕ) (y : Amp) (k : Space3) (i : Component) :
    xWeight (m + 1) y k i = phaseRatio (fun _ => 1) 1 k * xWeight m y k i +
      ∑ j : Axis, phaseRatio (fun u : Space3 => u j) Complex.I k * xWeight m (spatialAxis j y) k i := by
  have hterm (j : Axis) : phaseRatio (fun u : Space3 => u j) Complex.I k * xWeight m (spatialAxis j y) k i =
      ((k j) ^ 2 / bracket k : ℝ) * xWeight m y k i := by
    have hq : ((k j) ^ 2 / bracket k : ℝ) = (k j / bracket k) * k j := by ring
    simp only [phaseRatio, xWeight, weightedAmp, spatialAxis, Pi.smul_apply, Complex.real_smul,
      hq, Complex.ofReal_mul]
    linear_combination -((k j / bracket k : ℝ) * (bracket k ^ m : ℝ) * (k j : ℝ) * y k i) *
      Complex.I_mul_I
  simp_rw [hterm, ← Finset.sum_mul, ← add_mul, lift_symbol_sum]
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, pow_succ, Complex.ofReal_mul]
  ring

/-- Recover an entire additional Fourier weight from the lower-order
amplitude and its three lower-order directional derivatives. -/
theorem coordinates_succ {m : ℕ} {y : Amp} (hy : X (m + 1) y) :
    coordinates (m + 1) y = scaleBase (coordinates m y) +
      ∑ j : Axis, scaleAxisLift j (coordinates m (spatialAxis j y)) := by
  have hy₀ := (lower_X (Nat.le_succ m) hy).1
  funext i
  simp only [Pi.add_apply, Finset.sum_apply]
  let A := scaleBase (coordinates m y) i
  let W := fun j : Axis => scaleAxisLift j (coordinates m (spatialAxis j y)) i
  have hA : ⇑A =ᵐ[volume] fun k => phaseRatio (fun _ => 1) 1 k * xWeight m y k i := by
    apply (mulPhase_ae _ _ (coordinates m y) i).trans
    filter_upwards [coordinates_ae hy₀ i] with k hk
    rw [hk]
  have hW (j : Axis) : ⇑(W j) =ᵐ[volume] fun k =>
      phaseRatio (fun u : Space3 => u j) Complex.I k * xWeight m (spatialAxis j y) k i := by
    apply (mulPhase_ae _ _ (coordinates m (spatialAxis j y)) i).trans
    filter_upwards [coordinates_ae (spatialAxis_bound m j hy).1 i] with k hk
    rw [hk]
  change coordinates (m + 1) y i = A + ∑ j, W j
  apply Lp.ext
  filter_upwards [coordinates_ae hy i, Lp.coeFn_add A (∑ j, W j), Lp.coeFn_finsetSum Finset.univ W,
    hA, ae_all_iff.mpr hW] with k hk hsum hterms ha hw
  rw [hk, hsum]
  simp only [Pi.add_apply, hterms, Finset.sum_apply, ha, hw]
  exact reconstruct_pointwise m y k i

end QG.Scalar.Geometry.Dirichlet
