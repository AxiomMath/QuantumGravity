import QG.Scalar.Scattering.Shifts.SoftShiftImage
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot

/-! The normalized trace and the Cartesian factors of the anisotropic chart. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel

open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
open private Tsoft_dilate unitDirection_dilate from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private cartesian_softPacket jac_softDilation softDilation softDilation_apply
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

/-- The complementary trace divided by eight times the total hard energy. -/
def softMarkTrace (c : Constants) (a t : ℝ) (l : Space3) (i : Component) (q : Shell 2) : ℂ :=
  (softTrace c a none q l i - softTrace c a (some t) q l i) /
    ((8 * (total q).1 : ℝ) : ℂ)

theorem softMarkTrace_measurable (c : Constants) (a t : ℝ) (l : Space3) (i : Component) :
    Measurable (fun q : Shell 2 => softMarkTrace c a t l i q) := by
  have hPair : Measurable (fun q : Shell 2 => (q, l)) := measurable_id.prodMk measurable_const
  have hTrace (s : Option ℝ) : Measurable (fun q : Shell 2 => softTrace c a s q l i) := by
    have h := (measurable_softTrace c a s i).comp hPair
    simpa only [Function.comp_def] using h
  have hE : Measurable (fun q : Shell 2 => (total q).1) := by
    simp only [total, Prod.fst_sum, nullVec]
    exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).norm
  have hD : Measurable (fun q : Shell 2 => ((8 * (total q).1 : ℝ) : ℂ)) := by
    have h := Complex.continuous_ofReal.measurable.comp (hE.const_mul 8)
    simpa only [Function.comp_def] using h
  have h := ((hTrace none).sub (hTrace (some t))).div hD
  change Measurable (fun q : Shell 2 =>
    (softTrace c a none q l i - softTrace c a (some t) q l i) /
      ((8 * (total q).1 : ℝ) : ℂ)) at h
  exact h

private theorem softMarkTrace_scale (c : Constants) (a : ℝ) (s : Option ℝ)
    (l : Space3) (i : Component) (q : Shell 2) {r : ℝ} (hr : 0 < r) :
    softTrace c a s (r • q) l i = (r : ℂ) * softTrace c a s q l i := by
  have hForm (v : Space3) : formation c a s (r • v) l = formation c a s v l := by
    cases s with
    | none => rfl
    | some t => simp only [formation, unitDirection_dilate hr]
  rcases i with ⟨u, v⟩ | ⟨⟩
  · simp only [softTrace, Pi.smul_apply, nullVec_smul_nonneg hr.le, Tsoft_dilate hr,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, hForm, Finset.mul_sum, mul_assoc]
  · simp only [softTrace, mul_zero]

theorem softMarkTrace_ray (c : Constants) (a t : ℝ) (l : Space3) (i : Component)
    {r : ℝ} (hr : 0 < r) (q : Shell 2) :
    softMarkTrace c a t l i (r • q) = softMarkTrace c a t l i q := by
  have hE : 8 * (total (r • q)).1 = r * (8 * (total q).1) := by
    rw [total_smul r hr.le, Prod.smul_fst, smul_eq_mul]
    ring
  simp only [softMarkTrace, softMarkTrace_scale c a _ l i q hr, hE, Complex.ofReal_mul,
    ← mul_sub, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem softMarkTrace_le (c : Constants) (a t : ℝ) {l : Space3} (hl : l ≠ 0)
    (i : Component) (q : Shell 2) : ‖softMarkTrace c a t l i q‖ ≤ 1 := by
  have hE : 0 ≤ (total q).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  by_cases hzero : (total q).1 = 0
  · simp [softMarkTrace, hzero]
  · have hpos : 0 < 8 * (total q).1 := mul_pos (by norm_num) (lt_of_le_of_ne hE (Ne.symm hzero))
    rw [softMarkTrace, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_le_iff₀ hpos, one_mul]
    refine (norm_sub_le _ _).trans ?_
    linarith only [norm_softTrace_le c a none q hl i, norm_softTrace_le c a (some t) q hl i]

private theorem softMarkTrace_smul_append (r : ℝ) (q : Shell 2) (k : Shell 1) :
    r • Fin.append q k = Fin.append (r • q) (r • k) := by
  funext j
  fin_cases j <;> rfl

private theorem softMarkTrace_firstTwo_append (q : Shell 2) (k : Shell 1) :
    firstTwo (Fin.append q k) = q := by
  funext j
  fin_cases j <;> rfl

private theorem softMarkTrace_jac_append (c : Constants) (q : Shell 2) (k : Shell 1) :
    jac c (Fin.append q k) = jac c q * jac c k := by
  unfold jac
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The remaining Cartesian factors are independent of the normalized trace. -/
theorem softMarkTrace_profile (c : Constants) (a t : ℝ) (q : Shell 2) (k : Shell 1)
    (i : Spins 3) (u : Sector 2) :
    cartesian c (softShiftProfile c a t u) (Fin.append q k) i =
      softMarkTrace c a t (c.hbar • k 0) (i 2) (c.hbar • q) *
        (((-c.vertex / (2 * ‖c.hbar • k 0‖) : ℝ) : ℂ) / (jac c (c.hbar • k) : ℂ) *
          ((8 * (total (c.hbar • q)).1 : ℝ) : ℂ) * cartesian c u q (firstTwo i)) := by
  let p : Shell 2 := c.hbar • q
  let l : Space3 := c.hbar • k 0
  have hLast : Fin.append (c.hbar • q) (c.hbar • k) 2 = l := rfl
  simp only [cartesian, softMarkTrace_smul_append, softShiftProfile, softMarkTrace_firstTwo_append,
    hLast, softMarkTrace_jac_append]
  rw [Complex.ofReal_mul]
  change _ = softMarkTrace c a t l (i 2) p * _
  by_cases hE : (total p).1 = 0
  · have hNorm : ‖p 0‖ = 0 := by
      simp only [total, Fin.sum_univ_two, Prod.fst_add, nullVec] at hE
      linarith only [hE, norm_nonneg (p 0), norm_nonneg (p 1)]
    have hJ : jac c p = 0 := by simp [jac, Fin.prod_univ_two, hNorm]
    simp [p, hE, hJ]
  · have hD : ((8 * (total p).1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hE)
    have hTrace : softMarkTrace c a t l (i 2) p * ((8 * (total p).1 : ℝ) : ℂ) =
        softTrace c a none p l (i 2) - softTrace c a (some t) p l (i 2) := by
      unfold softMarkTrace
      exact div_mul_cancel₀ _ hD
    change _ / ((jac c p : ℂ) * (jac c (c.hbar • k) : ℂ)) = _
    rw [div_eq_mul_inv, mul_inv]
    simp only [div_eq_mul_inv]
    rw [← hTrace]
    ring

private theorem softMarkTrace_dilation_append {a : ℝ} (ha : 0 < a) (q : Shell 2) (k : Shell 1) :
    softDilation ha (Fin.append q k) = Fin.append (a • q) (a^6 • k) := by
  rw [softDilation_apply]
  funext j
  fin_cases j <;> rfl

/-- The Cartesian test packet has degree `-12` in the anisotropic chart. -/
theorem cartesian_softPacket_append (c : Constants) {a : ℝ} (ha : 0 < a) (v : Sector 3)
    (q : Shell 2) (k : Shell 1) (i : Spins 3) :
    cartesian c (softPacket a v) (Fin.append (a • q) (a^6 • k)) i =
      (Real.sqrt 3 : ℂ) * ((a : ℂ)^12)⁻¹ * cartesian c v (Fin.append q k) i := by
  rw [← softMarkTrace_dilation_append ha, cartesian_softPacket c ha]
  simp only [MeasurableEquiv.symm_apply_apply, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]

/-- The Cartesian marked wave recovers the anisotropic pullback with degree `-11`. -/
theorem cartesian_hardShiftFreeMarked_append (c : Constants) (B : ℝ) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (u : Sector 2) (q : Shell 2) (k : Shell 1) (i : Spins 3) :
    cartesian c (hardShiftFreeMarked c B c.mass t (rescalePacket a u))
        (Fin.append (a • q) (a^6 • k)) i =
      ((a : ℂ)^11)⁻¹ * cartesian c (softShiftImage c B c.mass a t u) (Fin.append q k) i := by
  let x := Fin.append q k
  have hArg : c.hbar • softDilation ha x = softDilation ha (c.hbar • x) := by
    rw [softDilation_apply, softDilation_apply]
    funext j
    fin_cases j
    · exact smul_comm c.hbar a (x 0)
    · exact smul_comm c.hbar a (x 1)
    · exact smul_comm c.hbar (a^6) (x 2)
  have hPow : ((a : ℂ)^11)⁻¹ * (a : ℂ)^7 = ((a : ℂ)^4)⁻¹ := by
    rw [show (11 : ℕ) = 4 + 7 by decide, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')), mul_one]
  rw [← softMarkTrace_dilation_append ha, softShiftImage_dilation c ha]
  change cartesian c _ (softDilation ha x) i = _ * cartesian c _ x i
  simp only [cartesian, hArg, jac_softDilation c ha, Complex.ofReal_mul, Complex.ofReal_pow,
    div_eq_mul_inv, mul_inv]
  rw [← hPow]
  ring

end QG.Scalar.Scattering
