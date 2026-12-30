import QG.Canonical.Controller
import QG.Scalar.Laboratory.Controls.LabDatedDuhamel

/-! Signed physical waits along one projected synthesis column. -/

noncomputable section

open MeasureTheory NormedSpace Set
open scoped Classical Interval

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false
set_option maxHeartbeats 600000

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op H)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

private theorem signed_phase_deriv (m t h S s : ℝ) :
    HasDerivAt (fun s : ℝ => cis (-m * (t + h * s + S)))
      ((-Complex.I * (h * m : ℝ)) * cis (-m * (t + h * s + S))) s := by
  have hD := ((((hasDerivAt_id' s).const_mul h).const_add t).add_const S).const_mul (-m)
  have he : Complex.I * ((-m * (h * 1) : ℝ) : ℂ) = -Complex.I * (h * m : ℝ) := by
    push_cast
    ring
  simpa only [cis, he, mul_comm (Complex.exp _)] using (hD.ofReal_comp.const_mul Complex.I).cexp

/-- The actual signed physical wait follows the projected synthesis from
the initial phase to the final phase, with the fitted error and the
integrated differential residual on the normalized time interval. -/
theorem projectedWait_error (U : Canonical.Timing.StockBand A j ε)
    (t h : ℝ) (v : x.H.E) {b r : ℝ → x.H.E}
    (hb : ContinuousOn b (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt b ((-Complex.I * (h / physicalS j : ℝ)) • U.kernel (b s) + r s) s) :
    ‖x.J.symm (x.wait (c.length * h) v) -
        cis (-baseMass j * (t + h + physicalS j)) • U.P (b 1)‖ ≤
      ‖x.J.symm v - cis (-baseMass j * (t + physicalS j)) • U.P (b 0)‖ +
      |h| * Real.exp (-physicalS j) * ‖U.P (b 0)‖ +
      ∫ s in (0 : ℝ)..1, (‖r s‖ + (|h / physicalS j| * ‖U.kernel‖) * ‖U.P (b s) - b s‖) := by
  let S := physicalS j
  let K := compressed j U.P U.kernel
  let B : Op x.H := (-h) • K
  let φ (s : ℝ) := cis (-baseMass j * (t + h * s + S))
  let ω : ℂ := -Complex.I * (h * baseMass j : ℝ)
  let q : ℂ := -Complex.I * (h / S : ℝ)
  let u (s : ℝ) := φ s • U.P (b s)
  let ρ (s : ℝ) := φ s • (U.P (r s) - q • U.P (U.kernel (U.P (b s) - b s)))
  have hP : IsStarProjection U.P := ⟨U.support.2.1, U.support.1⟩
  have hIdem (z : x.H.E) : U.P (U.P z) = U.P z := DFunLike.congr_fun U.support.2.1 z
  have hContract (z : x.H.E) : ‖U.P z‖ ≤ ‖z‖ :=
    (U.P.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)
  have hB : IsSelfAdjoint B := by
    simp [B, K, compressed, IsSelfAdjoint, star_smul, star_add, star_mul,
      U.support.1.star_eq, U.bounded.1.star_eq, mul_assoc]
  have hCompute (z : x.H.E) :
      Complex.I • B z = ω • z + q • U.P (U.kernel (U.P z)) := by
    simp only [B, K, compressed, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      smul_add, ← Complex.coe_smul, smul_smul, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_div, ω, q, S]
    module
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun s =>
    (signed_phase_deriv (baseMass j) t h S s).continuousAt
  have hφnorm (s : ℝ) : ‖φ s‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have huz : ContinuousOn (fun s => U.P (b s)) (Icc 0 1) :=
    U.P.continuous.comp_continuousOn hb
  have hLeak : ContinuousOn (fun s => U.P (b s) - b s) (Icc 0 1) := huz.sub hb
  have hU : ContinuousOn u (Icc 0 1) := hφ.continuousOn.smul huz
  have hρ : ContinuousOn ρ (Icc 0 1) := hφ.continuousOn.smul
    ((U.P.continuous.comp_continuousOn hr).sub
      (continuousOn_const.smul ((U.P.continuous.comp U.kernel.continuous).comp_continuousOn hLeak)))
  have hD (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt u (Complex.I • B (u s) + ρ s) s := by
    have hb' := (U.P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs)
    change HasDerivAt (fun s => U.P (b s)) (U.P (q • U.kernel (b s) + r s)) s at hb'
    have hPhase : HasDerivAt φ (ω * φ s) s := signed_phase_deriv (baseMass j) t h S s
    have h := hPhase.smul hb'
    change HasDerivAt u (φ s • U.P (q • U.kernel (b s) + r s) +
      (ω * φ s) • U.P (b s)) s at h
    rw [hCompute]
    convert h using 1
    simp only [u, ρ, map_add, map_sub, map_smul, hIdem, smul_add, smul_sub, smul_smul]
    module
  have hρNorm (s : ℝ) :
      ‖ρ s‖ ≤ ‖r s‖ + (|h / S| * ‖U.kernel‖) * ‖U.P (b s) - b s‖ := by
    have hq : ‖q‖ = |h / S| := by
      simp [q, Complex.norm_real, Real.norm_eq_abs, abs_div]
    change ‖φ s • _‖ ≤ _
    rw [norm_smul, hφnorm, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hContract _) ?_)
    rw [norm_smul, hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hContract _).trans (U.kernel.le_opNorm _)) (abs_nonneg _)
  have hCompare := QG.Scalar.Laboratory.labDatedDuhamel B hB zero_le_one hU hρ hD
  let y := QG.Scalar.Laboratory.faceClippedUnitary B hB (1 - 0) (u 0)
  have hCompare' : ‖y - u 1‖ ≤
      ∫ s in (0 : ℝ)..1, (‖r s‖ + (|h / S| * ‖U.kernel‖) * ‖U.P (b s) - b s‖) := by
    rw [norm_sub_rev]
    refine hCompare.trans (intervalIntegral.integral_mono_on zero_le_one
      (hρ.norm.intervalIntegrable_of_Icc zero_le_one)
      ((hr.norm.add (hLeak.norm.const_mul _)).intervalIntegrable_of_Icc zero_le_one)
      (fun s _ => hρNorm s))
  have hExp : y = exp ((-Complex.I * h) • K) (u 0) := by
    simp only [y, QG.Scalar.Laboratory.faceClippedUnitary_apply, QG.Scalar.Laboratory.faceClippedEvolution, sub_zero, one_smul, B,
      ← Complex.coe_smul, smul_smul, Complex.ofReal_neg, mul_neg, neg_mul]
  have hFit : ‖x.J.symm (x.wait (c.length * h) (x.J (u 0))) - y‖ ≤
      |h| * Real.exp (-S) * ‖U.P (b 0)‖ := by
    rw [hExp]
    have hFit := (U.fit (φ 0 • b 0)).2 h
    change ‖x.J.symm (x.wait (c.length * h) (x.J (U.P (φ 0 • b 0)))) -
        exp ((-Complex.I * h) • K) (U.P (φ 0 • b 0))‖ ≤
      |h| * Real.exp (-S) * ‖U.P (φ 0 • b 0)‖ at hFit
    simpa only [map_smul, norm_smul, hφnorm, one_mul, u] using hFit
  have hInit : ‖x.J.symm (x.wait (c.length * h) v) -
        x.J.symm (x.wait (c.length * h) (x.J (u 0)))‖ = ‖x.J.symm v - u 0‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub, LinearIsometryEquiv.norm_map,
      ← x.J.norm_map (x.J.symm v - u 0), map_sub, LinearIsometryEquiv.apply_symm_apply]
  have hTriangle : ‖x.J.symm (x.wait (c.length * h) v) - u 1‖ ≤
      (‖x.J.symm v - u 0‖ + |h| * Real.exp (-S) * ‖U.P (b 0)‖) +
      ∫ s in (0 : ℝ)..1, (‖r s‖ + (|h / S| * ‖U.kernel‖) * ‖U.P (b s) - b s‖) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add ?_ hCompare')
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (x.J.symm (x.wait (c.length * h) (x.J (u 0)))) _).trans ?_
    rw [hInit]
    exact add_le_add_right hFit _
  simpa only [u, φ, mul_zero, add_zero, mul_one, S] using hTriangle

end QG.Scalar.Measurements.Laboratory
