import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport

/-! Symplectic interpolation between two already canonical Cauchy frames. -/

noncomputable section

open Set
open scoped NNReal
open QG.Scalar.Evaporation.TerminalSymplecticPath
open private gronwallBound_exp_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAmbientFlow
open private frameTerm_norm affine_norm from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalFrameInterpolation

namespace QG.Scalar.Laboratory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem affine_form_of_equal_endpoints (J : F →L[ℝ] F) (A Δ : E →L[ℝ] F)
    (hEnd : frameForm J (A + Δ) = frameForm J A) (t : ℝ) :
    frameForm J (A + t • Δ) = frameForm J A - (t * (1 - t)) • frameForm J Δ := by
  have hExpand (s : ℝ) :
      frameForm J (A + s • Δ) =
        frameForm J A + s • frameFormSlope J A Δ + (s * s) • frameForm J Δ := by
    simp only [frameForm, frameFormSlope, map_add, map_smul, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_add, smul_smul]
    abel
  have hSlope : frameFormSlope J A Δ + frameForm J Δ = 0 := by
    have hs := hExpand 1
    simp only [one_smul, one_mul, hEnd] at hs
    apply add_left_cancel (a := frameForm J A)
    simpa only [add_assoc, add_zero] using hs.symm
  rw [hExpand, eq_neg_of_add_eq_zero_left hSlope, smul_neg]
  module

/-- The exact Gram-corrected end frame is preserved. The adjusted velocity
and the moving frame have uniform bounds in the original real Hilbert norms. -/
theorem faceOneDate_sameForm_interpolation (J : F →L[ℝ] F) (hJ : J.adjoint = -J)
    (A Δ : E →L[ℝ] F) (J₀ : (E →L[ℝ] E)ˣ)
    (hStart : frameForm J A = J₀) (hEnd : frameForm J (A + Δ) = J₀)
    (hSmall : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (‖J‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1 / 2) :
    let N := ‖A‖ + ‖Δ‖
    let c := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (2 * ‖J‖ * N * ‖Δ‖)
    ∃ (D : ℝ → E →L[ℝ] E) (L V : ℝ → E →L[ℝ] F),
      D 1 = 1 ∧ L 0 = A ∧ ContinuousOn V (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, L t = (A + t • Δ).comp (D t) ∧
        HasDerivAt L (V t) t ∧ frameForm J (L t) = J₀ ∧
        ‖L t‖ ≤ N * Real.exp c ∧ ‖V t‖ ≤ (‖Δ‖ + N * c) * Real.exp c := by
  intro N c
  let B (t : ℝ) := A + t • Δ
  let Q := frameForm J Δ
  let Ω (s : ℝ) : E →L[ℝ] E := ↑J₀ - s • Q
  let q : ℝ≥0 := ⟨‖Q‖, norm_nonneg _⟩
  let k := ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * (q : ℝ)
  have hQ : ‖Q‖ ≤ ‖J‖ * ‖Δ‖ * ‖Δ‖ :=
    (frameTerm_norm J Δ Δ).trans_eq (by ring)
  have hDeriv (s : ℝ) : HasDerivAt Ω (-Q) s := by
    simpa only [Ω, id, one_smul] using
      ((hasDerivAt_id s).smul_const Q).const_sub (↑J₀ : E →L[ℝ] E)
  have hJ₀ : (↑J₀ : E →L[ℝ] E).adjoint = -↑J₀ := by
    rw [← hStart]
    exact frameForm_skew hJ A
  have hNear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(↑J₀⁻¹ : E →L[ℝ] E) * (Ω s - J₀)‖ ≤ 1 / 2 := by
    have hEq : Ω s - (↑J₀ : E →L[ℝ] E) = -(s • Q) := by dsimp [Ω]; abel
    rw [hEq, mul_neg, norm_neg, mul_smul_comm, norm_smul, Real.norm_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ((norm_mul_le _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hQ.trans (by gcongr; linarith [norm_nonneg A])) (norm_nonneg _)).trans hSmall
  obtain ⟨D, hD0, hD, hForm, hSize⟩ :=
    exists_correction J₀ Ω (fun _ => -Q) q
      (by simp only [Ω, zero_smul, sub_zero]) (fun s _ => hDeriv s)
      continuousOn_const
      (fun s _ => by
        have hQ' : Q.adjoint = -Q := frameForm_skew hJ Δ
        refine ⟨?_, by rw [map_neg, hQ']⟩
        simp only [Ω, map_sub, map_smul, hJ₀, hQ', smul_neg, neg_sub]
        abel)
      hNear (fun _ _ => by rw [norm_neg]; exact le_rfl)
  let α (t : ℝ) := t * (1 - t)
  let α' (t : ℝ) := 1 - 2 * t
  let K (s : ℝ) : E →L[ℝ] E := (-(1 / 2) : ℝ) • (Ring.inverse (Ω s) * (-Q))
  let L (t : ℝ) := (B t).comp (D (α t))
  let V (t : ℝ) := Δ.comp (D (α t)) + (B t).comp (α' t • (K (α t) * D (α t)))
  have hα (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : α t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
      (mul_le_of_le_one_left (sub_nonneg.mpr ht.2) ht.2).trans (by linarith [ht.1])⟩
  have hαD (t : ℝ) : HasDerivAt α (α' t) t := by
    have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
    apply h.congr_deriv
    dsimp [α']
    ring
  have hB (t : ℝ) : HasDerivAt B Δ t := by
    simpa only [B, id, one_smul] using ((hasDerivAt_id t).smul_const Δ).const_add A
  have hBc : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
  have hαc : Continuous α := continuous_id.mul (continuous_const.sub continuous_id)
  have hα'c : Continuous α' := continuous_const.sub (continuous_const.mul continuous_id)
  have hDc : ContinuousOn D (Icc 0 1) :=
    fun s hs => (hD s hs).continuousAt.continuousWithinAt
  have hKc : ContinuousOn K (Icc 0 1) := by
    have hInv : ContinuousOn (fun s => Ring.inverse (Ω s)) (Icc 0 1) := by
      intro s hs
      obtain ⟨u, hu⟩ := (unit_and_inverse_bound J₀ (Ω s) (hNear s hs)).1
      have hi := NormedRing.inverse_continuousAt u
      rw [hu] at hi
      exact hi.comp_continuousWithinAt ((hDeriv s).continuousAt.continuousWithinAt)
    exact (hInv.mul (continuousOn_const (c := -Q))).const_smul (-(1 / 2) : ℝ)
  have hDc' := hDc.comp hαc.continuousOn hα
  have hKc' := hKc.comp hαc.continuousOn hα
  have hkc : k ≤ c := by
    refine mul_le_mul_of_nonneg_left (hQ.trans ?_) (norm_nonneg _)
    calc
      ‖J‖ * ‖Δ‖ * ‖Δ‖ ≤ ‖J‖ * N * ‖Δ‖ := by
        gcongr
        exact le_add_of_nonneg_left (norm_nonneg A)
      _ ≤ 2 * ‖J‖ * N * ‖Δ‖ := by
        have h : 0 ≤ ‖J‖ * N * ‖Δ‖ := by positivity
        linarith
  have hk0 : 0 ≤ k := by positivity
  have hK (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖K s‖ ≤ k := by
    have hInv := (unit_and_inverse_bound J₀ (Ω s) (hNear s hs)).2
    dsimp only [K]
    rw [norm_smul, show ‖(-(1 / 2) : ℝ)‖ = 1 / 2 by norm_num]
    calc
      1 / 2 * ‖Ring.inverse (Ω s) * (-Q)‖ ≤
          1 / 2 * (‖Ring.inverse (Ω s)‖ * ‖Q‖) := by
        rw [← norm_neg Q]
        gcongr
        exact norm_mul_le _ _
      _ ≤ 1 / 2 * ((2 * ‖(↑J₀⁻¹ : E →L[ℝ] E)‖) * ‖Q‖) := by gcongr
      _ = k := by
        change _ = ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ * ‖Q‖
        ring
  have hDN (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖D s‖ ≤ Real.exp c := by
    calc
      ‖D s‖ = ‖1 + (D s - 1)‖ := congrArg norm (by abel)
      _ ≤ 1 + gronwallBound 0 k k s :=
        (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hSize s hs))
      _ ≤ Real.exp k := gronwallBound_exp_le hk0 hs.2
      _ ≤ Real.exp c := Real.exp_le_exp.mpr hkc
  refine ⟨D ∘ α, L, V, ?_, ?_, ?_, fun t ht => ?_⟩
  · simp only [Function.comp_apply, α, sub_self, mul_zero, hD0]
  · simp only [L, B, α, zero_mul, zero_smul, add_zero, hD0,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  · exact (continuousOn_const.clm_comp hDc').add
      (hBc.continuousOn.clm_comp (hα'c.continuousOn.smul (hKc'.mul hDc')))
  · have hs := hα t ht
    have hDL : HasDerivAt (fun u => D (α u)) (α' t • (K (α t) * D (α t))) t :=
      (hD (α t) hs).scomp t (hαD t)
    refine ⟨rfl, (hB t).clm_comp hDL, ?_, ?_, ?_⟩
    · have hEq : Ω (α t) = frameForm J (B t) := by
        rw [affine_form_of_equal_endpoints J A Δ (hEnd.trans hStart.symm), hStart]
      simpa only [L, frameForm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc, hEq] using hForm (α t) hs
    · exact ((B t).opNorm_comp_le _).trans
        (mul_le_mul (affine_norm A Δ ht) (hDN _ hs) (norm_nonneg _) (by positivity))
    · have hα'n : ‖α' t‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        dsimp only [α']
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc
        ‖V t‖ ≤ ‖Δ‖ * ‖D (α t)‖ +
            ‖B t‖ * (‖α' t‖ * (‖K (α t)‖ * ‖D (α t)‖)) := by
          unfold V
          refine (norm_add_le _ _).trans (add_le_add (Δ.opNorm_comp_le _) ?_)
          refine ((B t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖Δ‖ * Real.exp c + N * (1 * (c * Real.exp c)) := by
          have hK' := (hK _ hs).trans hkc
          gcongr
          · exact hDN _ hs
          · exact affine_norm A Δ ht
          · exact hDN _ hs
        _ = _ := by ring

end QG.Scalar.Laboratory
