import QG.Scalar.Fields.Newton.Cubic.NewtonArcDecode
import QG.Scalar.Fields.Newton.Cubic.NewtonArcPicard

/-! Picard flow for a band-limited amplitude vector field with estimates
in one label norm and differentiability at every label order. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

private def arcFlowPrice (n : ℕ) (f : Amp) : ℝ :=
  normAmp (weightAmp (labelWeight n) f)

private theorem arcFlow_weight_add (w : Space3 → ℝ) (f g : Amp) :
    weightAmp w (f + g) = weightAmp w f + weightAmp w g := by
  funext p
  exact smul_add _ _ _

private theorem arcFlow_weight_smul (w : Space3 → ℝ) (a : ℝ) (f : Amp) :
    weightAmp w (a • f) = (a : ℂ) • weightAmp w f := by
  funext p
  change (w p : ℂ) • ((a : ℂ) • f p) = (a : ℂ) • ((w p : ℂ) • f p)
  exact smul_comm _ _ _

/-- A vector field supported in the radius-`B` momentum ball and controlled
in the order-`n` norm generates a signed unit arc. The velocity identity holds
in the screened `L²` representatives at every label order. -/
theorem newton_arc_flow (n : ℕ) {ε D K B L : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hB : 0 < B) (hL : 1 ≤ L)
    (F : ∀ {f : Amp}, Amplitude f → Amp)
    (hF : ∀ {f : Amp} (hf : Amplitude f),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      Amplitude (F hf) ∧ (∀ m, Amplitude (weightAmp (labelWeight m) (F hf))) ∧
      (∀ᵐ p ∂volume, B < ‖p‖ → F hf p = 0))
    (hSize : ∀ {f : Amp} (hf : Amplitude f),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight n) f) ≤ D →
      normAmp (weightAmp (labelWeight n) (F hf)) ≤ L * (ε / 2))
    (hLip : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      (∀ m, Amplitude (weightAmp (labelWeight m) g)) →
      normAmp (weightAmp (labelWeight n) f) ≤ D →
      normAmp (weightAmp (labelWeight n) g) ≤ D →
      normAmp (weightAmp (labelWeight n) (F hf - F hg)) ≤
        K * normAmp (weightAmp (labelWeight n) (f - g)))
    {x : Amp} (hx : Amplitude x) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) x))
    (hX : normAmp (weightAmp (labelWeight n) x) + ε ≤ D) :
    ∃ (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t)), f 0 = x ∧
      (∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight n) (f t - x)) ≤ ε ∧
        normAmp (weightAmp (labelWeight n) (f t)) ≤ D ∧
        ∀ m, HasDerivAt (fun s => ampLp (weightAmp (labelWeight m) (L • f s)))
          (ampLp (weightAmp (labelWeight m) (F (hf t)))) t := by
  obtain ⟨decode, T, hZero, hDecode, hT, hContract, hRecover⟩ := newton_arc_decode n hB
  let P (u : screenSpace) : Amp := x + decode u
  have hP (u : screenSpace) : Amplitude (P u) := amplitude_add hx (hDecode u)
  have hPW (u : screenSpace) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (P u)) := by
    unfold P
    rw [arcFlow_weight_add]
    exact amplitude_add (hw m) (hT m u).1
  have hDiff (u v : screenSpace) : arcFlowPrice n (P u - P v) ≤ ‖u - v‖ := by
    dsimp only [P, arcFlowPrice]
    rw [add_sub_add_left_eq_sub]
    exact hContract u v
  have hPZero : P 0 = x := by simp only [P, hZero, add_zero]
  have hIncrement (u : screenSpace) : arcFlowPrice n (P u - x) ≤ ‖u‖ := by
    simpa only [hPZero, sub_zero] using hDiff u 0
  have hPrice (u : screenSpace) (hu : ‖u‖ ≤ ε) : arcFlowPrice n (P u) ≤ D := by
    have hDecodePrice : arcFlowPrice n (decode u) ≤ ε := by
      have he : P u - x = decode u := by simp [P]
      rw [← he]
      exact (hIncrement u).trans hu
    unfold arcFlowPrice P
    rw [arcFlow_weight_add, ← ampLp_norm (amplitude_add (hw n) (hT n u).1),
      ampLp_add (hw n) (hT n u).1]
    calc
      _ ≤ ‖ampLp (weightAmp (labelWeight n) x)‖ +
          ‖ampLp (weightAmp (labelWeight n) (decode u))‖ := norm_add_le _ _
      _ ≤ arcFlowPrice n x + ε := by
        rw [ampLp_norm (hw n), ampLp_norm (hT n u).1]
        exact add_le_add_right hDecodePrice _
      _ ≤ D := hX
  let V (u : screenSpace) : Amp := F (hP u)
  have hV (u : screenSpace) := hF (hP u) (hPW u)
  let Y (u : screenSpace) : screenSpace :=
    ⟨ampLp (weightAmp (labelWeight n) (V u)), by
      have hValid : Amplitude (weightAmp (labelWeight n) (V u)) := (hV u).2.1 n
      change ∀ᵐ p ∂volume, Screen p (frameRep (ampLp (weightAmp (labelWeight n) (V u))) p)
      filter_upwards [frameRep_ampLp hValid, hValid.2] with p he hp
      rwa [he]⟩
  have hYNorm (u : screenSpace) : ‖Y u‖ = arcFlowPrice n (V u) :=
    ampLp_norm ((hV u).2.1 n)
  have hYDiff (u v : screenSpace) : ‖Y u - Y v‖ = arcFlowPrice n (V u - V v) := by
    have hu : Amplitude (weightAmp (labelWeight n) (V u)) := (hV u).2.1 n
    have hv : Amplitude (weightAmp (labelWeight n) (V v)) := (hV v).2.1 n
    change ‖ampLp (weightAmp (labelWeight n) (V u)) -
      ampLp (weightAmp (labelWeight n) (V v))‖ = arcFlowPrice n (V u - V v)
    rw [arcFlowPrice, weightAmp_sub, ← ampLp_sub hu hv, ampLp_norm (amplitude_sub hu hv)]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr hLpos.le
  let G (u : screenSpace) : screenSpace := L⁻¹ • Y u
  have hGSize (u : screenSpace) (hu : ‖u‖ ≤ ε) : ‖G u‖ ≤ ε / 2 := by
    change ‖L⁻¹ • Y u‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hInv, hYNorm]
    calc
      _ ≤ L⁻¹ * (L * (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hSize (hP u) (hPW u) (hPrice u hu)) hInv
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
  have hGLip (u v : screenSpace) (hu : ‖u‖ ≤ ε) (hv : ‖v‖ ≤ ε) :
      ‖G u - G v‖ ≤ (L⁻¹ * K) * ‖u - v‖ := by
    have he : G u - G v = L⁻¹ • (Y u - Y v) := (smul_sub L⁻¹ (Y u) (Y v)).symm
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hInv, hYDiff, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hInv
    exact (hLip (hP u) (hP v) (hPW u) (hPW v) (hPrice u hu) (hPrice v hv)).trans
      (mul_le_mul_of_nonneg_left (hDiff u v) hK)
  obtain ⟨α, hα0, hα⟩ := newton_arc_picard hε (mul_nonneg hInv hK) G hGSize hGLip
  refine ⟨fun t => P (α t), fun t => hP (α t), ?_, fun t m => hPW (α t) m, ?_⟩
  · change P (α 0) = x
    rw [hα0, hPZero]
  · intro t ht
    obtain ⟨htBound, htDeriv⟩ := hα t ht
    refine ⟨(hIncrement (α t)).trans htBound, hPrice (α t) htBound, fun m => ?_⟩
    have hRead (s : ℝ) :
        ampLp (weightAmp (labelWeight m) (L • P (α s))) =
          L • (ampLp (weightAmp (labelWeight m) x) + T m (α s)) := by
      rw [arcFlow_weight_smul, ampLp_smul _ (hPW (α s) m)]
      have he : weightAmp (labelWeight m) (P (α s)) =
          weightAmp (labelWeight m) x + weightAmp (labelWeight m) (decode (α s)) :=
        arcFlow_weight_add _ _ _
      rw [he, ampLp_add (hw m) (hT m (α s)).1, (hT m (α s)).2]
      rfl
    have hRecovered : T m (Y (α t)) = ampLp (weightAmp (labelWeight m) (V (α t))) :=
      hRecover (Y (α t)) (V (α t)) (hV (α t)).1 (hV (α t)).2.1 (hV (α t)).2.2 rfl m
    simp only [hRead]
    have hd := (T m).hasFDerivAt.comp_hasDerivAt t htDeriv
    have hs := (hd.const_add (ampLp (weightAmp (labelWeight m) x))).const_smul L
    have hVelocity : L • T m (G (α t)) = ampLp (weightAmp (labelWeight m) (V (α t))) := by
      change L • T m (L⁻¹ • Y (α t)) = _
      rw [map_smul, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul, hRecovered]
    change HasDerivAt (fun s => L • (ampLp (weightAmp (labelWeight m) x) + T m (α s)))
      (L • T m (G (α t))) t at hs
    rw [hVelocity] at hs
    exact hs

end QG.Scalar.Fields
