import QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBudget
import QG.Scalar.Fields.Operators.LabelDual
import QG.Boson.LabelBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The screened amplitude representing an indicated one-spin functional. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay
open Canonical.CellRegion (bandScale)
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

set_option autoImplicit false

private def spinDirectionSpace : Submodule ℂ RealFrameAmbient where
  carrier := (screenSpace : Set RealFrameAmbient)
  zero_mem' := screenSpace.zero_mem
  add_mem' := screenSpace.add_mem
  smul_mem' a v hv := by
    filter_upwards [hv, frameRep_smul a v] with q hq he
    change Screen q (frameRep (a • v) q)
    rw [he]
    exact screen_smul a hq

private instance : CompleteSpace spinDirectionSpace :=
  (show IsClosed (spinDirectionSpace : Set RealFrameAmbient) from screen_closed).completeSpace_coe

private theorem spinDirection_valid (v : spinDirectionSpace) : Amplitude (frameRep v.val) :=
  screen_valid ⟨v.val, v.property⟩

private theorem spinDirection_rep (v : spinDirectionSpace) : ampLp (frameRep v.val) = v.val :=
  screen_rep ⟨v.val, v.property⟩

private def spinDirectionMap : spinDirectionSpace →ₗᵢ[ℂ] NewtonSpin 1 := by
  let P (v : spinDirectionSpace) := newtonSpinProduct 1 (spinDirection_valid v)
  have hGram (v w : spinDirectionSpace) : ⟪P v, P w⟫_ℂ = ⟪v, w⟫_ℂ := by
    change ⟪newtonSpinProduct 1 (spinDirection_valid v),
      newtonSpinProduct 1 (spinDirection_valid w)⟫_ℂ = ⟪v.val, w.val⟫_ℂ
    rw [newtonSpinProduct_inner, pow_one, ← ampLp_inner (spinDirection_valid v)
      (spinDirection_valid w), spinDirection_rep, spinDirection_rep]
  let T : spinDirectionSpace →ₗ[ℂ] NewtonSpin 1 :=
    { toFun := P
      map_add' := fun v w => by
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hGram]
        ring
      map_smul' := fun a v => by
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hGram,
          RingHom.id_apply]
        ring }
  exact T.isometryOfInner hGram

private theorem spinDirection_represent (Y : NewtonSpin 1) :
    ∃ f : Amp, Amplitude f ∧ normAmp f ≤ ‖Y‖ ∧
      ∀ {g : Amp} (hg : Amplitude g), pairAmp f g = ⟪Y, newtonSpinProduct 1 hg⟫_ℂ := by
  let T := spinDirectionMap.toContinuousLinearMap
  let v := T.adjoint Y
  have hv := spinDirection_valid v
  refine ⟨frameRep v.val, hv, ?_, ?_⟩
  · rw [← ampLp_norm hv, spinDirection_rep]
    change ‖T.adjoint Y‖ ≤ ‖Y‖
    calc
      _ ≤ ‖T.adjoint‖ * ‖Y‖ := T.adjoint.le_opNorm Y
      _ ≤ ‖Y‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact (mul_le_mul_of_nonneg_right spinDirectionMap.norm_toContinuousLinearMap_le
          (norm_nonneg Y)).trans_eq (one_mul _)
  · intro g hg
    let w : spinDirectionSpace := ⟨ampLp g, by
      filter_upwards [frameRep_ampLp hg, hg.2] with q hq hscreen
      rw [hq]
      exact hscreen⟩
    have hw : frameRep w.val =ᵐ[volume] g := frameRep_ampLp hg
    have hSpin : T w = newtonSpinProduct 1 hg := by
      change newtonSpinProduct 1 (spinDirection_valid w) = newtonSpinProduct 1 hg
      have hNorm : ‖newtonSpinProduct 1 (spinDirection_valid w) - newtonSpinProduct 1 hg‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), newtonSpinProduct_norm, newtonSpinProduct_norm,
          newtonSpinProduct_inner, pow_one, pow_one, pow_one,
          realFrame_pair_congr hw EventuallyEq.rfl, pair_norm_sq hg,
          ← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re]
        have hEq : normAmp (frameRep w.val) = normAmp g := by
          rw [← ampLp_norm (spinDirection_valid w), spinDirection_rep]
          exact ampLp_norm hg
        rw [hEq]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm))
    rw [← ampLp_inner hv hg, spinDirection_rep, ← hSpin]
    exact T.adjoint_inner_left w Y

private def spinDirectionWeight (lo hi : ℝ) (p : ℕ) : ℝ :=
  (1 + hi) ^ p * (1 + lo ^ (-3 / 4 : ℝ))

private theorem spinDirection_weighted {f : Amp} (hf : Amplitude f) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hSupport : ∀ q, f q ≠ 0 → lo ≤ ‖q‖ ∧ ‖q‖ ≤ hi) (p : ℕ) :
    Amplitude (weightAmp (labelWeight p) f) ∧
      normAmp (weightAmp (labelWeight p) f) ≤ spinDirectionWeight lo hi p * normAmp f := by
  let C := spinDirectionWeight lo hi p
  have hC : 0 ≤ C := by dsimp [C, spinDirectionWeight]; positivity
  have hCApp := amplitude_smul (C : ℂ) hf
  have hDom (q : Space3) (i : Component) :
      ‖weightAmp (labelWeight p) f q i‖ ≤ ‖(((C : ℂ) • f) : Amp) q i‖ := by
    by_cases hq : f q = 0
    · simp [weightAmp, hq]
    · obtain ⟨hLower, hUpper⟩ := hSupport q hq
      have hPrice : labelWeight p q ≤ C := by
        dsimp [labelWeight, C, spinDirectionWeight]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hUpper 1) p)
          (add_le_add_right (Real.rpow_le_rpow_of_nonpos hlo hLower (by norm_num)) 1)
          (by positivity) (by positivity)
      change ‖(labelWeight p q : ℂ) • f q i‖ ≤ ‖(C : ℂ) • f q i‖
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by unfold labelWeight; positivity), Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
  have hW : Amplitude (weightAmp (labelWeight p) f) := by
    refine ⟨fun i => (hCApp.1 i).mono ?_ (ae_of_all _ fun q => hDom q i), ?_⟩
    · exact (Complex.continuous_ofReal.measurable.comp
        (LabelBounds.measurable_labelWeight p)).aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with q hq using screen_smul (labelWeight p q : ℂ) hq
  refine ⟨hW, (normAmp_le_of_component_le hW hCApp hDom).trans_eq ?_⟩
  rw [← ampLp_norm hCApp, ampLp_smul _ hf, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hC, ampLp_norm hf]

/-- Pull the indicated one-spin functional back through the dilation. The
pulled annulus stays between two fixed radii, which controls every label
weight and gives a uniform order-321 norm bound. -/
theorem newton_spin_direction (c : Constants) (j : ℕ) :
    let hV := trialPhysicalAnnulus_measurable c j 1
    ∃ C ≥ (0 : ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ (j : ℝ) + 1 → u⁻¹ ≤ (j : ℝ) + 1 →
      ∀ Y : NewtonSpin 1, ∃ D : Amp, Amplitude D ∧
        (∀ p, Amplitude (weightAmp (labelWeight p) D)) ∧
        normAmp (weightAmp (labelWeight 321) D) ≤ C * ‖Y‖ ∧
        ∀ {g : Amp} (hg : Amplitude g),
          pairAmp D g = ⟪Y, newtonSpinProduct 1 (newton_indicator_amp hV (dilate_valid hu hg))⟫_ℂ := by
  intro hV
  let V := trialPhysicalAnnulus c j 1
  let J : ℝ := (j : ℝ) + 1
  let a := (Real.exp (-(j : ℝ)^4) / 2) * c.mass / c.hbar
  let b := (2 * bandScale j ^ 16) * c.mass / c.hbar
  let lo := a / J
  let hi := J * b
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hJ : 0 < J := by dsimp only [J]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity [c.quantum]
  have hb : 0 ≤ b := by dsimp only [b]; positivity [c.quantum]
  have hlo : 0 < lo := div_pos ha hJ
  have hhi : 0 ≤ hi := mul_nonneg hJ.le hb
  refine ⟨spinDirectionWeight lo hi 321, by unfold spinDirectionWeight; positivity, ?_⟩
  intro u hu huUpper huInv Y
  obtain ⟨f, hf, hfNorm, hfPair⟩ := spinDirection_represent Y
  let D := dilate u⁻¹ (V.indicator f)
  have hfV := newton_indicator_amp hV hf
  have hD : Amplitude D := dilate_valid (inv_pos.mpr hu) hfV
  have hDNorm : normAmp D ≤ ‖Y‖ := by
    have hCut : normAmp (V.indicator f) ≤ normAmp f := by
      refine normAmp_le_of_component_le hfV hf ?_
      intro q i
      by_cases hq : q ∈ V
      · rw [indicator_of_mem hq]
      · rw [indicator_of_notMem hq, Pi.zero_apply, norm_zero]
        exact norm_nonneg _
    simpa only [D, normAmp, dilate_pair (inv_pos.mpr hu)] using hCut.trans hfNorm
  have hSupport (q : Space3) (hq : D q ≠ 0) : lo ≤ ‖q‖ ∧ ‖q‖ ≤ hi := by
    have hqV : u⁻¹ • q ∈ V := by
      by_contra h
      apply hq
      funext i
      change (↑(u⁻¹ ^ (3 / 2 : ℝ)) : ℂ) * (V.indicator f) (u⁻¹ • q) i = 0
      rw [indicator_of_notMem h, Pi.zero_apply, mul_zero]
    have hAnnulus := trialPhysicalAnnulus_legEnergy c j (r := 1) zero_lt_one hqV
    have hLow : a ≤ ‖u⁻¹ • q‖ := by
      apply (div_le_iff₀ c.quantum).mpr
      rw [mul_comm ‖u⁻¹ • q‖ c.hbar]
      exact (le_div_iff₀ hMass).mp (by simpa only [div_one, legEnergy] using hAnnulus.1)
    have hHigh : ‖u⁻¹ • q‖ ≤ b := by
      apply (le_div_iff₀ c.quantum).mpr
      rw [mul_comm ‖u⁻¹ • q‖ c.hbar]
      exact (div_le_iff₀ hMass).mp (by simpa only [div_one, legEnergy] using hAnnulus.2)
    have huLower : J⁻¹ ≤ u := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hu) huInv
    have hNorm : ‖q‖ = u * ‖u⁻¹ • q‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu).le, ← mul_assoc,
        mul_inv_cancel₀ hu.ne', one_mul]
    rw [hNorm]
    exact ⟨by simpa only [lo, div_eq_mul_inv, mul_comm a J⁻¹] using
        mul_le_mul huLower hLow ha.le hu.le,
      mul_le_mul huUpper hHigh (norm_nonneg _) hJ.le⟩
  have hW (p : ℕ) := spinDirection_weighted hD hlo hhi hSupport p
  refine ⟨D, hD, fun p => (hW p).1, (hW 321).2.trans
    (mul_le_mul_of_nonneg_left hDNorm (by unfold spinDirectionWeight; positivity)), ?_⟩
  intro g hg
  calc
    _ = pairAmp (dilate u D) (dilate u g) := (dilate_pair hu D g).symm
    _ = pairAmp (V.indicator f) (dilate u g) := by rw [show dilate u D = _ from dilate_inverse hu _]
    _ = pairAmp f (V.indicator (dilate u g)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun q => by by_cases hq : q ∈ V <;> simp [hq]
    _ = _ := hfPair (newton_indicator_amp hV (dilate_valid hu hg))

end QG.Scalar.Fields
