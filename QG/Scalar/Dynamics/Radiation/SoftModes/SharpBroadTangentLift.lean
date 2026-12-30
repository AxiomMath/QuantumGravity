import QG.Scalar.Fields.Newton.Cubic.NewtonArcDecode
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Geometry.Normalization.EpochProjection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! A displacement path with derivatives in both the ordinary and weighted norms. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Scalar.Geometry
open private arcMultiplierMap arcMultiplier_budget arcLabelWeight_ge_one
  from QG.Scalar.Fields.Newton.Cubic.NewtonArcDecode
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000

private theorem broad_tangent_eq {I : Set ℝ} (hI : Convex ℝ I)
    {u v d : ℝ → RealFrameAmbient} {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hu : ∀ s ∈ I, HasDerivAt u (d s) s) (hv : ∀ s ∈ I, HasDerivAt v (d s) s)
    (h₀ : u a = v a) : u b = v b := by
  have hz (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun r => u r - v r) 0 I s := by
    have h := ((hu s hs).sub (hv s hs)).hasDerivWithinAt (s := I)
    rw [sub_self] at h
    exact h
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hz
    (fun s hs => le_of_eq (norm_zero (E := RealFrameAmbient))) ha hb
  simpa only [h₀, sub_self, sub_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using h

/-- Integrating the continuous velocity in each weighted space gives a
single representative with both derivatives on the signed interval. -/
theorem broad_tangent_lift {t : ℝ} {v : ℝ → amplitudeSpace} {f : Amp}
    (hf : Amplitude f) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f))
    (hi : v 0 = amplitudePoint hf) {g : ℝ → Amp}
    (hg : ∀ s ∈ uIcc 0 t, Amplitude (g s))
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => (v r).1) (ampLp (g s)) s)
    (hgw : ∀ s ∈ uIcc 0 t, ∀ m, Amplitude (weightAmp (labelWeight m) (g s)))
    (hc : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (g s))) (uIcc 0 t)) :
    ∃ x : ℝ → Amp, (∀ s, Amplitude (x s)) ∧
      (∀ s m, Amplitude (weightAmp (labelWeight m) (x s))) ∧
      ∀ s ∈ uIcc 0 t, ampLp (x s) = (v s).1 ∧
        HasDerivAt (fun r => ampLp (x r)) (ampLp (g s)) s ∧
        HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (x r)))
          (ampLp (weightAmp (labelWeight 1) (g s))) s := by
  let point {a : Amp} (ha : Amplitude a) : screenSpace :=
    ⟨ampLp a, (amplitudePoint ha).2⟩
  let p (m : ℕ) (k : Space3) := (labelWeight m k)⁻¹
  have hBound (m : ℕ) (k : Space3) : |p m k| ≤ 1 := by
    have h := arcLabelWeight_ge_one m k
    exact (abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))).trans_le (inv_le_one_of_one_le₀ h)
  have hBudget (m : ℕ) :=
    arcMultiplier_budget (LabelBounds.measurable_labelWeight m).inv zero_le_one (hBound m)
  let T (m : ℕ) : screenSpace →L[ℝ] RealFrameAmbient := arcMultiplierMap (p m) 1 (hBudget m)
  have hCancel (m : ℕ) (k : Space3) : (labelWeight m k : ℂ) * (p m k : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, show labelWeight m k * p m k = 1 from
      mul_inv_cancel₀ (zero_lt_one.trans_le (arcLabelWeight_ge_one m k)).ne', Complex.ofReal_one]
  have hUndo (m : ℕ) {a : Amp} (ha : Amplitude a)
      (haW : Amplitude (weightAmp (labelWeight m) a)) : T m (point haW) = ampLp a := by
    change ampLp (weightAmp (p m) (frameRep (ampLp (weightAmp (labelWeight m) a)))) = _
    apply ampLp_congr (hBudget m (point haW)).1 ha
    filter_upwards [frameRep_ampLp haW] with k hk
    change (p m k : ℂ) • frameRep (ampLp (weightAmp (labelWeight m) a)) k = a k
    rw [hk]
    change (p m k : ℂ) • ((labelWeight m k : ℂ) • a k) = _
    rw [smul_smul, mul_comm, hCancel, one_smul]
  let clamp : ℝ → uIcc 0 t := projIcc (min 0 t) (max 0 t) min_le_max
  have hClamp (s : ℝ) (hs : s ∈ uIcc 0 t) : (clamp s).1 = s :=
    congrArg Subtype.val (projIcc_of_mem _ hs)
  let rate (m : ℕ) (s : ℝ) : screenSpace := point (hgw (clamp s).1 (clamp s).2 m)
  have hRate (m : ℕ) : Continuous (rate m) := by
    apply continuous_induced_rng.mpr
    exact (hc m).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc : Continuous clamp)) (fun s => (clamp s).2)
  let W (m : ℕ) (s : ℝ) : screenSpace := point (hw m) + ∫ r in (0 : ℝ)..s, rate m r
  have hW (m : ℕ) (s : ℝ) : HasDerivAt (W m) (rate m s) s := by
    exact (intervalIntegral.integral_hasDerivAt_right ((hRate m).intervalIntegrable _ _)
      (hRate m).aestronglyMeasurable.stronglyMeasurableAtFilter (hRate m).continuousAt).const_add _
  have hInit (m : ℕ) : T m (W m 0) = ampLp f := by
    simpa only [W, intervalIntegral.integral_same, add_zero] using hUndo m hf (hw m)
  have hD (m : ℕ) (s : ℝ) :
      HasDerivAt (fun r => T m (W m r)) (ampLp (g (clamp s).1)) s := by
    have h := (T m).hasFDerivAt.comp_hasDerivAt s (hW m s)
    rw [show T m (rate m s) = ampLp (g (clamp s).1) from
      hUndo m (hg (clamp s).1 (clamp s).2) (hgw (clamp s).1 (clamp s).2 m)] at h
    exact h
  have hCommon (m : ℕ) (s : ℝ) : T 0 (W 0 s) = T m (W m s) :=
    broad_tangent_eq convex_univ (mem_univ (0 : ℝ)) (mem_univ s)
      (fun r _ => hD 0 r) (fun r _ => hD m r) ((hInit 0).trans (hInit m).symm)
  have hv (s : ℝ) (hs : s ∈ uIcc 0 t) : T 0 (W 0 s) = (v s).1 :=
    broad_tangent_eq (convex_uIcc (𝕜 := ℝ) 0 t) left_mem_uIcc hs
      (fun r hr => by simpa only [hClamp r hr] using hD 0 r) hd
      ((hInit 0).trans (congrArg Subtype.val hi).symm)
  let x (s : ℝ) : Amp := weightAmp (p 0) (frameRep (W 0 s))
  have hx (s : ℝ) : Amplitude (x s) := (hBudget 0 (W 0 s)).1
  have hX (s : ℝ) : ampLp (x s) = T 0 (W 0 s) := rfl
  have hWeighted (s : ℝ) (m : ℕ) :
      Amplitude (weightAmp (labelWeight m) (x s)) ∧
        ampLp (weightAmp (labelWeight m) (x s)) = (W m s).1 := by
    have hLeft := frameRep_ampLp (hx s)
    rw [hX s, hCommon m s] at hLeft
    have hRight : frameRep (T m (W m s)) =ᵐ[volume] weightAmp (p m) (frameRep (W m s)) :=
      frameRep_ampLp (hBudget m (W m s)).1
    have hEq : weightAmp (labelWeight m) (x s) =ᵐ[volume] frameRep (W m s) := by
      filter_upwards [hLeft.symm.trans hRight] with k hk
      change (labelWeight m k : ℂ) • x s k = _
      rw [hk]
      change (labelWeight m k : ℂ) • ((p m k : ℂ) • frameRep (W m s) k) = _
      rw [smul_smul, hCancel, one_smul]
    have hAmp := (amplitude_congr hEq).mpr (screen_valid (W m s))
    exact ⟨hAmp, (ampLp_congr hAmp (screen_valid (W m s)) hEq).trans (screen_rep (W m s))⟩
  refine ⟨x,hx,fun s m => (hWeighted s m).1,fun s hs => ⟨(hX s).trans (hv s hs),?_,?_⟩⟩
  · exact (by simpa only [hClamp s hs] using hD 0 s :
      HasDerivAt (fun r => T 0 (W 0 r)) (ampLp (g s)) s).congr_of_eventuallyEq
        (Eventually.of_forall hX)
  · have h := screenSpace.subtypeL.hasFDerivAt.comp_hasDerivAt s (hW 1 s)
    change HasDerivAt (fun r => (W 1 r).1)
      (ampLp (weightAmp (labelWeight 1) (g (clamp s).1))) s at h
    rw [hClamp s hs] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => (hWeighted r 1).2)

end QG.Scalar.Dynamics.Radiation
