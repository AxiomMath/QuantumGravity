import QG.Scalar.Fields.Occupation.GuardEnergy
import QG.Scalar.Fields.Energy.Traces.FittedEnergy
import QG.Scalar.Fields.Energy.Traces.CorrectionColumns
import QG.Scalar.Fields.Energy.Traces.RoundedResidual
import QG.Scalar.Fields.Energy.Traces.RegularColumns
import QG.Scalar.Fields.Energy.Traces.RoundedPrice

/-! Closure of the prescribed regular form on the first guard block. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ENNReal

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Spectral
open QG.ScalarModel.BH hiding Compression Windows compressedForm corrected
open QG.Canonical.BH (Compression Windows compressedForm corrected)

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {g : Guard.Cut x s J} {P G : Op x.H}

private theorem freeCore_root {v : x.H.E} (hv : core x v) : v ∈ x.F.energy.root.domain := by
  obtain ⟨N, hN⟩ := hv
  let A := x.F.energy
  let := A.finite v
  have hA := (Boson.freeOrbit x.F c.quantum).positive
  have hproj := projLaw A (s := Iic (N : ℝ)) measurableSet_Iic v
  change A.P (Iic (N : ℝ)) v = v at hN
  rw [hN] at hproj
  have hs : ∀ᵐ e ∂A.law v, e ∈ Iic (N : ℝ) := hproj ▸ ae_restrict_mem measurableSet_Iic
  apply (rootDom hA v).mpr
  apply (integrable_const (N : ℝ)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [positiveAE hA v, hs] with e he heN
  exact (Real.norm_of_nonneg he).trans_le heN

private theorem freeCore_dense (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    Dense {v | core x v} := fun v => mem_closure_of_tendsto (roundedCoreProjection_strong S v)
      (Eventually.of_forall fun N => roundedCoreProjection_mem_core S hF N v)

private theorem real_series_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {m a : ℝ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (h : (∑' j, ENNReal.ofReal (f j)) ≤ ENNReal.ofReal a * ENNReal.ofReal m) :
    Summable f ∧ (∑' j, f j) ≤ a * m := by
  rw [← ENNReal.ofReal_mul ha] at h
  have hs := (nonnegative_series_iff f hf).mp (h.trans_lt ENNReal.ofReal_lt_top)
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs] at h
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hm)).mp h⟩

private theorem fittedColumn_factor (h : Windows g) {j : ℕ} (hj : s.floor ≤ j) :
    ∃ V : Op x.H, fittedColumn h j = V * freeWindow x (s.χ j) := by
  refine ⟨(Real.sqrt (r j) : ℂ) • (h.fit j).bounded (fun t => (Real.sqrt (h.clip j t) : ℂ)), ?_⟩
  rw [fittedColumn, ite_eq_left hj, smul_mul_assoc]

private theorem roundingRows_absorbed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hI : GuardInput S g P G) (h : Windows g) {κ : ℝ} (hκ : 0 < κ)
    (hgap : 2 * g.base ^ (-1 / 128 : ℝ) ≤ κ / 4)
    (hfit : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) →
      ENNReal.ofReal κ * fittedPowerMoment x v ≤ ∑' j, ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2))
    (hcorr : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, g.base ≤ e / c.mass) →
      (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≤ ENNReal.ofReal (κ / 4) * fittedPowerMoment x v)
    (v : x.H.E) :
    let y := (G * g.guardOp * P) v
    let E : Spectrum x.H := (roundingGapObservable c).spectral S
    Summable (fun j => ‖fittedColumn h j y‖ ^ 2) →
    Summable (fun j => ‖spectralRootRow E j y‖ ^ 2) ∧ Summable (correctionMajorant h y) ∧
      (∑' j, ‖spectralRootRow E j y‖ ^ 2) + (∑' j, correctionMajorant h y j) ≤
        (1/2 : ℝ) * (∑' j, ‖fittedColumn h j y‖ ^ 2) := by
  dsimp only
  intro hs
  let y := (G * g.guardOp * P) v
  let E : Spectrum x.H := (roundingGapObservable c).spectral S
  have hhigh := hI.free_support S hF v
  have hfloor := hhigh.mono fun e he => g.high.2.1.trans he
  have hroot : Integrable (fun e : ℝ => (e / c.mass) ^ (127 / 128 : ℝ)) (x.F.energy.law y) :=
    fittedColumn_power_integrable h y hfloor hs
  have hb : 0 < g.base := lt_of_lt_of_le (by unfold r; positivity) g.high.2.1
  let m := ∫ e, (e / c.mass) ^ (127 / 128 : ℝ) ∂x.F.energy.law y
  have hn : ∀ᵐ e ∂x.F.energy.law y, 0 ≤ (e / c.mass) ^ (127 / 128 : ℝ) :=
    hhigh.mono fun _ he => Real.rpow_nonneg (hb.le.trans he) _
  have hm : 0 ≤ m := integral_nonneg_of_ae hn
  have hl : fittedPowerMoment x y = ENNReal.ofReal m :=
    (ofReal_integral_eq_lintegral_ofReal hroot hn).symm
  have hG := roundingGap_power_bound S hF y hb (hI.wave_retained S v)
  change (∫⁻ e, ENNReal.ofReal e ∂E.law y) ≤
    ENNReal.ofReal (2 * g.base ^ (-1 / 128 : ℝ)) * fittedPowerMoment x y at hG
  rw [← spectralRootRow_lintegral E (roundingGap_nonnegative c S), hl] at hG
  have hG' := hG.trans (show ENNReal.ofReal (2 * g.base ^ (-1 / 128 : ℝ)) * ENNReal.ofReal m ≤
    ENNReal.ofReal (κ / 4) * ENNReal.ofReal m by gcongr)
  obtain ⟨hsG, hGB⟩ := real_series_le (fun _ => sq_nonneg _) hm (by positivity : 0 ≤ κ / 4) hG'
  have hc := hcorr y hhigh
  rw [hl] at hc
  obtain ⟨hsK, hKB⟩ := real_series_le (correctionMajorant_nonneg h y) hm
    (by positivity : 0 ≤ κ / 4) hc
  have hFfit := hfit y hfloor
  rw [hl, ← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs] at hFfit
  have hFfit := (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)).mp hFfit
  refine ⟨hsG, hsK, ?_⟩
  linarith only [hGB, hKB, hFfit]

/-- Selector-weighted lower and free-energy upper comparisons for the regular form. -/
def regularFormPriceBounds (P : Op x.H) (C : Spectrum x.H) : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ v ∈ C.root.domain,
    Integrable (fun e : ℝ => (e / c.mass) / selectorWeight (e / c.mass)) (x.F.energy.law (P v)) ∧
    (∫ e, (e / c.mass) / selectorWeight (e / c.mass) ∂x.F.energy.law (P v)) ≤ K * rawMean C v) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ v : x.H.E, P v ∈ x.F.energy.root.domain →
    v ∈ C.root.domain ∧ rawMean C v ≤ K * freePrice x (P v))

/-- The prescribed closed regular compression with both form comparisons. -/
theorem regularCompressedFormWithPrice (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hI : GuardInput S g P G) (hw : g.w = selectorWeight) (h : Windows g)
    {κ : ℝ} (hκ : 0 < κ) (hgap : 2 * g.base ^ (-1 / 128 : ℝ) ≤ κ / 4)
    (hfit : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) →
      ENNReal.ofReal κ * fittedPowerMoment x v ≤ ∑' j, ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2))
    (hcorr : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, g.base ≤ e / c.mass) →
      (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≤ ENNReal.ofReal (κ / 4) * fittedPowerMoment x v) :
    ∃ C : Spectrum x.H, compressedForm h P G C ∧ regularFormPriceBounds P C := by
  let A : Spectrum x.H := (roundedObservable c).spectral S
  let E : Spectrum x.H := (roundingGapObservable c).spectral S
  let T := G * g.guardOp * P
  let U₀ (j : ℕ) := spectralRootRow A j * roundedResidual P T
  let U₁ (j : ℕ) := spectralRootRow E j * P
  let U₂ (j : ℕ) := fittedColumn h j * T
  let U₃ (j : ℕ) := correctionPositiveColumn h j * T
  let V₀ (j : ℕ) := spectralRootRow E j * T
  let V₁ (j : ℕ) := correctionNegativeColumn h j * T
  have hTP : T * P = T := by dsimp only [T]; rw [mul_assoc, hI.first.2.1]
  have hP := hI.first.1
  have hPP : IsIdempotentElem P := hI.first.2.1
  have hTT : T.adjoint * T ≤ P := hI.square_le
  have hPc (B : Set ℝ) (hB : MeasurableSet B) : Commute P (A.P B) := by
    simpa only [hI.rounded] using (hI.events B hB).1
  have hTc (B : Set ℝ) (hB : MeasurableSet B) : Commute T (A.P B) := by
    simpa only [hI.rounded] using (hI.events B hB).2
  have hA : A.nonnegative := roundedSpectrum_nonnegative c S
  have hE : E.nonnegative := roundingGap_nonnegative c S
  have hU0P (j : ℕ) : U₀ j * P = U₀ j :=
    (roundedResidual_row_projection A P T hP hPP hTP hTT hPc j).1
  have hU1P (j : ℕ) : U₁ j * P = U₁ j := by dsimp only [U₁]; rw [mul_assoc, hI.first.2.1]
  have hU2P (j : ℕ) : U₂ j * P = U₂ j := by dsimp only [U₂]; rw [mul_assoc, hTP]
  have hU3P (j : ℕ) : U₃ j * P = U₃ j := by dsimp only [U₃]; rw [mul_assoc, hTP]
  have hV0P (j : ℕ) : V₀ j * P = V₀ j := by dsimp only [V₀]; rw [mul_assoc, hTP]
  have hV1P (j : ℕ) : V₁ j * P = V₁ j := by dsimp only [V₁]; rw [mul_assoc, hTP]
  have hguardPrice (v : x.H.E) (hp : P v ∈ x.F.energy.root.domain) :
      T v ∈ x.F.energy.root.domain ∧ freePrice x (T v) ≤ (65 / 64 : ℝ) ^ 16 * freePrice x (P v) := by
    have he : T (P v) = T v := DFunLike.congr_fun hTP v
    simpa only [he] using commuting_contraction_freePrice S hF T hI.normInput hTc hp
  have hfreeDiag (v : x.H.E) (hp : P v ∈ x.F.energy.root.domain) :
      T v ∈ x.F.energy.root.domain ∧
      HasSum (fun j => ‖U₀ j v‖ ^ 2) (rawMean A (P v) - rawMean A (T v)) ∧
      HasSum (fun j => ‖U₁ j v‖ ^ 2) (freePrice x (P v) - rawMean A (P v)) ∧
      HasSum (fun j => ‖V₀ j v‖ ^ 2) (freePrice x (T v) - rawMean A (T v)) := by
    have ht := (hguardPrice v hp).1
    have hpA : P v ∈ A.root.domain := (rounded_root_domain S hF) ▸ hp
    have htA : T v ∈ A.root.domain := (rounded_root_domain S hF) ▸ ht
    obtain ⟨hpE,hpM⟩ := roundingGap_mean S hF hp
    obtain ⟨htE,htM⟩ := roundingGap_mean S hF ht
    exact ⟨ht,roundedResidual_row_mean A hA P T hP hPP hTT hPc hTc hpA htA,
      hpM ▸ spectralRootRow_mean E hE hpE, htM ▸ spectralRootRow_mean E hE htE⟩
  have hfree (v : x.H.E) (hp : P v ∈ x.F.energy.root.domain) :
      Summable (fun j => ‖U₀ j v‖ ^ 2) ∧ Summable (fun j => ‖U₁ j v‖ ^ 2) ∧
        Summable (fun j => ‖U₂ j v‖ ^ 2) ∧ Summable (fun j => ‖U₃ j v‖ ^ 2) := by
    obtain ⟨ht,h0,h1,_⟩ := hfreeDiag v hp
    have hbound := correctionMajorant_series_le h ht (fun _ hj => correctionRatio_le_sup h hj)
    exact ⟨h0.summable,h1.summable,fittedColumn_summable_of_root h ht,
      (correctionColumns_summable h hbound.1).1⟩
  have hcore (v : x.H.E) (hv : core x v) := hfree v (hI.price_domain S hF (freeCore_root hv)).1
  have hpert (v : x.H.E) (hs :
      Summable (fun j => ‖U₀ j v‖ ^ 2) ∧ Summable (fun j => ‖U₁ j v‖ ^ 2) ∧
        Summable (fun j => ‖U₂ j v‖ ^ 2) ∧ Summable (fun j => ‖U₃ j v‖ ^ 2)) :
      Summable (fun j => ‖V₀ j v‖ ^ 2) ∧ Summable (fun j => ‖V₁ j v‖ ^ 2) ∧
        (∑' j, ‖V₀ j v‖ ^ 2) + (∑' j, ‖V₁ j v‖ ^ 2) ≤ (1/2 : ℝ) *
          ((∑' j, ‖U₀ j v‖ ^ 2) + (∑' j, ‖U₁ j v‖ ^ 2) +
            (∑' j, ‖U₂ j v‖ ^ 2) + (∑' j, ‖U₃ j v‖ ^ 2)) := by
    obtain ⟨hs₀,hsK,hb⟩ := roundingRows_absorbed S hF hI h hκ hgap hfit hcorr v hs.2.2.1
    have he : (fun j => ‖V₁ j v‖ ^ 2) = correctionMajorant h (T v) :=
      funext fun j => (correctionColumns_spec h (T v) j).2.2
    refine ⟨hs₀, he.symm ▸ hsK, ?_⟩
    rw [he]
    calc
      _ ≤ (1/2 : ℝ) * (∑' j, ‖U₂ j v‖ ^ 2) := hb
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hu (U : ℕ → Op x.H) : 0 ≤ ∑' j, ‖U j v‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
        linarith only [hu U₀, hu U₁, hu U₃]
  obtain ⟨C,hCn,hCdom,hCmean,hCcomm,hCzero,hCnorm⟩ :=
    fourPositiveTwoNegativeSpectrum U₀ U₁ U₂ U₃ V₀ V₁ P hP hPP hU0P hU1P hU2P hU3P hV0P hV1P
      (freeCore_dense S hF) hcore (by norm_num) (by norm_num) hpert
  have hfreeFormula (v : x.H.E) (hp : P v ∈ x.F.energy.root.domain) :
      T v ∈ x.F.energy.root.domain ∧ v ∈ C.root.domain ∧
        HasSum (fun j => if s.floor ≤ j then corrected h j (T v) else 0)
          (rawMean C v - freePrice x (P v) + freePrice x (T v)) := by
    obtain ⟨ht,h0,h1,hV0⟩ := hfreeDiag v hp
    obtain ⟨hs₀,hs₁,hs₂,hs₃⟩ := hfree v hp
    have hC : v ∈ C.root.domain := (hCdom v).mpr ⟨hs₀,hs₁,hs₂,hs₃⟩
    have hsV1 := (hpert v ⟨hs₀,hs₁,hs₂,hs₃⟩).2.1
    have hsum := ((hs₂.hasSum.add hs₃.hasSum).sub hsV1.hasSum).congr_fun
      (g := fun j => if s.floor ≤ j then corrected h j (T v) else 0) (fun j => by
      have hFrow := fittedColumn_sq_eq_corrected_add h j (T v)
      have hCrow := (correctionColumns_spec h (T v) j).1
      simp only [U₂,U₃,V₁,mul_apply_eq_comp]
      linarith only [hFrow,hCrow])
    refine ⟨ht,hC,?_⟩
    rw [hCmean v hC,h0.tsum_eq,h1.tsum_eq,hV0.tsum_eq]
    convert hsum using 1
    ring
  refine ⟨C, ⟨hCn,hCzero,hCcomm,?_,?_⟩, ?_, ?_⟩
  · intro v hv
    have hp := (hI.price_domain S hF (freeCore_root hv)).1
    obtain ⟨ht,hC,hs⟩ := hfreeFormula v hp
    have hz : freePrice x (0 : x.H.E) = 0 := by
      unfold freePrice
      have hpositive := (Boson.freeOrbit x.F c.quantum).positive
      have hg : Graph x.F.energy.root 0 0 := ⟨zero_mem _, map_zero _⟩
      rw [show rawMean x.F.energy (0 : x.H.E) = ‖(0 : x.H.E)‖ ^ 2 from (rootMoment hpositive hg).symm]
      simp
    refine ⟨hp,ht,hC,?_⟩
    change HasSum (fun j => if s.floor ≤ j then corrected h j (T v) else 0)
      (rawMean C v - freePrice x (P v) + freePrice x (T v) - freePrice x (freeWindow x s.lowχ (T v)))
    rw [hI.low_window_zero S hF v,hz,sub_zero]
    exact hs
  · intro v
    let Q (N : ℕ) := roundedCoreProjection S c N
    let R (N : ℕ) : Op x.H := 1 - Q N
    have hQst (N : ℕ) : IsStarProjection (Q N) := by
      change IsStarProjection (A.P (Iic (r N)))
      refine ⟨?_, A.symm _ measurableSet_Iic⟩
      change A.P _ * A.P _ = A.P (Iic (r N))
      rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hRt : Tendsto (fun N => R N (v : x.H.E)) atTop (𝓝 0) := by
      simpa only [R, sub_apply, one_apply_eq_self, sub_self] using
        (tendsto_const_nhds (x := (v : x.H.E))).sub (roundedCoreProjection_strong S v)
    have hQT (N : ℕ) : Commute T (Q N) := hTc _ measurableSet_Iic
    obtain ⟨hs₀,hs₁,hs₂,hs₃⟩ := (hCdom v).mp v.property
    have hc₀ (N j : ℕ) : Commute (U₀ j) (R N) :=
      (Commute.one_right _).sub_right (roundedResidual_row_commute A P T hPc hTc j _ measurableSet_Iic)
    have hc₁ (N j : ℕ) : Commute (U₁ j) (R N) := by
      apply (Commute.one_right _).sub_right
      exact ((spectralRootRow_commute E (Q N) (fun B hB =>
        shell_commute S (roundedObservable c) (roundingGapObservable c) measurableSet_Iic hB) j).mul_right
          (hPc (Iic (r N)) measurableSet_Iic).symm).symm
    have hrn (N : ℕ) : ‖R N‖ ≤ 1 := (hQst N).one_sub.norm_le
    have ht0 := (columnSquare_tendsto_of_commuting U₀ R v hrn hc₀ hRt hs₀).2
    have ht1 := (columnSquare_tendsto_of_commuting U₁ R v hrn hc₁ hRt hs₁).2
    obtain ⟨_,ns,hns,ht2⟩ := fittedColumn_error_subseq S hF s (fittedColumn h) T hQT
      (fun j hj => by simp [fittedColumn, not_le.mpr hj]) (fun _ hj => fittedColumn_factor h hj)
      (fun j hj u => by simpa only [hw] using fittedColumn_row_lower h hj u)
      (fun j hj u => by simpa only [hw] using fittedColumn_row_upper h hj u) v hs₂
    have hsK := (roundingRows_absorbed S hF hI h hκ hgap hfit hcorr v hs₂).2.1
    have ht3 := (correctionColumns_exhaustion h S hF T hQT v hsK).2.1
    have hnsT : Tendsto ns atTop atTop := hns.tendsto_atTop
    let u (n : ℕ) : C.root.domain :=
      ⟨Q (ns n) v, (hCdom _).mpr
        (hcore _ (roundedCoreProjection_mem_core S hF _ v))⟩
    refine ⟨u, fun n => roundedCoreProjection_mem_core S hF _ v,
      (roundedCoreProjection_strong S v).comp hnsT, ?_⟩
    have hsums : Tendsto (fun n =>
        (∑' j, ‖U₀ j (R (ns n) v)‖ ^ 2) + (∑' j, ‖U₁ j (R (ns n) v)‖ ^ 2) +
          (∑' j, ‖U₂ j (R (ns n) v)‖ ^ 2) + (∑' j, ‖U₃ j (R (ns n) v)‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_add, U₂,U₃,mul_apply_eq_comp] using
        ((((ht0.comp hnsT).add (ht1.comp hnsT)).add ht2).add (ht3.comp hnsT))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsums)
    refine Eventually.of_forall fun n => ?_
    have hd := hCnorm _ _ (graphSub (show Graph C.root v (C.root v) from ⟨v.property,rfl⟩)
      (show Graph C.root (u n : x.H.E) (C.root (u n)) from ⟨(u n).property,rfl⟩))
    rw [norm_sub_rev]
    exact Real.le_sqrt_of_sq_le hd
  · apply rounded_fitted_price_form_lower h hw S hF P T hP hPP hTT hPc hTc C
    · intro v _
      exact (hI.free_support S hF v).mono fun _ he => g.high.2.1.trans he
    · intro v hv
      have hU := (hCdom v).mp hv
      let p₀ := ∑' j, ‖U₀ j v‖ ^ 2
      let p₁ := ∑' j, ‖U₁ j v‖ ^ 2
      let p₂ := ∑' j, ‖U₂ j v‖ ^ 2
      let p₃ := ∑' j, ‖U₃ j v‖ ^ 2
      have hnonneg (U : ℕ → Op x.H) : 0 ≤ ∑' j, ‖U j v‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
      refine ⟨p₀ + p₁ + p₂ + p₃, (∑' j, ‖V₀ j v‖ ^ 2) + (∑' j, ‖V₁ j v‖ ^ 2),
        add_nonneg (add_nonneg (add_nonneg (hnonneg U₀) (hnonneg U₁)) (hnonneg U₂)) (hnonneg U₃),
        ?_, hCmean v hv, ?_⟩
      · linarith only [(hpert v hU).2.2]
      · change (∑' j, ENNReal.ofReal (‖U₀ j v‖ ^ 2)) + (∑' j, ENNReal.ofReal (‖U₂ j v‖ ^ 2)) ≤ _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hU.1,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hU.2.2.1,
          ← ENNReal.ofReal_add (hnonneg U₀) (hnonneg U₂)]
        apply ENNReal.ofReal_le_ofReal
        linarith only [hnonneg U₁, hnonneg U₃]
  · let K := max 1 (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2)
    let a : ℝ := (65 / 64) ^ 16
    have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
    have ha : 0 ≤ a := by positivity
    refine ⟨1 + K * a, by linarith [mul_nonneg hK ha], ?_⟩
    intro v hp
    obtain ⟨ht,hC,hs⟩ := hfreeFormula v hp
    have hTy := (hguardPrice v hp).2
    have hpositive := (Boson.freeOrbit x.F c.quantum).positive
    have hmass : 0 ≤ c.mass := Real.sqrt_nonneg _
    have htn : 0 ≤ freePrice x (T v) := div_nonneg (integral_nonneg_of_ae (positiveAE hpositive _)) hmass
    have hb := corrected_series_le h ht
    have hs' := hs.summable.tsum_le_tsum (fun _ => le_abs_self _) hb.1
    rw [hs.tsum_eq] at hs'
    refine ⟨hC, ?_⟩
    calc
      rawMean C v ≤ freePrice x (P v) + (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2) *
          freePrice x (T v) := by linarith only [hs', hb.2, htn]
      _ ≤ freePrice x (P v) + K * freePrice x (T v) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) htn)
      _ ≤ freePrice x (P v) + K * (a * freePrice x (P v)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hTy hK)
      _ = _ := by ring

/-- The prescribed closed regular compression on the first guard block. -/
theorem regularCompressedForm (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hI : GuardInput S g P G) (hw : g.w = selectorWeight) (h : Windows g)
    {κ : ℝ} (hκ : 0 < κ) (hgap : 2 * g.base ^ (-1 / 128 : ℝ) ≤ κ / 4)
    (hfit : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) →
      ENNReal.ofReal κ * fittedPowerMoment x v ≤ ∑' j, ENNReal.ofReal (‖fittedColumn h j v‖ ^ 2))
    (hcorr : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, g.base ≤ e / c.mass) →
      (∑' j, ENNReal.ofReal (correctionMajorant h v j)) ≤ ENNReal.ofReal (κ / 4) * fittedPowerMoment x v) :
    ∃ C : Spectrum x.H, compressedForm h P G C := by
  obtain ⟨C,hC,_⟩ := regularCompressedFormWithPrice S hF hI hw h hκ hgap hfit hcorr
  exact ⟨C,hC⟩

/-- The installed compression for arbitrary bounded self-adjoint seeds and a
subpower correction envelope. The sharp base can exceed any imposed threshold. -/
theorem regularCompressionWithPrice_exists (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hs : 0 < s.floor) (hJ : 0 < J) (baseMin : ℝ) (energy counts : Plateau) (K D Z : ℕ → Op x.H)
    (hK : ∀ j, IsSelfAdjoint (K j)) (hD : ∀ j, IsSelfAdjoint (D j)) (hZ : ∀ j, IsSelfAdjoint (Z j))
    (hsmall : subpower atTop r (fun j => ‖D j‖) 0) :
    ∃ d : Compression x J s, baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧
      d.guard.w = selectorWeight ∧ GuardInput S d.guard d.P d.G ∧
      d.windows.energy = energy ∧ d.windows.counts = counts ∧
      regularFormPriceBounds d.P d.C ∧
      (∀ j,
        let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
        let U := d.windows.counts.window x.F.number j ((r j) ^ 2)
        (d.windows.fit j).operator = everywhere (T * K j * T) ∧
          d.windows.correction j = T * D j * T ∧ d.Z j = U * Z j * U) := by
  obtain ⟨κ,hκ,hfit⟩ := fittedColumn_integral_le_selector
  obtain ⟨D₀,_,hcorr⟩ := correctionMajorant_power_le_regularWide (fun j => ‖D j‖) hsmall
    (δ := κ / 4) (by positivity)
  have hlim : Tendsto (fun b : ℝ => 2 * b ^ (-1 / 128 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 128)).const_mul (2 : ℝ)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds (by positivity : 0 < κ / 4)))
  let base := max (max baseMin (2 * r s.floor)) (max D₀ R)
  have hb : 2 * r s.floor ≤ base := (le_max_right _ _).trans (le_max_left _ _)
  have hbD : D₀ ≤ base := (le_max_left _ _).trans (le_max_right _ _)
  have hbR : R ≤ base := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨g,P,G,hI,hbase,hsteps,hw⟩ := guardInput_exists S hF hs hb hJ
  obtain ⟨W,_,henergy,hcounts,_,hξ,hseed⟩ := regularWindows g hw S hF energy counts K D Z hK hD hZ hsmall
  have hcg : 2 * g.base ^ (-1 / 128 : ℝ) ≤ κ / 4 := hbase ▸ (hR base hbR).le
  have hDdom (j : ℕ) := regularWindows_correction_norm_le W D j (hseed j).2.1
  obtain ⟨C,hC,hprice⟩ := regularCompressedFormWithPrice S hF hI hw W hκ hcg (hfit g hw W) (fun v hv =>
    hcorr W hξ hDdom v (hv.mono fun _ he => hbD.trans (hbase ▸ he)))
  exact ⟨⟨C,P,g,hI.first,G,hI.localizer,W,hC⟩,
    hbase ▸ (le_max_left baseMin (2 * r s.floor)).trans (le_max_left _ _),hsteps,hw,hI,henergy,hcounts,hprice,
    fun j => ⟨(hseed j).1,(hseed j).2.1,(hseed j).2.2.1⟩⟩

/-- The installed compression with its guard, plateaus and exact seed sandwiches. -/
theorem regularCompression_exists (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hs : 0 < s.floor) (hJ : 0 < J) (baseMin : ℝ) (energy counts : Plateau) (K D Z : ℕ → Op x.H)
    (hK : ∀ j, IsSelfAdjoint (K j)) (hD : ∀ j, IsSelfAdjoint (D j)) (hZ : ∀ j, IsSelfAdjoint (Z j))
    (hsmall : subpower atTop r (fun j => ‖D j‖) 0) :
    ∃ d : Compression x J s, baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧
      d.guard.w = selectorWeight ∧ GuardInput S d.guard d.P d.G ∧
      d.windows.energy = energy ∧ d.windows.counts = counts ∧
      (∀ j,
        let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
        let U := d.windows.counts.window x.F.number j ((r j) ^ 2)
        (d.windows.fit j).operator = everywhere (T * K j * T) ∧
          d.windows.correction j = T * D j * T ∧ d.Z j = U * Z j * U) := by
  obtain ⟨d,hbase,hsteps,hw,hI,henergy,hcounts,_,hseeds⟩ :=
    regularCompressionWithPrice_exists S hF hs hJ baseMin energy counts K D Z hK hD hZ hsmall
  exact ⟨d,hbase,hsteps,hw,hI,henergy,hcounts,hseeds⟩

end QG.Scalar.Fields
