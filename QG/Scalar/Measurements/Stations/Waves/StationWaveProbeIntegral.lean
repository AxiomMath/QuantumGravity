import QG.Scalar.Measurements.Stations.Waves.StationWaveProbePair
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux

/-! Time-integrated real probe pairings for the two advanced quadratures. -/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- The mixed Wronskians against the homogeneous probe are the two
components of the time-integrated complex pairing, with a minus sign. -/
theorem stationWaveProbeIntegral {a l b : ℝ} (ha : a < l) (hl : l < b)
    {χ : ℝ × ℝ → ℝ} (hχ : StationWaveWindow a l b χ)
    {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hAxis : ∀ s, (s,(0:ℝ)) ∉ tsupport w)
    {F : ℝ → Lp ℂ 2 (volume : Measure ℝ)} (hF : Continuous F)
    (hRep : ∀ s, ⇑(F s) =ᵐ[volume] fun x => w (s,x))
    {V Y Z W : ℝ × ℝ → ℝ} {k : ℕ → ℝ → ℝ}
    (hY : StationWaveAdvancedField a b V Y (stationWaveLoad χ (Complex.re ∘ w)))
    (hZ : StationWaveAdvancedField a b V Z (stationWaveLoad χ (Complex.im ∘ w)))
    (hW : StationWaveField b a 0 V W k)
    {P : ℝ → Lp ℝ 2 (volume : Measure ℝ)} (hP : Continuous P)
    (hPath : ∀ s ∈ Icc a l, ⇑(P s) =ᵐ[volume] fun x => stationWaveLoad χ W (s,x)) :
    let r := ∫ s in a..l, ⟪stationWaveComplex (P s),F s⟫_ℂ;
    -stationWaveAdvancedForm a b Y W = r.re ∧ -stationWaveAdvancedForm a b Z W = r.im := by
  let q (s : ℝ) := ⟪stationWaveComplex (P s), F s⟫_ℂ
  have hInt : IntervalIntegrable q volume a l :=
    ((stationWaveComplex.continuous.comp hP).inner hF).intervalIntegrable a l
  have hEq (p : ℝ × ℝ) (ht : a ≤ p.1) (htx : p.1 + p.2 ≤ b) (hx : 0 < p.2) :
      ContDiffAt ℝ 2 W p ∧ stationWaveResidual V W p = 0 := by
    refine ⟨?_, ?_⟩
    · simpa using hW.regular p ht htx hx
    · simpa only [stationWaveTime_zero] using hW.equation p ht htx hx 0 le_rfl
  have hBoundary (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 1 W (s,0) ∧ W (s,0) = 0 := by
    simpa only [stationWaveTime_zero] using hW.axis s hs 0 le_rfl
  have hComponent (L : ℂ →L[ℝ] ℝ) {A : ℝ × ℝ → ℝ}
      (hA : StationWaveAdvancedField a b V A (stationWaveLoad χ (L ∘ w)))
      (hPair : ∀ s ∈ Icc a l, L (q s) =
        ∫ x in (0:ℝ)..(b-a), W (s,x) * stationWaveLoad χ (L ∘ w) (s,x)) :
      -stationWaveAdvancedForm a b A W = L (∫ s in a..l, q s) := by
    obtain ⟨hf, _, hs⟩ := hχ.load (L.contDiff.comp hw)
      (fun s h => hAxis s (tsupport_comp_subset L.map_zero w h))
    have hSupport (p : ℝ × ℝ)
        (hp : p ∈ tsupport (stationWaveLoad χ (L ∘ w)) ∪ tsupport (0 : ℝ × ℝ → ℝ)) :
        a < p.1 ∧ p.1 < l ∧ 0 < p.2 ∧ p.1 + p.2 < b :=
      hs p (by simpa using hp)
    have hFlux := stationWaveMixedFlux (g := (0 : ℝ × ℝ → ℝ)) ha hl hA
      hEq hBoundary (hf.of_le (by simp)) contDiff_const hSupport
    rw [hFlux, ← L.intervalIntegral_comp_comm hInt, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le ha.le] at hs'
    simpa only [Pi.zero_apply, mul_zero, zero_sub, intervalIntegral.integral_neg, neg_neg] using
      (hPair s hs').symm
  have hPair (s : ℝ) (hs : s ∈ Icc a l) :=
    stationWaveProbePair ha hl hs hχ W w (hPath s hs) (hRep s)
  exact ⟨hComponent Complex.reCLM hY (fun s hs => (hPair s hs).1),
    hComponent Complex.imCLM hZ (fun s hs => (hPair s hs).2)⟩

end QG.Scalar.Measurements.Stations
