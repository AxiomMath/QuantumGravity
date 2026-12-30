import QG.Scalar.Fields.Newton.Angular.HighThinCenter
import QG.Scalar.Fields.Newton.Angular.HighPriceEdge
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalLift

/-! Thin directional derivatives of the physical edge under dilation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.CellRegion Geometry.Dirichlet
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private edgeTaper_measurable edgeTaper_zero edgePrimeTaper_measurable
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private opening_interval_lift_volume from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalLift
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem thin_edge_support_scale {s : ℝ} (hs : 0 < s)
    {A : Set Space3} (hA : MeasurableSet A) (hFin : volume A < ⊤)
    {v : Amp} (hv : X 2 v) (hSupport : ∀ k ∉ A, v k = 0) :
    let D := (fun k : Space3 => s • k) ⁻¹' A
    MeasurableSet D ∧ volume D < ⊤ ∧
      (∀ k ∉ D, dilatedEnergy s v k = 0) ∧
      Real.sqrt (volume.real D) * normAmp (dilatedEnergy s v) =
        s⁻¹ * (Real.sqrt (volume.real A) * normAmp v) := by
  intro D
  obtain ⟨hFinD, hVolume⟩ := opening_interval_lift_volume hs hA hFin
  refine ⟨hA.preimage (measurable_const_smul s), hFinD, ?_, ?_⟩
  · intro k hk
    have hk' : s • k ∉ A := hk
    funext i
    simp [dilatedEnergy, hSupport _ hk']
  · have hNorm : normAmp (dilatedEnergy s v) = Real.sqrt s * normAmp v := by
      rw [dilatedEnergy_eq_weighted hs, normAmp_real_smul _
        (dilate_valid hs (amplitude_norm_of_X hv).1),
        abs_of_nonneg (Real.sqrt_nonneg _), normAmp_dilate hs]
    have hScale : s ^ (-3 / 2 : ℝ) * Real.sqrt s = s⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs,
        show (-3 / 2 + 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    change Real.sqrt (volume.real D) = s ^ (-3 / 2 : ℝ) * Real.sqrt (volume.real A) at hVolume
    rw [hVolume, hNorm, ← hScale]
    ring

/-- A common radius works for all lower edges. For each fixed edge, the three
directional derivatives gain the square root of the Fourier support volume,
uniformly over dilations at least one. -/
theorem high_thin_edge (c : Constants) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b ℓ : ℝ}
        (hb : 0 < b) (hbj : b ≤ (j : ℝ) ^ 18) (hℓ : 1 ≤ ℓ),
        trialOrderedStageBeta a j ≤ r → ∀ {q : ℝ}, 1 ≤ q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {s : ℝ} (hs : 1 ≤ s) {y : Amp}, X 2 y →
            ‖newtonPhaseDilation (zero_lt_one.trans_le hs) (newtonPoint y)‖ ≤ r →
            ∀ {A : Set Space3} {v : Amp}, MeasurableSet A → volume A < ⊤ →
              X 2 v → (∀ k ∉ A, v k = 0) →
              let e := fun z => newtonPhysicalEdge c a hj hb hbj
                (zero_lt_one.trans_le hℓ) (newtonPhaseDilation (zero_lt_one.trans_le hs) z) q
              |fderiv ℝ (fun z => (e z).1) (newtonPoint y) (newtonPoint v)| ≤
                C * Real.sqrt (volume.real A) * normAmp v ∧
              |fderiv ℝ (fun z => (e z).2.1) (newtonPoint y) (newtonPoint v)| ≤
                C * Real.sqrt (volume.real A) * normAmp v ∧
              |fderiv ℝ (fun z => (e z).2.2) (newtonPoint y) (newtonPoint v)| ≤
                C * Real.sqrt (volume.real A) * normAmp v := by
  obtain ⟨rCenter, hrCenter, hCenter⟩ := high_thin_center c
  obtain ⟨rPrice, hrPrice, hPrice⟩ := high_price_edge c
  have hWeakPos : 0 < ‖weakHilbert‖ + 1 := by positivity
  let r := min rCenter (min rPrice (‖weakHilbert‖ + 1)⁻¹)
  have hrCenter' : r ≤ rCenter := min_le_left _ _
  have hrPrice' : r ≤ rPrice := (min_le_right _ _).trans (min_le_left _ _)
  have hrWeak : r ≤ (‖weakHilbert‖ + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, lt_min hrCenter (lt_min hrPrice (inv_pos.mpr hWeakPos)), ?_⟩
  intro a j hj b ℓ hb hbj hℓ hβ q hq
  let hℓ₀ := zero_lt_one.trans_le hℓ
  let Z := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ₀
  obtain ⟨K, hK, hThin⟩ := hCenter Z hℓ
    (edgeTaper_measurable c trialProfiles j)
    (fun k => trialThetaAtLowerEdge_range trialProfiles j q (omega c 1 k))
    (edgeTaper_zero c trialProfiles j hj hq)
    (edgePrimeTaper_measurable c j)
    (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
  obtain ⟨hMassPrice, hUnitPrice, hReservePrice⟩ := hPrice hj hb hbj hℓ (hβ.trans hrPrice') hq
  let C := K * max 1 b⁻¹
  have hMax : 1 ≤ max 1 b⁻¹ := le_max_left _ _
  refine ⟨C, mul_pos hK (zero_lt_one.trans_le hMax), ?_⟩
  intro s hs y hy hY A v hA hFin hv hSupport e
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let T := newtonPhaseDilation hs₀
  let Y := dilatedEnergy s y
  let V := dilatedEnergy s v
  let D := (fun k : Space3 => s • k) ⁻¹' A
  have hYX : X 2 Y := (dilatedEnergy_X_of_pos hs₀ hy).1
  have hVX : X 2 V := (dilatedEnergy_X_of_pos hs₀ hv).1
  have hYPoint : T (newtonPoint y) = newtonPoint Y := by
    rw [newton_point_eq hy, newtonPhaseDilation_apply hs₀ hy, ← newton_point_eq hYX]
  have hVPoint : T (newtonPoint v) = newtonPoint V := by
    rw [newton_point_eq hv, newtonPhaseDilation_apply hs₀ hv, ← newton_point_eq hVX]
  have hYSmall : ‖newtonPoint Y‖ ≤ r := hYPoint ▸ hY
  have hYWeak : weakNorm (newtonPoint Y) ≤ 1 := by
    calc
      _ ≤ ‖weakHilbert‖ * ‖newtonPoint Y‖ := weakHilbert.le_opNorm _
      _ ≤ (‖weakHilbert‖ + 1) * (‖weakHilbert‖ + 1)⁻¹ := by
        gcongr
        · exact le_add_of_nonneg_right zero_le_one
        · exact hYSmall.trans hrWeak
      _ = 1 := mul_inv_cancel₀ hWeakPos.ne'
  obtain ⟨hD, hFinD, hSupportD, hScale⟩ := thin_edge_support_scale hs₀ hA hFin hv hSupport
  have hβ₀ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
  obtain ⟨hMass, hGram⟩ := hThin (j ^ 4 - 2) hβ₀ (hβ.trans hrCenter') hYX
    (hYSmall.trans hrCenter') hYWeak hD hFinD hVX hSupportD
  let w (z : E) := newtonPhysicalEdge c a hj hb hbj hℓ₀ z q
  have hMassBound :
      |fderiv ℝ (fun z => (w z).1) (newtonPoint Y) (newtonPoint V)| ≤
        K * Real.sqrt (volume.real D) * normAmp V := by
    simpa only [w, newtonPhysicalEdge, dite_eq_left hq] using hMass
  have hUnitBound :
      |fderiv ℝ (fun z => (w z).2.1) (newtonPoint Y) (newtonPoint V)| ≤
        K * Real.sqrt (volume.real D) * normAmp V := by
    simpa only [w, newtonPhysicalEdge, dite_eq_left hq, mul_one] using
      hGram (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le)
  have hReserveBound :
      |fderiv ℝ (fun z => (w z).2.2) (newtonPoint Y) (newtonPoint V)| ≤
        K * b⁻¹ * Real.sqrt (volume.real D) * normAmp V := by
    have hMeas := (trialReserveWeight_measurable j b).comp
      (trialOmega_continuous (c := c)).measurable
    have hWeight (k : Space3) : |trialReserveWeight j b (omega c 1 k)| ≤ b⁻¹ := by
      have hk := trialReserveWeight_bound hj hb hbj (omega c 1 k)
      exact (abs_of_nonneg hk.1).trans_le hk.2
    simpa only [w, newtonPhysicalEdge, dite_eq_left hq] using hGram hMeas hWeight
  have hSupportScale : Real.sqrt (volume.real D) * normAmp V ≤
      Real.sqrt (volume.real A) * normAmp v := by
    rw [hScale]
    exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (inv_le_one_of_one_le₀ hs)
  have lift_bound {f : E → ℝ} (hf : NewtonKernelPair f) {P : ℝ} (hP : 0 ≤ P)
      (hPC : P ≤ C)
      (hBound : |fderiv ℝ f (newtonPoint Y) (newtonPoint V)| ≤
        P * Real.sqrt (volume.real D) * normAmp V) :
      |fderiv ℝ (f ∘ T) (newtonPoint y) (newtonPoint v)| ≤
        C * Real.sqrt (volume.real A) * normAmp v := by
    rw [fderiv_comp _ (hf (T (newtonPoint y))).differentiableAt T.differentiableAt,
      T.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply, hYPoint, hVPoint]
    calc
      _ ≤ P * Real.sqrt (volume.real D) * normAmp V := hBound
      _ ≤ P * (Real.sqrt (volume.real A) * normAmp v) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hSupportScale hP
      _ ≤ _ := by
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_right hPC (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hKC : K ≤ C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hMax hK.le
  have hReserveC : K * b⁻¹ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le
  exact ⟨lift_bound hMassPrice.1 hK.le hKC hMassBound,
    lift_bound hUnitPrice.1 hK.le hKC hUnitBound,
    lift_bound hReservePrice.1 (mul_nonneg hK.le (inv_nonneg.mpr hb.le)) hReserveC hReserveBound⟩

end QG.Scalar.Fields
