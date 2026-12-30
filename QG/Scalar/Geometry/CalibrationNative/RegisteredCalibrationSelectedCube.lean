import QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCubeColumns
import QG.Scalar.Geometry.CalibrationNative.CalibrationNativeRecentering
import QG.Scalar.Integration.Calibration.CalibrationSelectedCenterWeights

/-! Uniform native cube graphs on the registered Gaussian and fresh word. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian QG.Scalar.Fields
open private calibrationReferenceLabel calibrationMoveLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private calibrationComovingMovedLabel calibrationMovedLabel_eq_comovingDilation
  from QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationNativeReplacement
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private continuation_compact_scaleLabelNorm
  from QG.Scalar.Integration.Calibration.RegisteredSelectedGraphs
open private registeredSelectedBranches from QG.Scalar.Integration.Calibration.RegisteredCompactCalibration
open private registeredSelectedScaleGen registeredSelectedScaleSmooth
  from QG.Scalar.Integration.Calibration.RegisteredSelectedReceiver

open private calibrationNormalizedKickLabel_scalar from QG.Scalar.Integration.Calibration.CalibrationSelectedCenterWeights
open private calibrationEnergyWeight_budget from QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCutCenter

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  {family : FactorFamily (elementaryBoundary c)}
  {p : CutPlan family.finalLaws P m} {q : CutPlan family.stopLaws P k}
  {o s : OperatingData completedHilbert} {J : ℝ} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field family.finalLaws p o) (registeredFactors family p o) J barrier)
  (reg : ∀ (i : Bool) (a : ℝ) (n : ℕ), ∀ j : Fin (Geometry.prior.count n),
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Geometry.prior.e j))) ∧
    SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
      (Complex.I • Geometry.prior.e j))))
  (h : RegisteredPair family p q o s)

local notation "T₀" => RegisteredPair.selectedReceiverControls B reg h
local notation "s₀" => RegisteredPair.selectedReceiverRecentering B reg h
local notation "x₀" => finalCut family p o

private theorem registeredNormalizedKick_eq (i : Bool) (a : ℝ) (n : ℕ) {R : ℝ} (hR : 0 < R)
    (moved : Bool) : calibrationNormalizedKickLabel (T₀ i a n) R moved =
      c.length⁻¹ • (if moved then calibrationComovingMovedLabel (T₀ i a n) R
        else toAmp units ((B.pair.ref i).evolution.y a)) := by
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have he : R / length c R = c.length⁻¹ := by unfold length; field_simp
  have he' : R⁻¹ / length c R = c.length⁻¹ * R⁻¹ ^ 2 := by unfold length; field_simp
  cases moved <;> simp only [calibrationNormalizedKickLabel, calibrationComovingMovedLabel, Bool.false_eq_true,
    ite_false, ite_true, he, he', smul_add, smul_smul, mul_assoc]

private theorem registeredCubeNormalizedLabels (i : Bool) (a : ℝ) (n : ℕ) {R : ℝ} (hR : 0 < R)
    (j : ℕ) {U : ℝ}
    (hData : let f := toAmp units ((B.pair.ref i).evolution.y a)
      let g := calibrationComovingMovedLabel (T₀ i a n) R
      Amplitude f ∧ Amplitude g ∧ Amplitude (weightAmp (labelWeight j) f) ∧
      Amplitude (weightAmp (labelWeight j) g) ∧
      normAmp (weightAmp (labelWeight j) f) + normAmp (weightAmp (labelWeight j) g) ≤ U) :
    ∀ b, let f := calibrationNormalizedKickLabel (T₀ i a n) R b
      Amplitude f ∧ Amplitude (weightAmp (labelWeight j) f) ∧
        normAmp (weightAmp (labelWeight j) f) ≤ c.length⁻¹ * U := by
  have hℓ : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  intro b f
  dsimp only [f]
  rw [registeredNormalizedKick_eq B reg h i a n hR]
  let g := if b then calibrationComovingMovedLabel (T₀ i a n) R
    else toAmp units ((B.pair.ref i).evolution.y a)
  have hG : Amplitude g ∧ Amplitude (weightAmp (labelWeight j) g) ∧
      normAmp (weightAmp (labelWeight j) g) ≤ U := by
    cases b
    · exact ⟨hData.1, hData.2.2.1,
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hData.2.2.2.2⟩
    · exact ⟨hData.2.1, hData.2.2.2.1,
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hData.2.2.2.2⟩
  change Amplitude (((c.length⁻¹ : ℝ) : ℂ) • g) ∧
    Amplitude (weightAmp (labelWeight j) (((c.length⁻¹ : ℝ) : ℂ) • g)) ∧
      normAmp (weightAmp (labelWeight j) (((c.length⁻¹ : ℝ) : ℂ) • g)) ≤ c.length⁻¹ * U
  rw [weighted_amp_smul, normAmp_smul_eq hG.2.1, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
  exact ⟨amplitude_smul _ hG.1, amplitude_smul _ hG.2.1,
    mul_le_mul_of_nonneg_left hG.2.2 (inv_nonneg.mpr hℓ.le)⟩

/-- The actual carrier is chosen before the radius. The centered native power acts on the
literal truncated moved and fresh preparations and is uniform on the two compact original
date sets at the fixed prior stage. -/
theorem RegisteredPair.selectedReceiverNativeCenteredPowers
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n l : ℕ) :
    ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      ∃ C > (0 : ℝ), ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
        let L := length c R
        let T := T₀ i a n
        let s := s₀ i a n R
        let ρ := installCarrierDensity (x₀).F (carrier T.diff) (κ i a) L
        let f := calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a)
        let bₘ := selectedReceiverCenterEnergy (lateShear c) L
          (calibrationNativeTruncatedLabel L (f + calibrationMoveLabel T R))
        let b𝒻 := selectedReceiverCenterEnergy (lateShear c) L (calibrationNativeTruncatedLabel L f)
        SameState (calibrationUnloaded T R s) ρ ∧
        ∃ zₘ : Idle (x₀).H ℕ, ∃ z𝒻 : (x₀).H.E,
          (∀ j, Graph ((x₀).F.energy.mult fun e => ((e - L * bₘ : ℝ) : ℂ)^l)
            (calibrationNativeTruncatedMoved T (lateShear c) completedSectors whiteBasis R s (ρ.vec j)) (zₘ j)) ∧
          Graph ((x₀).F.energy.mult fun e => ((e - L * b𝒻 : ℝ) : ℂ)^l)
            (calibrationNativeTruncatedFresh (lateShear c) completedSectors whiteBasis R
              ((B.pair.ref i).evolution.y a) (x₀).F.o) z𝒻 ∧
          ‖zₘ‖ + ‖z𝒻‖ ≤ C * L^(((l : ℝ)+1)/20) := by
  let A i := (B.pair.ref i).evolution
  let D i a := registeredNativeSelectedDifference B reg i a n
  let iso (i : Bool) (a : ℝ) (hz : normAmp ((A i).y a) = 0) :=
    (continuation_calibration_nonblank (A i) a hz).elim
      (C := ∀ f, Amplitude f → normAmp (((A i).tangent a Geometry.prior.date).direct f) = normAmp f)
  have hInverse (l : ℕ) : ∃ M ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ j : Fin (Geometry.prior.count n),
      xNorm l (toEnergy units (((A i).tangent a Geometry.prior.date).inverse (Geometry.prior.e j))) ≤ M ∧
      xNorm l (toEnergy units (((A i).tangent a Geometry.prior.date).inverse (Complex.I • Geometry.prior.e j))) ≤ M := by
    choose M hM X hX hPrice using fun i => (Dirichlet.compact_inverse_prior (A i) prior n (hK i)).2 l
    refine ⟨max (M false) (M true), (hM false).trans (le_max_left _ _), ?_⟩
    intro i a ha j
    have hb : M i ≤ max (M false) (M true) := by cases i <;> simp
    exact ⟨(hPrice i a ha j).1.1.trans hb, (hPrice i a ha j).1.2.trans hb⟩
  obtain ⟨U₆, hU₆, hInv₆⟩ := hInverse 6
  obtain ⟨κ, hκ, hGraph⟩ := RegisteredPair.selectedReceiverControlledGraphs B reg h K hK n
    hU₆ hInv₆ (fun l => hInverse (2*l+1))
  let I : Unitary (x₀).H (x₀).H := LinearIsometryEquiv.refl ℂ (x₀).H.E
  have hI : GraphControl (x₀).F.energy I := by
    intro t ht
    exact ⟨t, 1, ht, zero_lt_one, fun v => ⟨(x₀).F.energy.power t v, ⟨v.prop, rfl⟩, by rw [one_mul]⟩⟩
  obtain ⟨_, _, _, hSame⟩ := hGraph I hI
  obtain ⟨M, hM, hInv⟩ := hInverse (2*l+1)
  choose Q hQ hPrice using fun i => nativeCalibration_covarianceRayOccupation_uniform (A i) (K i) (hK i)
    n l c.quantum.le (iso i) (fun a _ => reg i a n) (fun a ha _ j => hInv i a ha j)
  let Q₀ := max (Q false) (Q true)
  have hQ₀ : 0 ≤ Q₀ := (hQ false).trans (le_max_left _ _)
  let T i a := T₀ i a n
  have hDiff i a : (T i a).diff = D i a := (RegisteredPair.selectedReceiverControls_spec B reg h i a n).1
  have hOcc : GaussianWeightedOccupationBound (x₀).F (fun i a => (T i a).diff) K l Q₀ := by
    refine gaussianWeightedOccupationBound_of_rayTrace (x₀).F _ K l ?_ ?_
    · intro i a ha
      rw [hDiff]
      have hQ' : Q i ≤ Q₀ := by cases i <;> simp [Q₀]
      exact (hPrice i a ha).trans (ENNReal.ofReal_le_ofReal hQ')
    · intro i a ha κ hκ
      exact carrierGaussian_weightedOccupation_le_rayTrace completedSectors c.quantum (T i a).diff κ hκ l
  obtain ⟨N, hN, hPower⟩ := nativePair_powerColumns_of_weightedOccupation B.pair prior K hK n l
    (fun i a => (T i a).diff) (x₀).F c.quantum hQ₀ hOcc
  choose V hV hVprice using fun i => calibrationNativeRecentering_compact x₀ (A i) (hK i) n (l+2)
    (iso i) (fun a _ => reg i a n)
  let V₀ := max (V false) (V true)
  have hV₀ : 0 ≤ V₀ := (hV false).trans (le_max_left _ _)
  choose G hG hGprice using fun (i : Bool) (j : ℕ) =>
    RegisteredPair.selectedReceiverComovingLabels B reg h i n (hK i) j
  let G₀ i := max (G i (l+1)) (G i (2*(l+1)+1))
  let U := c.length⁻¹ * max (G₀ false) (G₀ true)
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hU : 0 ≤ U := by
    apply mul_nonneg (inv_nonneg.mpr hc.le)
    exact ((hG false (l+1)).trans (le_max_left _ _)).trans (le_max_left _ _)
  obtain ⟨C, hC, hCentered⟩ := calibrationNativeCenteredPower_carrierColumns (x := x₀) (lateShear c)
    completedSectors whiteBasis rfl l hU hV₀ hN
  refine ⟨κ, C, hC, ?_⟩
  intro i a ha R hR hL L T s ρ f bₘ b𝒻
  have hR₀ := zero_lt_one.trans_le hR
  have hL₀ := zero_lt_one.trans_le hL
  have hs : recentered (D i a) x₀ R s :=
    RegisteredPair.pairedGaussianRecentering_spec B h (registeredNativeSelectedDifference B reg)
      (registeredSelectedBranches B) (fun i a _ => registeredSelectedScaleDirection B i a)
      (registeredSelectedScaleGen B) (registeredSelectedScaleSmooth B) hR₀ i a n
  have hsW j := selectedCut_recentered_comovingWeighted (D i a) hL₀ hs j
  have hsV : normAmp (weightAmp (labelWeight (l+2)) s) ≤ V₀ := by
    have hVi : V i ≤ V₀ := by cases i <;> simp [V₀]
    exact (hVprice i a ha hL hs).2.trans hVi
  obtain ⟨y, hy, hyN, _⟩ := hPower i a ha (κ i a) (hκ i a) (L := 1) le_rfl
  have hy₁ j : Graph ((completedSectors.fock c.hbar).energy.power l) (κ i a |>.vec j : (x₀).H.E) (y j) := by
    have hg := hy j
    change Graph ((completedSectors.fock c.hbar).energy.power l)
      (completedSectors.scaling 1 (κ i a |>.vec j : (x₀).H.E)) (y j) at hg
    have hEq : completedSectors.scaling 1 (κ i a |>.vec j : (x₀).H.E) =
        (κ i a |>.vec j : (x₀).H.E) := by
      exact completedSectors.scaling_one _
    exact hEq ▸ hg
  let F b := calibrationNormalizedKickLabel T R b
  have hF (j : ℕ) (b : Bool) := registeredCubeNormalizedLabels B reg h i a n hR₀ j (hGprice i j a ha hR) b
  have hGb : G₀ i ≤ max (G₀ false) (G₀ true) := by cases i <;> simp
  have hF₄ (b : Bool) : normAmp (weightAmp (labelWeight (l+1)) (F b)) ≤ U :=
    (hF (l+1) b).2.2.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _ : G i (l+1) ≤ G₀ i).trans hGb)
      (inv_nonneg.mpr hc.le))
  have hF₉ (b : Bool) : normAmp (weightAmp (labelWeight (2*(l+1)+1)) (F b)) ≤ U :=
    (hF (2*(l+1)+1) b).2.2.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _ : G i (2*(l+1)+1) ≤ G₀ i).trans hGb)
      (inv_nonneg.mpr hc.le))
  have hFeqₘ : dilate L (L • F true) = f + calibrationMoveLabel T R :=
    calibrationNormalizedKickLabel_dilated T hL₀ true
  have hFeq𝒻 : dilate L (L • F false) = f := calibrationNormalizedKickLabel_dilated T hL₀ false
  have hLabels : ∀ z ∈ ({F true,F false} : Set Amp), Amplitude z ∧
      (∀ j, Amplitude (weightAmp (labelWeight j) z)) ∧
      normAmp (weightAmp (labelWeight (l+1)) z) ≤ U ∧ normAmp (weightAmp (labelWeight (2*(l+1)+1)) z) ≤ U := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨(hF 0 true).1, fun j => (hF j true).2.1, hF₄ true, hF₉ true⟩
    · exact ⟨(hF 0 false).1, fun j => (hF j false).2.1, hF₄ false, hF₉ false⟩
  obtain ⟨zₘ, z𝒻, hzₘ, hz𝒻, hNorm⟩ := hCentered T.diff (κ i a) (hκ i a) ⟨y, hy₁, hyN⟩ hL
    hLabels hs.1 hsW hsV
  rw [hFeqₘ] at hzₘ
  rw [hFeq𝒻] at hz𝒻
  refine ⟨(hSame i a ha hR hL).1, zₘ, z𝒻, hzₘ, hz𝒻, hNorm⟩

/-- The actual carrier is chosen before the radius. The centered native cube acts on the
literal truncated moved and fresh preparations and is uniform on the two compact original
date sets at the fixed prior stage. -/
theorem RegisteredPair.selectedReceiverNativeCubes
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ) :
    ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      ∃ C > (0 : ℝ), ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
        let L := length c R
        let T := T₀ i a n
        let s := s₀ i a n R
        let ρ := installCarrierDensity (x₀).F (carrier T.diff) (κ i a) L
        let f := calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a)
        let bₘ := selectedReceiverCenterEnergy (lateShear c) L
          (calibrationNativeTruncatedLabel L (f + calibrationMoveLabel T R))
        let b𝒻 := selectedReceiverCenterEnergy (lateShear c) L (calibrationNativeTruncatedLabel L f)
        SameState (calibrationUnloaded T R s) ρ ∧
        ∃ zₘ : Idle (x₀).H ℕ, ∃ z𝒻 : (x₀).H.E,
          (∀ j, Graph ((x₀).F.energy.mult fun e => ((e - L * bₘ : ℝ) : ℂ)^3)
            (calibrationNativeTruncatedMoved T (lateShear c) completedSectors whiteBasis R s (ρ.vec j)) (zₘ j)) ∧
          Graph ((x₀).F.energy.mult fun e => ((e - L * b𝒻 : ℝ) : ℂ)^3)
            (calibrationNativeTruncatedFresh (lateShear c) completedSectors whiteBasis R
              ((B.pair.ref i).evolution.y a) (x₀).F.o) z𝒻 ∧
          ‖zₘ‖ + ‖z𝒻‖ ≤ C * L^(39/20 : ℝ) := by
  obtain ⟨κ,C,hC,hPower⟩ := RegisteredPair.selectedReceiverNativeCenteredPowers B reg h K hK n 3
  refine ⟨κ,C,hC,?_⟩
  intro i a ha R hR hL L T s ρ f bₘ b𝒻
  obtain ⟨hSame,zₘ,z𝒻,hzₘ,hz𝒻,hBound⟩ := hPower i a ha hR hL
  have hExponent : ((3 : ℝ)+1)/20 ≤ 39/20 := by norm_num
  exact ⟨hSame,zₘ,z𝒻,hzₘ,hz𝒻,hBound.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExponent) hC.le)⟩

/-- One positive floor for the exact moved and fresh normalized centers on
the original two compact date sets, uniformly for sufficiently large radii. -/
theorem RegisteredPair.selectedReceiverNativeCenters
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ) :
    ∃ b > (0 : ℝ), ∀ᶠ R in atTop, ∀ i a, a ∈ K i →
      let L := length c R
      let T := T₀ i a n
      let f := calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a)
      b ≤ selectedReceiverCenterEnergy (lateShear c) L (calibrationNativeTruncatedLabel L f) ∧
      b ≤ selectedReceiverCenterEnergy (lateShear c) L
        (calibrationNativeTruncatedLabel L (f + calibrationMoveLabel T R)) := by
  let A i := (B.pair.ref i).evolution
  let T i a := T₀ i a n
  let F i a := toAmp units ((A i).y a)
  let vel i a := registeredSelectedScaleDirection B i a
  let μ i a := multiplier (T i a).diff (T i a).mass
  have hℓ : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  choose η hη hEnergy using fun i => calibrationCanonical_energyFloor c (A i) (hK i)
  choose U hU hMacro using fun i => continuation_compact_macroLabelNorm (A i) (hK i) 2
  choose X hX hEnergyVel using fun i => (registeredSelectedScaleDirection_spec B i).2 (K i) (hK i) 1
  choose V hV hVel using fun i => continuation_compact_scaleLabelNorm (A i) (hK i) (vel i)
    (fun a => registeredSelectedScaleGen B i a n) (fun a => registeredSelectedScaleSmooth B i a n)
    1 (hX i) (hEnergyVel i)
  choose X₆ hX₆ Y₆ hY₆ hInv using fun i => (Dirichlet.compact_inverse_prior (A i) prior n (hK i)).2 6
  choose E hE C hC D hD hPrice using fun i =>
    RegisteredPair.selectedReceiverCovariancePrice B reg h i n (hK i) (hX₆ i)
      (fun a ha j => (hInv i a ha j).1)
  let Q i := (prior.count n : ℝ) * (1 + (2 + (prior.count n : ℝ) * (E i)^2) * X₆ i)^2
  let W i := C i * Q i / 2
  have hW (i : Bool) : 0 ≤ W i := by dsimp only [W, Q]; positivity [hC i]
  let U₀ := c.length⁻¹ * max (U false) (U true)
  let V₀ := c.length * (max (W false * V false) (W true * V true))
  let η₀ := c.length⁻¹ * min (η false) (η true)
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; positivity [hℓ, lt_min (hη false) (hη true)]
  let ι := {d : Bool × ℝ // d.2 ∈ K d.1} × Bool
  let f (j : ι) := c.length⁻¹ • F j.1.val.1 j.1.val.2
  let v (j : ι) (L : ℝ) : Amp := if j.2 then
    (c.length * L⁻¹^2) • (μ j.1.val.1 j.1.val.2 • vel j.1.val.1 j.1.val.2) else 0
  have hf₀ (i : Bool) (a : ℝ) : Amplitude (F i a) := ((A i).lift a).2.2.1
  have hf₁ (i : Bool) (a : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (F i a)) :=
    continuation_macro_labelWeight (A i) a m
  have hf (j : ι) : Amplitude (f j) := line_valid (hf₀ _ _) _
  have hfW (j : ι) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (f j)) := by
    change Amplitude (weightAmp _ (((c.length⁻¹ : ℝ) : ℂ) • F j.1.val.1 j.1.val.2))
    rw [weighted_amp_smul]
    exact amplitude_smul _ (hf₁ _ _ _)
  have hfN (j : ι) : normAmp (weightAmp (labelWeight 2) (f j)) ≤ U₀ := by
    obtain ⟨⟨⟨i,a⟩, ha⟩, _⟩ := j
    change normAmp (weightAmp _ (((c.length⁻¹ : ℝ) : ℂ) • F i a)) ≤ _
    rw [weighted_amp_smul, normAmp_smul_eq (hf₁ _ _ _), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
    have hUi : U i ≤ max (U false) (U true) := by cases i <;> simp
    exact mul_le_mul_of_nonneg_left ((hMacro i a ha).trans hUi) (inv_nonneg.mpr hℓ.le)
  have hfFloor (j : ι) : η₀ ≤ normAmp (toEnergy c (f j)) := by
    obtain ⟨⟨⟨i,a⟩, ha⟩, _⟩ := j
    have he : toEnergy c (c.length⁻¹ • F i a) = ((c.length⁻¹ : ℝ) : ℂ) • toEnergy c (F i a) := by
      change weightAmp _ ( ((c.length⁻¹ : ℝ) : ℂ) • F i a) = _
      exact weighted_amp_smul _ _ _
    change _ ≤ normAmp (toEnergy c (c.length⁻¹ • F i a))
    rw [he, normAmp_smul_eq (calibrationEnergyWeight_budget c (hf₀ i a) (hf₁ i a 1)).1,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
    have hηi : min (η false) (η true) ≤ η i := by cases i <;> simp
    exact mul_le_mul_of_nonneg_left (hηi.trans (hEnergy i a ha)) (inv_nonneg.mpr hℓ.le)
  have hVelA (i : Bool) (a : ℝ) : Amplitude (vel i a) := (registeredSelectedScaleGen B i a n).1
  have hVelW (i : Bool) (a : ℝ) : Amplitude (weightAmp (labelWeight 1) (vel i a)) :=
    continuation_scale_labelWeight (A i) a (registeredSelectedScaleGen B i a n)
      (registeredSelectedScaleSmooth B i a n) 1
  have hvB (j : ι) (L : ℝ) : Amplitude (v j L) ∧ Amplitude (weightAmp (labelWeight 1) (v j L)) ∧
      normAmp (weightAmp (labelWeight 1) (v j L)) ≤ V₀ * L⁻¹^2 := by
    obtain ⟨⟨⟨i,a⟩, ha⟩, b⟩ := j
    cases b
    · have hV₀ : 0 ≤ V₀ := mul_nonneg hℓ.le ((mul_nonneg (hW false) (hV false)).trans (le_max_left _ _))
      have hw₀ : weightAmp (labelWeight 1) (0 : Amp) = 0 := by
        funext k i
        simp [weightAmp]
      change Amplitude 0 ∧ Amplitude (weightAmp (labelWeight 1) 0) ∧
        normAmp (weightAmp (labelWeight 1) 0) ≤ V₀ * L⁻¹^2
      rw [hw₀, normAmp_zero]
      exact ⟨zero_amplitude, zero_amplitude, mul_nonneg hV₀ (sq_nonneg L⁻¹)⟩
    · let β := c.length * L⁻¹^2
      have hβ : 0 ≤ β := by dsimp only [β]; positivity
      change Amplitude (β • (μ i a • vel i a)) ∧ Amplitude (weightAmp _ (β • (μ i a • vel i a))) ∧ _
      refine ⟨line_valid (line_valid (hVelA i a) _) _, ?_, ?_⟩
      · change Amplitude (weightAmp _ ((β : ℂ) • ( (μ i a : ℂ) • vel i a)))
        rw [weighted_amp_smul, weighted_amp_smul]
        exact amplitude_smul _ (amplitude_smul _ (hVelW i a))
      · change normAmp (weightAmp _ ((β : ℂ) • ((μ i a : ℂ) • vel i a))) ≤ _
        rw [weighted_amp_smul, weighted_amp_smul, normAmp_smul_eq (amplitude_smul _ (hVelW i a)),
          normAmp_smul_eq (hVelW i a), Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hβ, Real.norm_eq_abs]
        have hμ : |μ i a| ≤ W i := (hPrice i a ha).1
        have hv : W i * V i ≤ max (W false * V false) (W true * V true) := by cases i <;> simp
        refine (mul_le_mul_of_nonneg_left
          ((mul_le_mul hμ (hVel i a ha) (Real.sqrt_nonneg _) (hW i)).trans hv) hβ).trans_eq ?_
        dsimp only [β, V₀]
        ring
  have hvId (i : Bool) (a : ℝ) (ha : a ∈ K i) (b : Bool) {R : ℝ} (hR : 0 < R) :
      f (⟨⟨(i,a),ha⟩,b⟩ : ι) + v (⟨⟨(i,a),ha⟩,b⟩ : ι) (length c R) =
        calibrationNormalizedKickLabel (T i a) R b := by
    have hα : R / length c R = c.length⁻¹ := by unfold length; field_simp
    have hβ : c.length * (length c R)⁻¹^2 = R⁻¹ / length c R := by unfold length; field_simp
    have he : (T i a).velocity = vel i a := (RegisteredPair.selectedReceiverControls_spec B reg h i a n).2.2.1
    cases b <;> simp only [f, v, calibrationNormalizedKickLabel, Bool.false_eq_true,
      ite_false, ite_true, hα, hβ, he, μ, F, A, add_zero]
  have hs (j : ι) (L : ℝ) (hL : 1 ≤ L) : ScalarOnly (f j + v j L) := by
    obtain ⟨⟨⟨i,a⟩, ha⟩, b⟩ := j
    let R := L / c.length
    have hR : 0 < R := div_pos (zero_lt_one.trans_le hL) hℓ
    have he : length c R = L := by unfold length; exact div_mul_cancel₀ L hℓ.ne'
    rw [← he, hvId i a ha b hR]
    have hScale : scaleGen (toAmp units ((A i).y a)) (T i a).velocity := by
      rw [(RegisteredPair.selectedReceiverControls_spec B reg h i a n).2.2.1]
      exact registeredSelectedScaleGen B i a n
    exact calibrationNormalizedKickLabel_scalar (T i a) hScale R b
  obtain ⟨b, hb, hCenter⟩ := calibrationNativeCutCenter_uniformFloor (lateShear c) f v hη₀
    hf (fun j => hfW j 1) (fun j => hfW j 2) hfN hfFloor
    (fun j L _ => (hvB j L).1) (fun j L _ => (hvB j L).2.1) (fun j L _ => (hvB j L).2.2) hs
  refine ⟨b, hb, ?_⟩
  have hLength : Tendsto (length c) atTop atTop := by unfold length; exact tendsto_id.atTop_mul_const hℓ
  filter_upwards [hLength.eventually hCenter, eventually_gt_atTop (0 : ℝ)] with R hCen hR i a ha L T f₀
  have hL : 0 < L := mul_pos hR hℓ
  have hCase (moved : Bool) := hCen (⟨⟨(i,a),ha⟩, moved⟩ : ι)
  have hf := hCase false
  have hm := hCase true
  rw [hvId i a ha false hR, calibrationNormalizedKickLabel_dilated T hL false] at hf
  rw [hvId i a ha true hR, calibrationNormalizedKickLabel_dilated T hL true] at hm
  exact ⟨hf, hm⟩

end QG.Scalar.Geometry
