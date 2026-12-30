import QG.Scalar.Geometry.CalibrationNative.GuardedCompressionGraph
import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationSelectedCube
import QG.Scalar.Integration.Calibration.RegisteredPrincipalCharge

/-! Shifted powers on the original words, with the Gaussian chosen before the radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian QG.Scalar.Fields
open private calibrationReferenceLabel calibrationMoveLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private registeredSelectedBranches from QG.Scalar.Integration.Calibration.RegisteredCompactCalibration
open private registeredSelectedScaleGen registeredSelectedScaleSmooth
  from QG.Scalar.Integration.Calibration.RegisteredSelectedReceiver

open private calibrationNormalizedKickLabel_scalar from QG.Scalar.Integration.Calibration.CalibrationSelectedCenterWeights
open private registeredCubeNormalizedLabels
  from QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationSelectedCube
open private columns_of_bound from QG.Scalar.Geometry.Normalization.CalibrationSignedWaitInputs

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

private theorem physical_dilated_label_budget (l : ℕ) {L : ℝ} (hL : 1 ≤ L)
    {f : Amp} (hf : Amplitude f) (hfW : Amplitude (weightAmp (labelWeight l) f)) :
    let g := dilate L (L • f)
    Amplitude g ∧ Amplitude (weightAmp (labelWeight l) g) ∧
      normAmp (weightAmp (labelWeight l) g) ≤ L^2 * normAmp (weightAmp (labelWeight l) f) := by
  intro g
  have hLp := zero_lt_one.trans_le hL
  have hfLW : Amplitude (weightAmp (labelWeight l) ((L : ℂ) • f)) := by
    rw [weighted_amp_smul]
    exact amplitude_smul _ hfW
  refine ⟨dilate_valid hLp (amplitude_smul (L : ℂ) hf),
    labelWeight_dilate_valid l hLp (amplitude_smul (L : ℂ) hf) hfLW, ?_⟩
  have hPow : L ^ (3/4 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4 : ℝ) ≤ 1)
  calc
    _ ≤ L ^ (3/4 : ℝ) * normAmp (weightAmp (labelWeight l) ((L : ℂ) • f)) :=
      dilate_labelWeightedNorm_le l hL (amplitude_smul (L : ℂ) hf) hfLW
    _ = L ^ (3/4 : ℝ) * (L * normAmp (weightAmp (labelWeight l) f)) := by
      rw [weighted_amp_smul, normAmp_smul_eq hfW, Complex.norm_real, Real.norm_of_nonneg hLp.le]
    _ ≤ L * (L * normAmp (weightAmp (labelWeight l) f)) :=
      mul_le_mul_of_nonneg_right hPow (mul_nonneg hLp.le (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- The exact unloaded Gaussian and vacuum words admit shifted free-energy
graphs at any prescribed integer order. The moved norm is the square sum
of the graph values on the installed columns. -/
theorem RegisteredPair.selectedReceiverFreePower
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n l : ℕ) :
    ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      ∃ C > (0 : ℝ), ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
        let L := length c R
        let T := T₀ i a n
        let s := s₀ i a n R
        let ρ := installCarrierDensity (x₀).F (carrier T.diff) (κ i a) L
        let U := calibrationMovedInput T (lateShear c) completedSectors whiteBasis R s
        let V := calibrationFreshInput (lateShear c) completedSectors whiteBasis R
          ((B.pair.ref i).evolution.y a)
        SameState (calibrationUnloaded T R s) ρ ∧
        ∃ zₘ : Idle (x₀).H ℕ, ∃ z𝒻 : (x₀).H.E,
          (∀ j, Graph ((x₀).F.energy.power l) (U (ρ.vec j)) (zₘ j)) ∧
          Graph ((x₀).F.energy.power l) (V (x₀).F.o) z𝒻 ∧
          ‖zₘ‖ + ‖z𝒻‖ ≤ C * L^(14*l) := by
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
  choose V hV hVprice using fun i => nativeRecentering_weighted_uniform x₀ (A i) n
    (K i) (hK i) (l+2) (iso i) (fun a _ => reg i a n)
  let V₀ := max (V false) (V true)
  have hV₀ : 0 ≤ V₀ := (hV false).trans (le_max_left _ _)
  choose G hG hGprice using fun (i : Bool) =>
    RegisteredPair.selectedReceiverComovingLabels B reg h i n (hK i) (l+2)
  let U := c.length⁻¹ * max (G false) (G true)
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hU : 0 ≤ U := mul_nonneg (inv_nonneg.mpr hc.le) ((hG false).trans (le_max_left _ _))
  obtain ⟨D₀, hD₀, hOrdinary⟩ := ordinaryDisplacement_powerPolynomial c.quantum completedSectors l
  obtain ⟨W, hW, hWeyl⟩ := cutWeyl_powerPolynomial (lateShear c) completedSectors whiteBasis l
  let O := (1 + D₀ * V₀ + c.hbar * V₀^2)^l
  let C := W * (1 + U)^(7*l)
  have hHbar : 0 ≤ c.hbar := c.quantum.le
  have hO : 0 ≤ O := by dsimp [O]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨κ, 1 + C * (O*N + 1), by positivity, ?_⟩
  intro i a ha R hR hL L T s ρ M F
  have hR₀ := zero_lt_one.trans_le hR
  have hL₀ := zero_lt_one.trans_le hL
  have hs : recentered (D i a) x₀ R s :=
    RegisteredPair.pairedGaussianRecentering_spec B h (registeredNativeSelectedDifference B reg)
      (registeredSelectedBranches B) (fun i a _ => registeredSelectedScaleDirection B i a)
      (registeredSelectedScaleGen B) (registeredSelectedScaleSmooth B) hR₀ i a n
  let r := dilate L s
  have hr : Amplitude r := dilate_valid hL₀ hs.1
  have hrW : Amplitude (weightAmp (labelWeight (l+2)) r) :=
    recentered_weighted (D i a) hL₀ hs (l+2)
  have hrN : normAmp (weightAmp (labelWeight (l+2)) r) ≤ V₀ := by
    have hMax : V i ≤ V₀ := by cases i <;> simp [V₀]
    exact (hVprice i a ha R hR₀ s hs).trans hMax
  let f b := calibrationNormalizedKickLabel T R b
  let g b := dilate L (L • f b)
  have hGN : ∀ b, Amplitude (g b) ∧ Amplitude (weightAmp (labelWeight (l+2)) (g b)) ∧
      normAmp (weightAmp (labelWeight (l+2)) (g b)) ≤ L^2 * U := by
    intro b
    obtain ⟨hf, hfW, hfN⟩ := registeredCubeNormalizedLabels B reg h i a n hR₀ (l+2)
      (hGprice i a ha hR) b
    obtain ⟨hg, hgW, hgN⟩ := physical_dilated_label_budget (l+2) hL hf hfW
    have hMax : G i ≤ max (G false) (G true) := by cases i <;> simp
    refine ⟨hg, hgW, hgN.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hfN.trans
      (mul_le_mul_of_nonneg_left hMax (inv_nonneg.mpr hc.le))) (sq_nonneg L)
  let Lp := L^(14*l)
  have hLp : 0 ≤ Lp := pow_nonneg hL₀.le _
  have hCut (b : Bool) {v w : (x₀).H.E} (hw : Graph ((x₀).F.energy.power l) v w) :
      ∃ z, Graph ((x₀).F.energy.power l)
        ((lateShear c).W completedSectors whiteBasis (g b) v) z ∧
        ‖z‖ ≤ C * Lp * ‖w‖ := by
    obtain ⟨z, hz, hzN⟩ := hWeyl (hGN b).1 (hGN b).2.1 hw
    refine ⟨z, hz, hzN.trans ?_⟩
    have hPrice : 1 + normAmp (weightAmp (labelWeight (l+2)) (g b)) ≤ (1+U) * L^2 := by
      rw [add_mul, one_mul, mul_comm U]
      exact add_le_add (one_le_pow₀ hL) (hGN b).2.2
    calc
      _ ≤ W * ((1+U) * L^2)^(7*l) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hPrice _) hW)
          (norm_nonneg w)
      _ = _ := by
        dsimp [C, Lp]
        rw [mul_pow, ← pow_mul, show 2*(7*l) = 14*l by omega]
        ring
  have hLabelM : g true = calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a) +
      calibrationMoveLabel T R := calibrationNormalizedKickLabel_dilated T hL₀ true
  have hLabelF : g false = calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a) :=
    calibrationNormalizedKickLabel_dilated T hL₀ false
  obtain ⟨y, hy, hyN, _⟩ := hPower i a ha (κ i a) (hκ i a) hL
  have hMoved (j : ℕ) : ∃ z, Graph ((x₀).F.energy.power l) (M (ρ.vec j)) z ∧
      ‖z‖ ≤ (C * Lp * O) * ‖y j‖ := by
    obtain ⟨u, hu, huN⟩ := hOrdinary hr hrW (hy j)
    obtain ⟨z, hz, hzN⟩ := hCut true hu
    rw [hLabelM] at hz
    refine ⟨z, hz, hzN.trans ?_⟩
    have hrNormNonneg : 0 ≤ normAmp (weightAmp (labelWeight (l+2)) r) := Real.sqrt_nonneg _
    have hOrdinaryNorm : ‖u‖ ≤ O * ‖y j‖ := by
      refine huN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ l) (norm_nonneg _))
      · positivity
      · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrN hD₀.le))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrNormNonneg hrN _) hHbar)
    exact (mul_le_mul_of_nonneg_left hOrdinaryNorm (mul_nonneg hC hLp)).trans_eq (by ring)
  choose z hz hzN using hMoved
  obtain ⟨zₘ, hzₘ, hzₘN⟩ := columns_of_bound z y
    (by positivity : 0 ≤ C * Lp * O) hzN
  have hv : Graph ((x₀).F.energy.power l) (x₀).F.o (x₀).F.o := by
    have hv := Fields.vacuum_power x₀ (l : ℝ)
    rwa [show (x₀).o = (x₀).F.o from (x₀).Q.vacuum] at hv
  obtain ⟨z𝒻, hz𝒻, hz𝒻N⟩ := hCut false hv
  rw [hLabelF] at hz𝒻
  have hVac : ‖(x₀).F.o‖ = 1 := by
    rw [← (x₀).Q.vacuum]
    exact Fields.vacuum_norm x₀
  rw [hVac, mul_one] at hz𝒻N
  refine ⟨(hSame i a ha hR hL).1, zₘ, z𝒻, fun j => hzₘ j ▸ hz j, hz𝒻, ?_⟩
  calc
    _ ≤ C * Lp * O * N + C * Lp :=
      add_le_add (hzₘN.trans (mul_le_mul_of_nonneg_left hyN (by positivity))) hz𝒻N
    _ = C * (O*N + 1) * Lp := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hLp

/-- At every installed guard, the original Gaussian and vacuum satisfy both graph premises
of the projected corrected compression. Each combined moved and fresh bound comes from the
same input shifted square. -/
theorem RegisteredPair.selectedReceiverCorrectedCompressionGraphs
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ) :
    ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      ∃ C > (0 : ℝ), ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
        let L := length c R
        let T := T₀ i a n
        let s := s₀ i a n R
        let ρ := installCarrierDensity (x₀).F (carrier T.diff) (κ i a) L
        let U := calibrationMovedInput T (lateShear c) completedSectors whiteBasis R s
        let V := calibrationFreshInput (lateShear c) completedSectors whiteBasis R
          ((B.pair.ref i).evolution.y a)
        SameState (calibrationUnloaded T R s) ρ ∧
        ∀ {schedule : ScalarModel.BH.Schedule} {j : ℝ}
          (d : Canonical.BH.Compression x₀ j schedule),
          GuardInput completedSectors d.guard d.P d.G →
          ∃ pₘ zₘ : Idle (x₀).H ℕ, ∃ p𝒻 z𝒻 : (x₀).H.E,
            (∀ k, Graph (x₀).F.energy.operator (d.P (U (ρ.vec k))) (pₘ k)) ∧
            (∀ k, Graph ((x₀).F.energy.power 2) (correctedGuardedInput d (U (ρ.vec k))) (zₘ k)) ∧
            Graph (x₀).F.energy.operator (d.P (V (x₀).F.o)) p𝒻 ∧
            Graph ((x₀).F.energy.power 2) (correctedGuardedInput d (V (x₀).F.o)) z𝒻 ∧
            ‖pₘ‖ + ‖p𝒻‖ ≤ C * L^28 ∧ ‖zₘ‖ + ‖z𝒻‖ ≤ C * L^28 := by
  obtain ⟨κ, C, hC, hPower⟩ := RegisteredPair.selectedReceiverFreePower B reg h K hK n 2
  refine ⟨κ, 4*C, by positivity, ?_⟩
  intro i a ha R hR hL L T s ρ U V
  obtain ⟨hSame, wₘ, w𝒻, hwₘ, hw𝒻, hNorm⟩ := hPower i a ha hR hL
  refine ⟨hSame, ?_⟩
  intro schedule j d hGuard
  obtain ⟨pₘ, zₘ, hpₘ, hzₘ, hpₘN, hzₘN⟩ :=
    correctedCompression_preparation_columns d rfl hGuard hwₘ
  obtain ⟨p𝒻, z𝒻, hp𝒻, hz𝒻, hp𝒻N, hz𝒻N⟩ :=
    correctedCompression_preparation_graphs d rfl hGuard hw𝒻
  have hSum : 4 * ‖wₘ‖ + 4 * ‖w𝒻‖ ≤ 4 * C * L^28 := by
    calc
      _ = 4 * (‖wₘ‖ + ‖w𝒻‖) := by ring
      _ ≤ 4 * (C * L^28) := mul_le_mul_of_nonneg_left hNorm (by norm_num)
      _ = _ := by ring
  exact ⟨pₘ, zₘ, p𝒻, z𝒻, hpₘ, hzₘ, hp𝒻, hz𝒻,
    (add_le_add hpₘN hp𝒻N).trans hSum, (add_le_add hzₘN hz𝒻N).trans hSum⟩

end QG.Scalar.Geometry
