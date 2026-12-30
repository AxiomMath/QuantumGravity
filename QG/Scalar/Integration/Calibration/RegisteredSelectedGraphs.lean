import QG.Scalar.Integration.Calibration.RegisteredSelectedReceiver
import QG.Scalar.Integration.Calibration.RegisteredNativeMovedGraph
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm

/-! Uniform graphs of the unloaded Gaussian on the two original references. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private amplitude_congr normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private normAmp_componentwise from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
open private compact_physicalEnergy_frequency_bound from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private physicalEnergy physicalEnergy_eq from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private amplitudeScaleQuotient scale_amp_ae_limit from QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights
open private scalarFibre scalar_secant_of_continuation from QG.Scalar.Geometry.Radial.Mesh.SelectedScaleGenerator
open private registeredSelectedBranches from QG.Scalar.Integration.Calibration.RegisteredCompactCalibration
open private registeredSelectedScaleGen registeredSelectedScaleSmooth
  from QG.Scalar.Integration.Calibration.RegisteredSelectedReceiver

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096

private theorem weightedLabel_uniform_of_energy
    {K : Set ℝ} (y : ℝ → Amp) (r : ℕ) {B X : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hEnergy : ∀ t ∈ K, ScalarModel.X r (y t))
    (hXNorm : ∀ t ∈ K, xNorm r (y t) ≤ X)
    (hBound : ∀ t ∈ K, ∀ᵐ k ∂(volume : Measure Space3), ∀ i : ScalarModel.Component, ‖y t k i‖ ≤ B)
    (hWeighted : ∀ t ∈ K, Amplitude (weightAmp (labelWeight r) (toAmp units (y t)))) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      normAmp (weightAmp (labelWeight r) (toAmp units (y t))) ≤ C := by
  let a := (Real.sqrt units.hbar)⁻¹
  let T := (2 : ℝ) ^ (r + 1) * a
  let L (k : Space3) := labelWeight r k * whiteLegMajorant 1 k
  let M := (a * B) • L
  have hL : MemLp L 2 volume := whiteLegMajorant_weight_memLp 1 r
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := mul_nonneg (by positivity) ha
  have hM : MemLp M 2 volume := hL.const_smul (a * B)
  let C := lpNorm M 2 volume + T * X
  have hC : 0 ≤ C := add_nonneg lpNorm_nonneg (mul_nonneg hT hX)
  refine ⟨Real.sqrt (∑ _ : ScalarModel.Component, C ^ 2), Real.sqrt_nonneg _, fun t ht => ?_⟩
  let z := weightAmp (labelWeight r) (toAmp units (y t))
  change normAmp z ≤ _
  have hComp (i : ScalarModel.Component) : lpNorm (fun k => z k i) 2 volume ≤ C := by
    let f (k : Space3) := xWeight r (y t) k i
    let N := T • (fun k => ‖f k‖)
    have hf : MemLp f 2 volume := (hEnergy t ht).1 i
    have hN : MemLp N 2 volume := hf.norm.const_smul T
    have hM₀ (k : Space3) : 0 ≤ M k :=
      mul_nonneg (mul_nonneg ha hB) (mul_nonneg (by unfold labelWeight; positivity)
        (whiteLegMajorant_nonneg _ _))
    have hN₀ (k : Space3) : 0 ≤ N k := mul_nonneg hT (norm_nonneg _)
    have hDom : ∀ᵐ k ∂volume, ‖z k i‖ ≤ ‖(M + N) k‖ := by
      filter_upwards [hBound t ht, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hne
      have hr := norm_pos_iff.mpr hne
      have hw : 0 ≤ labelWeight r k := by unfold labelWeight; positivity
      have hNorm : ‖z k i‖ =
          labelWeight r k * (a * ‖k‖ ^ (-(1 / 2) : ℝ)) * ‖y t k i‖ := by
        simp only [z, weightAmp, toAmp, weightedAmp, Pi.smul_apply, norm_smul,
          Complex.norm_real, Real.norm_of_nonneg hw,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        rw [Real.sqrt_mul units.quantum.le, mul_inv_rev, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
        dsimp only [a]
        ring
      rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (hM₀ k) (hN₀ k)), hNorm]
      by_cases hsmall : ‖k‖ ≤ 1
      · have hLeg : whiteLegMajorant 1 k = ‖k‖ ^ (-(11 / 16) : ℝ) := by
          simp only [whiteLegMajorant, pow_one, div_self (by norm_num : (2 : ℝ) ≠ 0),
            ite_eq_left hsmall]
        have hPow : ‖k‖ ^ (-(1 / 2) : ℝ) ≤ whiteLegMajorant 1 k :=
          (Real.rpow_le_rpow_of_exponent_ge hr hsmall (by norm_num)).trans_eq hLeg.symm
        calc
          _ ≤ labelWeight r k * (a * whiteLegMajorant 1 k) * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow ha) hw)
              (hk i) (norm_nonneg _) (mul_nonneg hw (mul_nonneg ha (whiteLegMajorant_nonneg _ _)))
          _ = M k := by dsimp only [M, L, Pi.smul_apply, smul_eq_mul]; ring
          _ ≤ _ := le_add_of_nonneg_right (hN₀ k)
      · have hlarge : 1 ≤ ‖k‖ := le_of_not_ge hsmall
        have hs : 0 ≤ bracket k ^ r := by unfold bracket; positivity
        have hHalf := Real.rpow_le_one_of_one_le_of_nonpos hlarge
          (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
        have hThree := Real.rpow_le_one_of_one_le_of_nonpos hlarge
          (by norm_num : (-3 / 4 : ℝ) ≤ 0)
        have hBracket : 1 + ‖k‖ ≤ 2 * bracket k := by
          have hbr := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖k‖))
          have hrbr : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
          unfold bracket at *
          linarith
        have hW : labelWeight r k ≤ 2 ^ (r + 1) * bracket k ^ r := by
          unfold labelWeight
          refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hBracket r)
            (show 1 + ‖k‖ ^ (-3 / 4 : ℝ) ≤ 2 by linarith) (by positivity)
            (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _)).trans_eq ?_
          rw [mul_pow, pow_succ]
          ring
        calc
          _ ≤ (2 ^ (r + 1) * bracket k ^ r) * (a * 1) * ‖y t k i‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hW (mul_le_mul_of_nonneg_left hHalf ha)
              (mul_nonneg ha (Real.rpow_nonneg hr.le _))
              (mul_nonneg (by positivity) hs)) (norm_nonneg _)
          _ = N k := by
            simp only [N, T, f, xWeight, weightedAmp, Pi.smul_apply, norm_smul,
              Real.norm_of_nonneg hs, smul_eq_mul]
            ring
          _ ≤ _ := le_add_of_nonneg_left (hM₀ k)
    have hLp : lpNorm (fun k => z k i) 2 volume ≤ lpNorm (M + N) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hM.add hN).eLpNorm_ne_top
        (eLpNorm_mono_ae ((hWeighted t ht).1 i).aestronglyMeasurable hDom)
    have hfX : lpNorm f 2 volume ≤ X := by
      have hSq : (lpNorm f 2 volume) ^ 2 ≤ (xNorm r (y t)) ^ 2 := by
        rw [xNorm, normAmp_componentwise (hEnergy t ht).1]
        exact Finset.single_le_sum (fun j _ => sq_nonneg
          (lpNorm (fun k => xWeight r (y t) k j) 2 volume)) (Finset.mem_univ i)
      exact (le_of_sq_le_sq hSq (show 0 ≤ xNorm r (y t) from Real.sqrt_nonneg _)).trans (hXNorm t ht)
    refine hLp.trans ((lpNorm_add_le hM (g := N) (by norm_num)).trans ?_)
    rw [show N = T • (fun k => ‖f k‖) from rfl, lpNorm_const_smul (c := T), coe_nnnorm,
      Real.norm_of_nonneg hT, lpNorm_norm hf.aestronglyMeasurable]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfX hT)
  have hSq : normAmp z ^ 2 ≤ ∑ _ : ScalarModel.Component, C ^ 2 := by
    rw [normAmp_componentwise (hWeighted t ht).1]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hComp i) _
  rw [← Real.sqrt_sq (show 0 ≤ normAmp z from Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hSq

/-- Compact date bound for the original continuation label in Lebesgue L². -/
theorem continuation_compact_macroLabelNorm {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {G : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation G J)
    {K : Set ℝ} (hK : IsCompact K) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      normAmp (weightAmp (labelWeight r) (toAmp units (A.y t))) ≤ C := by
  obtain ⟨D, hD, hFourier⟩ := compact_physicalEnergy_frequency_bound A hK
  obtain ⟨X, hX, hNorm⟩ := continuation_compact_xNorm_bound A hK r
  refine weightedLabel_uniform_of_energy A.y r (hD 0) hX (fun t _ => (A.lift t).2.1 r)
    hNorm ?_ (fun t _ => continuation_macro_labelWeight A t r)
  intro t ht
  filter_upwards [physicalEnergy_eq A t, (A.lift t).1] with k hk hs i
  rcases i with ⟨j,l⟩ | ⟨⟩
  · change ‖A.y t k (tt j l)‖ ≤ D 0
    rw [hs j l, norm_zero]
    exact hD 0
  · change ‖A.y t k sc‖ ≤ D 0
    rw [← hk]
    simpa only [pow_zero, one_mul] using hFourier t ht 0 k

private theorem scaleEnergy_uniform {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {G : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation G J)
    {K : Set ℝ} (hK : IsCompact K) (v : ℝ → Amp)
    (hScale : ∀ t, scaleGen (toAmp units (A.y t)) (v t)) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      ∀ᵐ k ∂(volume : Measure Space3), ∀ i : ScalarModel.Component, ‖toEnergy units (v t) k i‖ ≤ C := by
  obtain ⟨C, hC, hMoment⟩ := continuation_compact_physicalEnergy_dilation_moment_twoSided A hK 0
  refine ⟨C, hC, fun t ht => ?_⟩
  obtain ⟨h, hRange, hLimit⟩ := scale_amp_ae_limit (A.lift t).2.2.1 (hScale t)
  have hPos (n : ℕ) : 0 < 1 + h n := by linarith [(hRange n).1]
  filter_upwards [hLimit, ae_all_iff.mpr (fun n => scalar_secant_of_continuation A t (hPos n)),
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hEq hne i
  have hLim := (tendsto_const_nhds (x := Real.sqrt (units.hbar * ‖k‖)) |>.smul (hk i)).norm
  refine le_of_tendsto' hLim fun n => ?_
  rw [congrFun (hEq n) i]
  rcases i with i | ⟨⟩
  · simpa only [scalarFibre, Sum.elim_inl, smul_zero, norm_zero] using hC
  · have hS : 0 < Real.sqrt (units.hbar * ‖k‖) :=
      Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hne))
    simp only [scalarFibre, Sum.elim_inr, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
    have hL : 1 + h n ∈ Icc (1 / 2 : ℝ) 2 :=
      ⟨by linarith [(hRange n).1], by linarith [(hRange n).2]⟩
    have hNe : 1 + h n ≠ 1 := by linarith [(hRange n).1]
    simpa only [pow_zero, one_mul] using (hMoment t ht k hne).1 (1 + h n) hL hNe

private theorem continuation_compact_scaleLabelNorm {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {G : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation G J)
    {K : Set ℝ} (hK : IsCompact K) (v : ℝ → Amp)
    (hScale : ∀ t, scaleGen (toAmp units (A.y t)) (v t))
    (hSmooth : ∀ t, SmoothEnergy (toEnergy units (v t))) (r : ℕ)
    {X : ℝ} (hX : 0 ≤ X) (hNorm : ∀ t ∈ K, xNorm r (toEnergy units (v t)) ≤ X) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, normAmp (weightAmp (labelWeight r) (v t)) ≤ C := by
  obtain ⟨B, hB, hEnergy⟩ := scaleEnergy_uniform A hK v hScale
  have hEq (t : ℝ) : weightAmp (labelWeight r) (toAmp units (toEnergy units (v t))) =ᵐ[volume]
      weightAmp (labelWeight r) (v t) :=
    (QG.Scalar.Fields.toAmp_toEnergy units (v t)).mono (fun k hk => by simp only [weightAmp, hk])
  obtain ⟨C, hC, hLabel⟩ := weightedLabel_uniform_of_energy (fun t => toEnergy units (v t))
    r hB hX (fun t _ => hSmooth t r) hNorm hEnergy (fun t _ =>
      (amplitude_congr (hEq t)).2 (continuation_scale_labelWeight A t (hScale t) (hSmooth t) r))
  exact ⟨C, hC, fun t ht => normAmp_congr (hEq t) ▸ hLabel t ht⟩


variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
    {q : CutPlan F.stopLaws P k} {o s : OperatingData completedHilbert} {J : ℝ}
    {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (reg : ∀ (i : Bool) (a : ℝ) (n : ℕ), ∀ j : Fin (Geometry.prior.count n),
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Geometry.prior.e j))) ∧
      SmoothEnergy (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e j))))
    (h : RegisteredPair F p q o s)

local notation "x₀" => finalCut F p o
local notation "T₀" => RegisteredPair.selectedReceiverControls B reg h
local notation "s₀" => RegisteredPair.selectedReceiverRecentering B reg h

/-- Choose one carrier Gaussian before the spectral products. It supplies both the full
moved energy graph and its count compression at each fixed prior stage, uniformly on the
tested compact dates. -/
theorem RegisteredPair.selectedReceiverControlledGraphs
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ)
    {U : ℝ} (hU : 0 ≤ U)
    (hInverseSix : ∀ i a, a ∈ K i → ∀ j : Fin (Geometry.prior.count n),
      xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Geometry.prior.e j))) ≤ U ∧
      xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e j))) ≤ U)
    (hInversePower : ∀ l : ℕ, ∃ X ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ j : Fin (Geometry.prior.count n),
      xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Geometry.prior.e j))) ≤ X ∧
      xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e j))) ≤ X) :
    ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      (∀ i a f, Amplitude f → ampLp f ∈ carrier (T₀ i a n).diff →
        (κ i a).read (carrierWeyl (x₀).F (carrier (T₀ i a n).diff) f) =
          Complex.exp (-(gaussian Geometry.prior n ((B.pair.ref i).evolution.tangent
            a Geometry.prior.date) f / 2 : ℝ) : ℂ)) ∧
      ∀ U₀ : Unitary (x₀).H (x₀).H, GraphControl (x₀).F.energy U₀ →
      ∃ e : ℕ, ∃ C ≥ (0 : ℝ),
      let ρ i a R := installCarrierDensity (x₀).F (carrier (T₀ i a n).diff) (κ i a) (length c R)
      ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
        SameState (calibrationUnloaded (T₀ i a n) R (s₀ i a n R)) (ρ i a R) ∧
        ∀ N : ℝ, ∃ z zLow : lp (fun _ : ℕ => (x₀).H.E) 2,
          calibrationMovedEnergyGraphVia U₀ (T₀ i a n) (lateShear c) completedSectors whiteBasis
            R (s₀ i a n R) (ρ i a R).vec z ∧
          calibrationMovedEnergyGraphVia U₀ (T₀ i a n) (lateShear c) completedSectors whiteBasis
            R (s₀ i a n R) (fun j => (x₀).F.number.P (Iio N) ((ρ i a R).vec j)) zLow ∧
          ‖z‖ + ‖zLow‖ ≤ C * R ^ e := by
  let iso (i : Bool) (a : ℝ) (hz : normAmp ((B.pair.ref i).evolution.y a) = 0) :=
    (continuation_calibration_nonblank (B.pair.ref i).evolution a hz).elim
      (C := ∀ f, Amplitude f → normAmp (((B.pair.ref i).evolution.tangent
        a Geometry.prior.date).direct f) = normAmp f)
  choose L hL C hC V hV hPrice using fun i =>
    RegisteredPair.selectedReceiverCovariancePrice B reg h i n (hK i) hU (hInverseSix i)
  let W (i : Bool) := C i *
    ((Geometry.prior.count n : ℝ) * (1 + (2 + (Geometry.prior.count n : ℝ) * L i ^ 2) * U) ^ 2) / 2
  have hW (i : Bool) : 0 ≤ W i :=
    div_nonneg (mul_nonneg (hC i) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (by norm_num)
  let W₀ := max (W false) (W true)
  have hMaxW (i : Bool) : W i ≤ W₀ := by cases i <;> simp [W₀]
  have hW₀ : 0 ≤ W₀ := (hW false).trans (hMaxW false)
  apply RegisteredPair.nativeMovedControlledGraphs B h iso (fun i a j _ => reg i a j)
    (registeredSelectedBranches B) (fun i a _ => registeredSelectedScaleDirection B i a)
    (registeredSelectedScaleGen B) (registeredSelectedScaleSmooth B) K hK n
  intro l
  choose A hA hMacro using fun i =>
    continuation_compact_macroLabelNorm (B.pair.ref i).evolution (hK i) (l+2)
  choose X hX hXNorm using fun i => (registeredSelectedScaleDirection_spec B i).2 (K i) (hK i) (l+2)
  choose D hD hVel using fun i =>
    continuation_compact_scaleLabelNorm (B.pair.ref i).evolution (hK i)
      (registeredSelectedScaleDirection B i) (fun a => registeredSelectedScaleGen B i a n)
      (fun a => registeredSelectedScaleSmooth B i a n) (l+2) (hX i) (hXNorm i)
  let A₀ := max (A false) (A true)
  let D₀ := max (D false) (D true)
  have hMaxA (i : Bool) : A i ≤ A₀ := by cases i <;> simp [A₀]
  have hMaxD (i : Bool) : D i ≤ D₀ := by cases i <;> simp [D₀]
  obtain ⟨Z, hZ, hInv⟩ := hInversePower l
  refine ⟨A₀, D₀, W₀, Z, (hA false).trans (hMaxA false),
    (hD false).trans (hMaxD false), hW₀, hZ, fun i a ha =>
      ⟨(hMacro i a ha).trans (hMaxA i), (hVel i a ha).trans (hMaxD i), ?_, fun _ => hInv i a ha⟩⟩
  have hMultiplier := (hPrice i a ha).1.trans (hMaxW i)
  obtain ⟨hd, hm, _, _⟩ := RegisteredPair.selectedReceiverControls_spec B reg h i a n
  rw [hd, hm] at hMultiplier
  exact hMultiplier

/-- The carrier Gaussian supplies both the full moved energy graph and its ordinary count
compression at each fixed prior stage, uniformly on the tested compact dates. -/
theorem RegisteredPair.selectedReceiverMovedGraphs
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n : ℕ)
    {U : ℝ} (hU : 0 ≤ U)
    (hInverseSix : ∀ i a, a ∈ K i → ∀ j : Fin (Geometry.prior.count n),
      xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Geometry.prior.e j))) ≤ U ∧
      xNorm 6 (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e j))) ≤ U)
    (hInversePower : ∀ l : ℕ, ∃ X ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ j : Fin (Geometry.prior.count n),
      xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Geometry.prior.e j))) ≤ X ∧
      xNorm (2*l+1) (toEnergy units (((B.pair.ref i).evolution.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e j))) ≤ X) :
    ∃ e : ℕ, ∃ C ≥ (0 : ℝ),
      ∃ κ : ∀ i a, Density (fockCarrier (x₀).F (carrier (T₀ i a n).diff)),
      (∀ i a f, Amplitude f → ampLp f ∈ carrier (T₀ i a n).diff →
        (κ i a).read (carrierWeyl (x₀).F (carrier (T₀ i a n).diff) f) =
          Complex.exp (-(gaussian Geometry.prior n ((B.pair.ref i).evolution.tangent
            a Geometry.prior.date) f / 2 : ℝ) : ℂ)) ∧
      let ρ i a R := installCarrierDensity (x₀).F (carrier (T₀ i a n).diff) (κ i a) (length c R)
      ∀ i a, a ∈ K i → ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
        SameState (calibrationUnloaded (T₀ i a n) R (s₀ i a n R)) (ρ i a R) ∧
        ∀ N : ℝ, ∃ z zLow : lp (fun _ : ℕ => (x₀).H.E) 2,
          calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
            R (s₀ i a n R) (ρ i a R).vec z ∧
          calibrationMovedEnergyGraph (T₀ i a n) (lateShear c) completedSectors whiteBasis
            R (s₀ i a n R) (fun j => (x₀).F.number.P (Iio N) ((ρ i a R).vec j)) zLow ∧
          ‖z‖ + ‖zLow‖ ≤ C * R ^ e := by
  obtain ⟨κ, hκ, hGraph⟩ := RegisteredPair.selectedReceiverControlledGraphs B reg h
    K hK n hU hInverseSix hInversePower
  obtain ⟨e, C, hC, hG⟩ := hGraph ((x₀).J.trans (x₀).energyMap) h.1.2.2.2.2.2.1
  exact ⟨e, C, hC, κ, hκ, hG⟩

end QG.Scalar.Integration
