import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationNativeLow
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial
import QG.Scalar.Integration.Calibration.RegisteredSelectedGraphs
import QG.Scalar.Geometry.ForwardRates.ForwardInstalledDerivative

/-! Replace the macroscopic Weyl letter on the original two calibration inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral QG.Approximation
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private densityColumns densityColumns_norm from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_budget labelWeight_nonneg labelWeight_mono from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private labelWeight_dilation_bound from QG.Scalar.Geometry.Normalization.LabelDilation
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private continuation_compact_scaleLabelNorm from QG.Scalar.Integration.Calibration.RegisteredSelectedGraphs
open private registeredSelectedScaleGen registeredSelectedScaleSmooth
  from QG.Scalar.Integration.Calibration.RegisteredSelectedReceiver

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stone_sub_id_le_generator {H : Hilbert} {A : Spectrum H}
    {U : ℝ → Unitary H H} (hU : Stone A U) {v z : H.E}
    (hz : Graph A.operator v z) : ‖U 1 v - v‖ ≤ ‖z‖ := by
  let f := Recognition.wave 1 - (1 : ℝ → ℂ)
  have hf : Measurable f := (waveBB 1).1.sub measurable_const
  have hPoint (e : ℝ) : ‖f e‖ ≤ 1 * ‖freq e‖ := by
    simpa [f, Recognition.wave, freq, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := e))
  obtain ⟨y, hy, hNorm⟩ := graphOfDomination hf freqMeas hz zero_le_one
    (Eventually.of_forall hPoint)
  have hGraph : Graph (A.mult f) v (U 1 v - v) := by
    have h := graphAdd (waveBB 1).1 (measurable_const (a := (-1 : ℂ)))
      (graphBounded A (waveBB 1) v) (graphConst A v (-1))
    have he : U 1 v = A.bounded (Recognition.wave 1) v := hU.1 1 v
    rw [he]
    simpa only [f, sub_eq_add_neg, Pi.neg_def, Pi.one_apply, neg_one_smul] using h
  rw [graphUnique hGraph hy]
  simpa only [one_mul] using hNorm

/-- The omitted cut Weyl is close to identity in norm, with a linear
coefficient in the omitted weighted label on the original shifted energy graph. -/
theorem cutWeyl_sub_id_le_shiftedEnergy {c : Constants} {H : Hilbert} (E : Shear c)
    (S : Sectors H) (B : WhiteBasis) :
    ∃ C > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 1) f) → Amplitude (weightAmp (labelWeight 0) f) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 1) v z →
        ‖E.W S B f v - v‖ ≤ C * normAmp (weightAmp (labelWeight 1) f) * ‖z‖ := by
  let A := (S.fock c.hbar).energy
  have hA : PowerScale S c.hbar A := S.energyScale c.quantum
  obtain ⟨s, hs, hw⟩ := hA.inverse
  obtain ⟨C, hC, D, hD, hEstimate⟩ :=
    E.realizes_symbol S hs _ (Removal.graphInverse_self hA.nonnegative) hw 0
  refine ⟨C + D, add_pos hC hD, fun {f} hf hf₁ hf₀ {v z} hz => ?_⟩
  let X := (Fields.generators E S B f).1
  have hStone : Stone X (fun t => E.W S B (t • f)) := (Fields.generators_spec E S B hf).1
  obtain ⟨T, _, _, hT, _, _, hGraph, _, _⟩ :=
    Removal.extend_realization c.quantum hA.nonnegative (hA.core zero_le_one)
      (hEstimate f hf hf₁ hf₀) (Fields.cut_graph E S B hf hStone)
  have hInv : v = Removal.graphInverse A 1 z :=
    (Removal.graphInverse_iff hA.nonnegative 1 _ _).mp (by simpa using hz)
  have hNear := stone_sub_id_le_generator hStone (hInv.symm ▸ hGraph z)
  rw [one_smul] at hNear
  have hSize : normAmp (weightAmp (labelWeight 0) f) ≤
      normAmp (weightAmp (labelWeight 1) f) := by
    apply normAmp_le_of_component_le hf₀ hf₁
    intro k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (labelWeight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (labelWeight_mono (by decide) k) (norm_nonneg _)
  refine hNear.trans ((T.le_opNorm z).trans ?_)
  calc
    _ ≤ (C * normAmp (weightAmp (labelWeight 1) f) +
        D * normAmp (weightAmp (labelWeight 0) f)) * ‖z‖ :=
      mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    _ ≤ (C * normAmp (weightAmp (labelWeight 1) f) +
        D * normAmp (weightAmp (labelWeight 1) f)) * ‖z‖ := by gcongr
    _ = _ := by ring

private theorem weight_truncation_commutes (w : Space3 → ℝ) (L : ℝ) (g : Amp) :
    weightAmp w (calibrationNativeTruncatedLabel L g) =
      calibrationNativeTruncatedLabel L (weightAmp w g) := by
  funext k
  by_cases hk : k ∈ {k : Space3 | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)}
  · unfold weightAmp calibrationNativeTruncatedLabel
    rw [indicator_of_mem hk, indicator_of_mem hk]
  · unfold weightAmp calibrationNativeTruncatedLabel
    rw [indicator_of_notMem hk, indicator_of_notMem hk, smul_zero]

private theorem weighted_truncation_sub_valid (w : Space3 → ℝ) (L : ℝ) {g : Amp}
    (hw : Amplitude (weightAmp w g)) :
    Amplitude (weightAmp w (g - calibrationNativeTruncatedLabel L g)) := by
  have he : weightAmp w (g - calibrationNativeTruncatedLabel L g) =
      weightAmp w g - weightAmp w (calibrationNativeTruncatedLabel L g) := by
    funext k
    exact smul_sub _ _ _
  rw [he, weight_truncation_commutes]
  exact amplitude_sub hw (calibrationNativeTruncatedLabel_valid L hw)

/-- The lost weight under physical dilation costs only (L^{3/4}).
A high comoving moment still makes the omitted physical letter rapidly small. -/
theorem calibrationNativeWeightedDilationTail {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    {f : Amp} (hf : Amplitude f) (q m : ℕ)
    (hq : Amplitude (weightAmp (labelWeight q) f))
    (hm : Amplitude (weightAmp (labelWeight (q + m)) f)) :
    let g := R • dilate L f
    Amplitude (weightAmp (labelWeight q) (g - calibrationNativeTruncatedLabel L g)) ∧
    normAmp (weightAmp (labelWeight q) (g - calibrationNativeTruncatedLabel L g)) ≤
      R * L ^ (3 / 4 : ℝ) * (L ^ (1 / 20 : ℝ))⁻¹ ^ m *
        normAmp (weightAmp (labelWeight (q + m)) f) := by
  intro g
  have hLp := zero_lt_one.trans_le hL
  let I : Set Space3 := {k | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)}
  let B := L ^ (1 / 20 : ℝ)
  let Q := R * L ^ (3 / 4 : ℝ) * B⁻¹ ^ m
  let v := dilate L (weightAmp (labelWeight (q + m)) f)
  have hB : 0 < B := Real.rpow_pos_of_pos hLp _
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hv : Amplitude v := dilate_valid hLp hm
  have hg : Amplitude (weightAmp (labelWeight q) g) := by
    change Amplitude (weightAmp _ ((R : ℂ) • dilate L f))
    rw [weighted_amp_smul]
    exact amplitude_smul _ (labelWeight_dilate_valid q hLp hf hq)
  have ht := weighted_truncation_sub_valid (labelWeight q) L hg
  refine ⟨ht, ?_⟩
  have hNorm : normAmp ((Q : ℂ) • v) =
      Q * normAmp (weightAmp (labelWeight (q + m)) f) := by
    rw [normAmp_smul_eq hv, Complex.norm_real, Real.norm_of_nonneg hQ]
    simp only [v, normAmp, dilate_pair hLp]
  change _ ≤ Q * _
  rw [← hNorm]
  apply normAmp_le_of_component_le ht (amplitude_smul _ hv)
  intro k i
  change ‖(labelWeight q k : ℂ) * (g k i - I.indicator g k i)‖ ≤ ‖((Q : ℂ) • v) k i‖
  by_cases hk : k ∈ I
  · rw [indicator_of_mem hk, sub_self, mul_zero, norm_zero]
    exact norm_nonneg _
  · rw [indicator_of_notMem hk, Pi.zero_apply, sub_zero]
    have hBand : B ≤ ‖L • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hLp.le]
      have hEq : B = L * L ^ (-(19 / 20) : ℝ) := by
        calc
          _ = L ^ ((1 : ℝ) + (-(19 / 20) : ℝ)) := by norm_num [B]
          _ = _ := by rw [Real.rpow_add hLp, Real.rpow_one]
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hk) hLp.le
    have hDilation := labelWeight_dilation_bound q hLp k
    rw [max_eq_left (inv_le_one_of_one_le₀ hL), one_pow,
      max_eq_right (Real.one_le_rpow hL (by norm_num)), one_mul] at hDilation
    have hW : labelWeight q (L • k) * B ^ m ≤ labelWeight (q + m) (L • k) := by
      have he : labelWeight (q + m) (L • k) = labelWeight q (L • k) * (1 + ‖L • k‖) ^ m := by
        unfold labelWeight
        rw [pow_add]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hB.le (hBand.trans (by linarith)) m) (labelWeight_nonneg _ _)
    have hPrice : labelWeight q k * R ≤ Q * labelWeight (q + m) (L • k) := by
      have hCancel : B⁻¹ ^ m * B ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hB.ne', one_pow]
      calc
        _ ≤ (L ^ (3 / 4 : ℝ) * labelWeight q (L • k)) * R :=
          mul_le_mul_of_nonneg_right hDilation hR
        _ = Q * (labelWeight q (L • k) * B ^ m) := by
          dsimp only [Q]
          rw [show R * L ^ (3 / 4 : ℝ) * B⁻¹ ^ m * (labelWeight q (L • k) * B ^ m) =
            L ^ (3 / 4 : ℝ) * labelWeight q (L • k) * R * (B⁻¹ ^ m * B ^ m) by ring,
            hCancel, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hW hQ
    change ‖(labelWeight q k : ℂ) * ((R : ℂ) * ((L ^ (3 / 2 : ℝ) : ℝ) * f (L • k) i))‖ ≤
      ‖(Q : ℂ) * ((L ^ (3 / 2 : ℝ) : ℝ) * ((labelWeight (q + m) (L • k) : ℂ) * f (L • k) i))‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, Real.norm_of_nonneg hQ,
      Real.norm_of_nonneg (labelWeight_nonneg _ _)]
    calc
      _ = (labelWeight q k * R) * (‖L ^ (3 / 2 : ℝ)‖ * ‖f (L • k) i‖) := by ring
      _ ≤ (Q * labelWeight (q + m) (L • k)) * (‖L ^ (3 / 2 : ℝ)‖ * ‖f (L • k) i‖) :=
        mul_le_mul_of_nonneg_right hPrice (by positivity)
      _ = _ := by ring

/-- Taking (20(N+2)) additional comoving powers pays the physical
dilation and leaves any prescribed inverse power of the physical radius. -/
theorem calibrationNativeWeightedDilationTail_rapid (c : Constants) {R : ℝ}
    (hL : 1 ≤ length c R) (hR : 0 ≤ R)
    {f : Amp} (hf : Amplitude f) (q N : ℕ)
    (hq : Amplitude (weightAmp (labelWeight q) f))
    (hm : Amplitude (weightAmp (labelWeight (q + 20*(N+2))) f)) :
    let L := length c R
    let g := R • dilate L f
    Amplitude (weightAmp (labelWeight q) (g - calibrationNativeTruncatedLabel L g)) ∧
    normAmp (weightAmp (labelWeight q) (g - calibrationNativeTruncatedLabel L g)) ≤
      c.length⁻¹ * normAmp (weightAmp (labelWeight (q + 20*(N+2))) f) * L⁻¹ ^ N := by
  intro L g
  have hp := zero_lt_one.trans_le hL
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨hAmp, hNorm⟩ := calibrationNativeWeightedDilationTail hL hR hf q (20*(N+2)) hq hm
  refine ⟨hAmp, hNorm.trans ?_⟩
  have hPower : (L ^ (1 / 20 : ℝ))⁻¹ ^ (20*(N+2)) = L⁻¹ ^ (N+2) := by
    rw [pow_mul, inv_pow, ← Real.rpow_natCast (L ^ (1 / 20 : ℝ)),
      ← Real.rpow_mul hp.le]
    norm_num [L]
  have hScale : R * L ^ (3 / 4 : ℝ) ≤ c.length⁻¹ * L ^ 2 := by
    have hL3 : L ^ (3 / 4 : ℝ) ≤ L := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)
    calc
      _ ≤ R * L := mul_le_mul_of_nonneg_left hL3 hR
      _ = c.length⁻¹ * L ^ 2 := by dsimp [L, length]; field_simp
  let M := normAmp (weightAmp (labelWeight (q + 20*(N+2))) f)
  change R * L ^ (3 / 4 : ℝ) * (L ^ (1 / 20 : ℝ))⁻¹ ^ (20*(N+2)) * M ≤ _
  rw [hPower]
  have hCancel : L ^ 2 * L⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]
  calc
    _ ≤ c.length⁻¹ * L ^ 2 * L⁻¹ ^ (N+2) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (by positivity))
        (Real.sqrt_nonneg _)
    _ = c.length⁻¹ * M * L⁻¹ ^ N := by
      rw [pow_add]
      calc
        _ = (c.length⁻¹ * M * L⁻¹ ^ N) * (L ^ 2 * L⁻¹ ^ 2) := by ring
        _ = _ := by rw [hCancel, mul_one]

section Calibration

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {p : Prior}
  {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
  {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
  (T : Control p w A a n)

private def calibrationComovingMovedLabel (R : ℝ) : Amp :=
  toAmp units (A.y a) + (R⁻¹ ^ 2) • (multiplier T.diff T.mass • T.velocity)

private theorem calibrationMovedLabel_eq_comovingDilation {R : ℝ} (hR : 0 < R) :
    calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R =
      R • dilate (length c R) (calibrationComovingMovedLabel T R) := by
  dsimp only [calibrationComovingMovedLabel, calibrationReferenceLabel, calibrationMoveLabel]
  rw [dilate_add_amp, smul_add]
  congr 1
  change dilate (length c R) (((R⁻¹ : ℝ) : ℂ) • (multiplier T.diff T.mass • T.velocity)) =
    (R : ℂ) • dilate (length c R) (((R⁻¹ ^ 2 : ℝ) : ℂ) • (multiplier T.diff T.mass • T.velocity))
  rw [dilate_smul_amp, dilate_smul_amp, smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

private theorem weighted_amp_neg (w : Space3 → ℝ) (f : Amp) :
    weightAmp w (-f) = -weightAmp w f := by
  funext k
  exact smul_neg _ _

/-- Pull a first graph of the full prepared carrier back to the ordinarily
recentered carrier. The bound uses the actual inverse of the same cut Weyl. -/
theorem calibrationNativeRecenteredGraph_of_prepared (E : Shear c) (sectors : Sectors x.H)
    (basis : WhiteBasis) (hF : x.F = sectors.fock c.hbar) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Field x} {J : ℝ} {p : Prior}
      {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
      {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
      (T : Control p w A a n) (R : ℝ) (s₀ : Amp) (ρ : State x.H),
      let L := length c R
      let g := calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R
      let U := calibrationMovedInput T E sectors basis R s₀
      let ρ' := inFrame (x.F.D (dilate L s₀)) ρ
      Amplitude g → Amplitude (weightAmp (labelWeight 3) g) →
      ∀ z : Idle x.H ℕ,
        (∀ j, Graph x.F.energy.operator (U (ρ.vec j)) (U (z j))) →
        ∃ u : Idle x.H ℕ, (∀ j, Graph (x.F.energy.power 1) (ρ'.vec j) (u j)) ∧
          ‖u‖ ≤ C * (1 + normAmp (weightAmp (labelWeight 3) g)) ^ 7 * (‖z‖ + 1) := by
  obtain ⟨C, hC, hInv⟩ := cutWeyl_powerPolynomial E sectors basis 1
  refine ⟨C, hC, ?_⟩
  intro w J p S δ geo A a n T R s₀ ρ L g U ρ' hg hgW z hz
  let d := amplify ℕ (unitaryOp U) (z + densityColumns ρ)
  have hd : ∀ j, Graph ((sectors.fock c.hbar).energy.power 1) (U (ρ.vec j)) (d j) := by
    intro j
    rw [← hF]
    change Graph (x.F.energy.power 1) (U (ρ.vec j)) (U (z j + ρ.vec j))
    rw [map_add]
    exact (powerOne x.F.energy _ _).mpr (hz j)
  have hWInv : ∀ j, E.W sectors basis (-g) (U (ρ.vec j)) = ρ'.vec j := by
    intro j
    change E.W sectors basis (-g) (E.W sectors basis g (ρ'.vec j)) = ρ'.vec j
    simpa only [neg_neg] using E.W_inv sectors basis (amplitude_neg hg) (ρ'.vec j)
  have hNeg : Amplitude (weightAmp (labelWeight 3) (-g)) := by
    rw [weighted_amp_neg]
    exact amplitude_neg hgW
  have hNormNeg : normAmp (weightAmp (labelWeight 3) (-g)) =
      normAmp (weightAmp (labelWeight 3) g) := by
    rw [weighted_amp_neg, ← ampLp_norm (amplitude_neg hgW), ← ampLp_norm hgW, ampLp_neg hgW, norm_neg]
  let C₀ := C * (1 + normAmp (weightAmp (labelWeight 3) g)) ^ 7
  have hC₀ : 0 ≤ C₀ := mul_nonneg hC
    (pow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _)
  have hAt j : x.F.energy.graphBound 1 (ρ'.vec j) (C₀ * ‖d j‖) := by
    have h := hInv (amplitude_neg hg) hNeg (by simpa only [Nat.cast_one] using hd j)
    rw [hWInv, hNormNeg, ← hF] at h
    simpa only [Nat.cast_one] using h
  choose u hu hb using hAt
  have hSum : Summable (fun j => ‖u j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
      ((idleSquare d).summable.mul_left (C₀ ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
  let u' : Idle x.H ℕ := ⟨u, memℓp_gen (by simpa using hSum)⟩
  have hD : ‖d‖ ≤ ‖z‖ + 1 := by
    have hAmp : ‖d‖ ≤ 1 * ‖z + densityColumns ρ‖ := by
      apply idleBound zero_le_one
      intro j
      change ‖U ((z + densityColumns ρ) j)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map, one_mul]
    have hTri := norm_add_le z (densityColumns ρ)
    rw [densityColumns_norm] at hTri
    exact hAmp.trans (by simpa only [one_mul] using hTri)
  exact ⟨u', hu, (idleBound hC₀ hb).trans (mul_le_mul_of_nonneg_left hD hC₀)⟩

private theorem weight_truncation_sub_zero_valid (L : ℝ) {g : Amp}
    (hg : Amplitude (g - calibrationNativeTruncatedLabel L g))
    (h₁ : Amplitude (weightAmp (labelWeight 1) (g - calibrationNativeTruncatedLabel L g))) :
    Amplitude (weightAmp (labelWeight 0) (g - calibrationNativeTruncatedLabel L g)) := by
  apply (weightAmp_budget hg (LabelBounds.measurable_labelWeight 0) h₁ zero_le_one ?_).1
  intro k
  rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _), one_mul]
  exact labelWeight_mono (by decide) k

/-- The exact norm replacement acts on the recentered normal-state columns
and the original vacuum. Only the first free-energy graph of the recentered
state enters the price. -/
theorem calibrationNativeReplacement_le_of_firstGraph (E : Shear c)
    (sectors : Sectors x.H) (basis : WhiteBasis) (hF : x.F = sectors.fock c.hbar) :
    ∃ C > (0 : ℝ), ∀ {w : Field x} {J : ℝ} {p : Prior}
      {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
      {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
      (T : Control p w A a n) (R : ℝ) (s₀ : Amp) (ρ : State x.H),
      let L := length c R
      let g𝒻 := calibrationReferenceLabel (c := c) R (A.y a)
      let gₘ := g𝒻 + calibrationMoveLabel T R
      let fₘ := gₘ - calibrationNativeTruncatedLabel L gₘ
      let f𝒻 := g𝒻 - calibrationNativeTruncatedLabel L g𝒻
      let ρ' := inFrame (x.F.D (dilate L s₀)) ρ
      Amplitude gₘ → Amplitude g𝒻 →
      Amplitude (weightAmp (labelWeight 1) fₘ) →
      Amplitude (weightAmp (labelWeight 1) f𝒻) →
      ∀ u : Idle x.H ℕ, (∀ j, Graph (x.F.energy.power 1) (ρ'.vec j) (u j)) →
        calibrationNativeTruncationError T E sectors basis R s₀ ρ 1 1 ≤
          C * (normAmp (weightAmp (labelWeight 1) fₘ) * ‖u‖ +
            normAmp (weightAmp (labelWeight 1) f𝒻)) := by
  obtain ⟨C, hC, hNear⟩ := cutWeyl_sub_id_le_shiftedEnergy E sectors basis
  refine ⟨C, hC, ?_⟩
  intro w J p S δ geo A a n T R s₀ ρ L g𝒻 gₘ fₘ f𝒻 ρ' hₘ h𝒻 hWₘ hW𝒻 u hu
  rw [calibrationNativeTruncationError_eq_omittedWeyl T E sectors basis R s₀ ρ hₘ h𝒻]
  have hfₘ : Amplitude fₘ := amplitude_sub hₘ (calibrationNativeTruncatedLabel_valid L hₘ)
  have hf𝒻 : Amplitude f𝒻 := amplitude_sub h𝒻 (calibrationNativeTruncatedLabel_valid L h𝒻)
  have hMoved :
      ‖amplify ℕ (unitaryOp (E.W sectors basis fₘ) - 1) (densityColumns ρ')‖ ≤
        (C * normAmp (weightAmp (labelWeight 1) fₘ)) * ‖u‖ := by
    apply idleBound (mul_nonneg hC.le (Real.sqrt_nonneg _))
    intro j
    change ‖E.W sectors basis fₘ (ρ'.vec j) - ρ'.vec j‖ ≤ _
    exact hNear hfₘ hWₘ (weight_truncation_sub_zero_valid L hfₘ hWₘ)
      (hF ▸ hu j)
  have hVac : Graph (x.F.energy.power 1) x.F.o x.F.o := by
    have h := (powerOne x.F.energy x.F.o 0).mpr (vacuum_energy x.F)
    simpa only [zero_add] using h
  have hFresh : ‖E.W sectors basis f𝒻 x.F.o - x.F.o‖ ≤
      C * normAmp (weightAmp (labelWeight 1) f𝒻) := by
    have hVacNorm : ‖x.F.o‖ = 1 := by
      have hp := congrArg Complex.re (vacuum_unit x.F)
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hp
      nlinarith [norm_nonneg x.F.o]
    have hGraph : Graph ((sectors.fock c.hbar).energy.power 1) x.F.o x.F.o := by
      rw [← hF]
      exact hVac
    simpa only [hVacNorm, mul_one] using
      hNear hf𝒻 hW𝒻 (weight_truncation_sub_zero_valid L hf𝒻 hW𝒻) hGraph
  exact (add_le_add hMoved hFresh).trans_eq (by ring)

end Calibration

section Selected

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

/-- The two comoving labels of the literal preparations have a common weighted price on a
compact date set at the selected prior stage. -/
theorem RegisteredPair.selectedReceiverComovingLabels
    (i : Bool) (n : ℕ) {K : Set ℝ} (hK : IsCompact K) (j : ℕ) :
    ∃ H ≥ (0 : ℝ), ∀ a ∈ K, ∀ {R : ℝ}, 1 ≤ R →
      let f := toAmp units ((B.pair.ref i).evolution.y a)
      let g := calibrationComovingMovedLabel (T₀ i a n) R
      Amplitude f ∧ Amplitude g ∧
      Amplitude (weightAmp (labelWeight j) f) ∧ Amplitude (weightAmp (labelWeight j) g) ∧
      normAmp (weightAmp (labelWeight j) f) + normAmp (weightAmp (labelWeight j) g) ≤ H := by
  let A := (B.pair.ref i).evolution
  let v := registeredSelectedScaleDirection B i
  obtain ⟨X, hX, hMacro⟩ := continuation_compact_macroLabelNorm A hK j
  obtain ⟨Y, hY, hYNorm⟩ := (registeredSelectedScaleDirection_spec B i).2 K hK j
  obtain ⟨V, hV, hVelocity⟩ := continuation_compact_scaleLabelNorm A hK v
    (fun a => registeredSelectedScaleGen B i a n)
    (fun a => registeredSelectedScaleSmooth B i a n) j hY hYNorm
  obtain ⟨U, hU, hInverse⟩ :=
    (show ∃ U ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (Geometry.prior.count n),
      xNorm 6 (toEnergy units ((A.tangent a Geometry.prior.date).inverse (Geometry.prior.e j))) ≤ U ∧
      xNorm 6 (toEnergy units ((A.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e j))) ≤ U from by
      obtain ⟨E, hE, C, hC, hPrice⟩ :=
        (Geometry.Dirichlet.compact_inverse_prior A Geometry.prior n hK).2 6
      exact ⟨E, hE, fun a ha j => (hPrice a ha j).1⟩)
  obtain ⟨L, hL, C, hC, Z, hZ, hPrice⟩ :=
    RegisteredPair.selectedReceiverCovariancePrice B reg h i n hK hU hInverse
  let M := C * ((Geometry.prior.count n : ℝ) *
    (1 + (2 + (Geometry.prior.count n : ℝ) * L ^ 2) * U) ^ 2) / 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨2 * X + M * V, by positivity, ?_⟩
  intro a ha R hR f g
  let T := T₀ i a n
  let μ := multiplier T.diff T.mass
  have hv : T.velocity = v a := (RegisteredPair.selectedReceiverControls_spec B reg h i a n).2.2.1
  have hμ : |μ| ≤ M := (hPrice a ha).1
  have hf : Amplitude f := (A.lift a).2.2.1
  have hfW : Amplitude (weightAmp (labelWeight j) f) := continuation_macro_labelWeight A a j
  have hvAmp : Amplitude (v a) := (registeredSelectedScaleGen B i a n).1
  have hvW : Amplitude (weightAmp (labelWeight j) (v a)) := continuation_scale_labelWeight A a
    (registeredSelectedScaleGen B i a n) (registeredSelectedScaleSmooth B i a n) j
  let d : Amp := (R⁻¹ ^ 2) • (μ • v a)
  have he : g = f + d := by simp only [g, f, d, μ, T, calibrationComovingMovedLabel, hv]
  have hd : Amplitude d := by
    change Amplitude (((R⁻¹ ^ 2 : ℝ) : ℂ) • ((μ : ℂ) • v a))
    exact amplitude_smul _ (amplitude_smul _ hvAmp)
  have hdW : Amplitude (weightAmp (labelWeight j) d) := by
    change Amplitude (weightAmp _ (((R⁻¹ ^ 2 : ℝ) : ℂ) • ((μ : ℂ) • v a)))
    rw [weighted_amp_smul, weighted_amp_smul]
    exact amplitude_smul _ (amplitude_smul _ hvW)
  have hdN : normAmp (weightAmp (labelWeight j) d) ≤ M * V := by
    change normAmp (weightAmp _ (((R⁻¹ ^ 2 : ℝ) : ℂ) • ((μ : ℂ) • v a))) ≤ _
    rw [weighted_amp_smul, weighted_amp_smul, normAmp_smul_eq (amplitude_smul _ hvW),
      normAmp_smul_eq hvW, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have hRinv : R⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
    have hNorm : 0 ≤ normAmp (weightAmp (labelWeight j) (v a)) := Real.sqrt_nonneg _
    calc
      _ ≤ 1 * (M * V) :=
        mul_le_mul hRinv (mul_le_mul hμ (hVelocity a ha) hNorm hM) (by positivity) zero_le_one
      _ = _ := one_mul _
  rw [he]
  refine ⟨hf, amplitude_add hf hd, hfW, ?_, ?_⟩
  · rw [weighted_amp_add]
    exact amplitude_add hfW hdW
  · rw [weighted_amp_add]
    have hF := hMacro a ha
    have hg := normAmp_add_bound hfW hdW
    linarith

/-- Uniform rapid replacement of the actual moved and fresh macroscopic
Weyl letters. The same carrier is chosen before the error order and retains
the exact original unloaded state at every admitted radius. -/
theorem RegisteredPair.selectedReceiverNativeReplacement
    (i : Bool) (n : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    let x := finalCut family p o
    ∃ κ : ∀ a, Density (fockCarrier x.F (carrier (T₀ i a n).diff)),
      ∀ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
        let s₀ := RegisteredPair.selectedReceiverRecentering B reg h i a n R
        let ρ := installCarrierDensity x.F (carrier (T₀ i a n).diff) (κ a) (length c R)
        SameState (calibrationUnloaded (T₀ i a n) R s₀) ρ ∧
        calibrationNativeTruncationError (T₀ i a n) (lateShear c) completedSectors whiteBasis
          R s₀ ρ 1 1 ≤ C * (length c R)⁻¹ ^ N := by
  intro x
  let K' : Bool → Set ℝ := fun _ => K
  have hK' : ∀ i, IsCompact (K' i) := fun _ => hK
  have hInverse (j : ℕ) : ∃ X ≥ (0 : ℝ), ∀ b a, a ∈ K' b →
      ∀ l : Fin (Geometry.prior.count n),
      xNorm j (toEnergy units (((B.pair.ref b).evolution.tangent a Geometry.prior.date).inverse
        (Geometry.prior.e l))) ≤ X ∧
      xNorm j (toEnergy units (((B.pair.ref b).evolution.tangent a Geometry.prior.date).inverse
        (Complex.I • Geometry.prior.e l))) ≤ X := by
    choose U hU V hV hBound using fun b =>
      (Geometry.Dirichlet.compact_inverse_prior (B.pair.ref b).evolution
        Geometry.prior n (hK' b)).2 j
    let X := max (U false) (U true)
    have hMax (b : Bool) : U b ≤ X := by cases b <;> simp [X]
    refine ⟨X, (hU false).trans (hMax false), ?_⟩
    intro b a ha l
    exact ⟨((hBound b a ha l).1.1).trans (hMax b), ((hBound b a ha l).1.2).trans (hMax b)⟩
  obtain ⟨U, hU, hSix⟩ := hInverse 6
  obtain ⟨κ, _, hGraphs⟩ := RegisteredPair.selectedReceiverControlledGraphs B reg h
    K' hK' n hU hSix (fun l => hInverse (2*l+1))
  let I : Unitary x.H x.H := LinearIsometryEquiv.refl ℂ x.H.E
  have hI : GraphControl x.F.energy I := by
    intro t ht
    exact ⟨t, 1, ht, zero_lt_one, fun v => ⟨x.F.energy.power t v, ⟨v.prop, rfl⟩, by rw [one_mul]⟩⟩
  obtain ⟨e, Z, hZ, hGraph⟩ := hGraphs I hI
  have hF : x.F = completedSectors.fock c.hbar := rfl
  obtain ⟨P₁, hP₁, hPull⟩ :=
    calibrationNativeRecenteredGraph_of_prepared (x := x) (lateShear c) completedSectors whiteBasis hF
  obtain ⟨P₂, hP₂, hReplace⟩ :=
    calibrationNativeReplacement_le_of_firstGraph (x := x) (lateShear c) completedSectors whiteBasis hF
  obtain ⟨M₃, hM₃, hComoving₃⟩ :=
    RegisteredPair.selectedReceiverComovingLabels B reg h i n hK 3
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let P₃ := c.length⁻¹ * M₃
  let P₄ := P₁ * (1 + P₃) ^ 7 * (Z * c.length⁻¹ ^ e + 1)
  have hP₃ : 0 ≤ P₃ := by dsimp only [P₃]; positivity
  have hP₄ : 0 ≤ P₄ := by dsimp only [P₄]; positivity
  refine ⟨κ i, fun N => ?_⟩
  let d := 14 + e
  let j := 1 + 20 * (N + d + 2)
  obtain ⟨M₁, hM₁, hComoving₁⟩ :=
    RegisteredPair.selectedReceiverComovingLabels B reg h i n hK 1
  obtain ⟨M, hM, hComoving⟩ :=
    RegisteredPair.selectedReceiverComovingLabels B reg h i n hK j
  let P₅ := c.length⁻¹ * M
  have hP₅ : 0 ≤ P₅ := by dsimp only [P₅]; positivity
  refine ⟨P₂ * P₅ * (P₄ + 1), by positivity, ?_⟩
  intro a ha R hR hL s₀ ρ
  let L := length c R
  let T := T₀ i a n
  let f := toAmp units ((B.pair.ref i).evolution.y a)
  let g := calibrationComovingMovedLabel T R
  let g𝒻 := calibrationReferenceLabel (c := c) R ((B.pair.ref i).evolution.y a)
  let gₘ := g𝒻 + calibrationMoveLabel T R
  let f𝒻 := g𝒻 - calibrationNativeTruncatedLabel L g𝒻
  let fₘ := gₘ - calibrationNativeTruncatedLabel L gₘ
  have hLp := zero_lt_one.trans_le hL
  have hRp := zero_lt_one.trans_le hR
  have hR₀ := hRp.le
  have hMove : gₘ = R • dilate L g := calibrationMovedLabel_eq_comovingDilation T hRp
  have hFresh : g𝒻 = R • dilate L f := rfl
  obtain ⟨hf, hg, hf₃, hg₃, hNorm₃⟩ := hComoving₃ a ha hR
  obtain ⟨_, _, hf₁, hg₁, _⟩ := hComoving₁ a ha hR
  obtain ⟨_, _, hfJ, hgJ, hNormJ⟩ := hComoving a ha hR
  have hAmpₘ : Amplitude gₘ := by
    rw [hMove]
    exact amplitude_smul (R : ℂ) (dilate_valid hLp hg)
  have hAmp𝒻 : Amplitude g𝒻 := by
    rw [hFresh]
    exact amplitude_smul (R : ℂ) (dilate_valid hLp hf)
  have hMovedEq : gₘ = (R : ℂ) • dilate L g := hMove
  have hgW : Amplitude (weightAmp (labelWeight 3) gₘ) := by
    rw [hMovedEq, weighted_amp_smul]
    exact amplitude_smul _ (labelWeight_dilate_valid 3 hLp hg hg₃)
  have hRLen : R = c.length⁻¹ * L := by dsimp [L, length]; field_simp
  have hLg : normAmp (weightAmp (labelWeight 3) gₘ) ≤ P₃ * L ^ 2 := by
    rw [hMovedEq, weighted_amp_smul, normAmp_smul_eq (labelWeight_dilate_valid 3 hLp hg hg₃),
      Complex.norm_real, Real.norm_of_nonneg hR₀]
    have hNorm : normAmp (weightAmp (labelWeight 3) g) ≤ M₃ :=
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hNorm₃
    have hPow : L ^ (3 / 4 : ℝ) ≤ L := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)
    calc
      _ ≤ R * (L ^ (3 / 4 : ℝ) * normAmp (weightAmp (labelWeight 3) g)) :=
        mul_le_mul_of_nonneg_left (dilate_labelWeightedNorm_le 3 hL hg hg₃) hR₀
      _ ≤ R * (L * M₃) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hPow hNorm (Real.sqrt_nonneg _) hLp.le) hR₀
      _ = _ := by rw [hRLen]; dsimp [P₃]; ring
  obtain ⟨hSame, hReady⟩ := hGraph i a ha hR hL
  obtain ⟨z, _, hz, _, hzN⟩ := hReady 0
  have hzN' : ‖z‖ ≤ Z * R ^ e := (le_add_of_nonneg_right (norm_nonneg _)).trans hzN
  obtain ⟨u, hu, huN⟩ := hPull T R s₀ ρ hAmpₘ hgW z hz
  have hPower : (1 + normAmp (weightAmp (labelWeight 3) gₘ)) ^ 7 ≤ (1+P₃) ^ 7 * L ^ 14 := by
    have hL₂ : 1 ≤ L ^ 2 := one_le_pow₀ hL
    calc
      _ ≤ ((1+P₃) * L^2)^7 := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (by
        rw [add_mul, one_mul]
        exact add_le_add hL₂ hLg) 7
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hZGraph : ‖z‖ + 1 ≤ (Z * c.length⁻¹ ^ e + 1) * L ^ e := by
    rw [hRLen, mul_pow] at hzN'
    rw [add_mul, one_mul]
    exact add_le_add (hzN'.trans_eq (by ring)) (one_le_pow₀ hL)
  have hUN : ‖u‖ ≤ P₄ * L ^ d := by
    refine huN.trans ?_
    calc
      _ ≤ P₁ * ((1+P₃)^7 * L^14) * ((Z * c.length⁻¹ ^ e + 1) * L ^ e) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPower hP₁) hZGraph
          (by positivity) (by positivity)
      _ = _ := by dsimp only [P₄, d]; rw [pow_add]; ring
  obtain ⟨hOmitₘ, hOmitNormₘ⟩ :=
    calibrationNativeWeightedDilationTail_rapid c hL hR₀ hg 1 (N+d) hg₁ hgJ
  obtain ⟨hOmit𝒻, hOmitNorm𝒻⟩ :=
    calibrationNativeWeightedDilationTail_rapid c hL hR₀ hf 1 (N+d) hf₁ hfJ
  rw [← hMove] at hOmitₘ hOmitNormₘ
  rw [← hFresh] at hOmit𝒻 hOmitNorm𝒻
  have hTailₘ : normAmp (weightAmp (labelWeight 1) fₘ) ≤ P₅ * L⁻¹ ^ (N+d) := by
    refine hOmitNormₘ.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hNormJ) (inv_nonneg.mpr hc.le)) (by positivity)
  have hTail𝒻 : normAmp (weightAmp (labelWeight 1) f𝒻) ≤ P₅ * L⁻¹ ^ (N+d) := by
    refine hOmitNorm𝒻.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hNormJ) (inv_nonneg.mpr hc.le)) (by positivity)
  have hTailBound := hReplace T R s₀ ρ hAmpₘ hAmp𝒻 hOmitₘ hOmit𝒻 u hu
  refine ⟨hSame, hTailBound.trans ?_⟩
  have hCancel : L⁻¹ ^ d * L ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hLp.ne', one_pow]
  have hCoeff : L⁻¹ ^ d ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  have hMoveBound := mul_le_mul hTailₘ hUN (norm_nonneg _) (by positivity : 0 ≤ P₅ * L⁻¹ ^ (N+d))
  have hFreshBound := hTail𝒻.trans (show P₅ * L⁻¹ ^ (N+d) ≤ P₅ * L⁻¹ ^ N by
    rw [pow_add, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hCoeff)
  have hFinal := mul_le_mul_of_nonneg_left (add_le_add hMoveBound hFreshBound) hP₂.le
  refine hFinal.trans_eq ?_
  rw [pow_add]
  calc
    _ = P₂ * ((P₅ * P₄ * L⁻¹ ^ N) * (L⁻¹ ^ d * L ^ d) + P₅ * L⁻¹ ^ N) := by ring
    _ = _ := by rw [hCancel, mul_one]; ring

end Selected

end QG.Scalar.Geometry
