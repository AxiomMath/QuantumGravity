import QG.Scalar.Integration.Calibration.RegisteredFractionTube
import QG.Scalar.Geometry.CalibrationNative.NativePhysicalHeatMiddle
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! Install the translated corrected middle and the sharp physical probe legs in the
existing high clock with the prescribed quadratic count taper. -/

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Recognition
open QG.Canonical.BH (FittedPath)
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeAntiWickCoherent NativeHeatCorrection NativePairCoherent
open NativePhysicalHeatMiddle NativeCountPair NativeTranslatedPairFit
open private tubeRatio_subpower_add tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
  {a : QG.Canonical.BH.Pair J}

private structure CorrectedFractionPair (x : Realized c) {s : Schedule} {j : ℕ}
    (D : Stage s j) (B : MeshSpace D.modes → ℝ) (M₀ M₂ : ℝ) where
  middle : Op x.H
  legs : RegularCutPairAnalysis x.H (Fin D.count)
  realizes : CountPairRealizes (NativeAntiWickOperator.sectors x.F)
    (x.F.number.P (Iic ((r j)^3))) (r j)
    (fun i => dilate (length c (r j)) (D.probe i)) legs
  correctedMiddle : ∀ hL : 0 < length c (r j),
    let P := physicalModes D.modes hL
    DS.antiWick ((NativeAntiWickOperator.sectors x.F).fock 1) P
      (fun w => corrected D.modes B (r j)⁻¹ ((r j)⁻¹ • label P w)) middle
  norm_le : ‖middle‖ ≤ M₀ + (r j)⁻¹ ^ 2 * ((D.modes.d : ℝ) / 2 * M₂)
  selfAdjoint : IsSelfAdjoint (fractionPairOperator middle
    (spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar)
    (spatialTranslation_cont _ _) legs)

private def correctedFractionPair (x : Realized c) {s : Schedule} {j : ℕ}
    (D : Stage s j) (B : MeshSpace D.modes → ℝ) (hB : ContDiff ℝ 2 B)
    (hBC : HasCompactSupport B) {M₀ M₂ : ℝ} (hM₀ : ∀ w, ‖B w‖ ≤ M₀)
    (hM₂ : ∀ w, ‖iteratedFDeriv ℝ 2 B w‖ ≤ M₂) : CorrectedFractionPair x D B M₀ M₂ :=
  Classical.choice <| by
    have hr : 0 < r j := by unfold r; positivity
    have hL : 0 < length c (r j) := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
    obtain ⟨M, Z, A, hM, hNorm, hA, rfl, hAdj⟩ :=
      exists_corrected_pair x.F D hL hr (pow_nonneg hr.le 3) B hB hBC hM₀ hM₂
    exact ⟨⟨M, A, hA, fun _ => hM, hNorm, hAdj⟩⟩

variable (d : QG.Canonical.BH.HighClock x f J)
  {P : FittedPath d.s a} {S : ∀ j, Stage d.s j}

private def stageFractionPair (Z : RegisteredFractionExtension P S)
    (hTwo : ∀ j, ContDiff ℝ 2 (Z.symbol j))
    (hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (Z.symbol j) w‖ ≤ Z.price j 2) (j : ℕ) :
    CorrectedFractionPair x (S j) (Z.symbol j) (Z.price j 0) (Z.price j 2) :=
  correctedFractionPair x (S j) (Z.symbol j) (hTwo j) (Z.support j)
    (fun w => by simpa only [norm_iteratedFDeriv_zero] using Z.bound j 0 (Nat.zero_le _) w)
    (hSecond j)

private def scaledFraction {s : Schedule} {j : ℕ} {D : Stage s j}
    {B : MeshSpace D.modes → ℝ} {M₀ M₂ : ℝ} (pair : CorrectedFractionPair x D B M₀ M₂) :
    Op x.H :=
  ((length c (r j))^3)⁻¹ • fractionPairOperator pair.middle
    (spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar)
    (spatialTranslation_cont _ _) pair.legs

/-- The physical translated pair before the outer two smooth count windows. -/
def registeredFractionCore (Z : RegisteredFractionExtension P S)
    (hTwo : ∀ j, ContDiff ℝ 2 (Z.symbol j))
    (hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (Z.symbol j) w‖ ≤ Z.price j 2)
    (j : ℕ) : Op x.H :=
  scaledFraction (stageFractionPair d Z hTwo hSecond j)

/-- The count window and the translated fraction are installed in the original
clock. The energy form, clock generator and entry use the original data. -/
def registeredFractionClock (count : Plateau) (Z : RegisteredFractionExtension P S)
    (hTwo : ∀ j, ContDiff ℝ 2 (Z.symbol j))
    (hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (Z.symbol j) w‖ ≤ Z.price j 2) :
    QG.Canonical.BH.HighClock x f J :=
  let M := registeredFractionCore d Z hTwo hSecond
  let T j := count.window x.F.number j ((r j)^2)
  { d with
    data := { d.data with
      windows := { d.data.windows with
        counts := count
        Z := fun j => T j * M j * T j
        fraction := fun j => by
          have hM : IsSelfAdjoint (M j) :=
            IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial _))
              (stageFractionPair d Z hTwo hSecond j).selfAdjoint
          have hT := (plateauWindow_spec count x.F.number j ((r j)^2)).1
          exact ⟨hM.conjugate_self hT, fun _ => ⟨M j, hM, rfl⟩⟩ } } }

private theorem correctedFractionMiddle_subpower (Z : RegisteredFractionExtension P S)
    (hTwo : ∀ j, ContDiff ℝ 2 (Z.symbol j))
    (hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (Z.symbol j) w‖ ≤ Z.price j 2)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0) :
    subpower atTop r (fun j => ‖(stageFractionPair d Z hTwo hSecond j).middle‖) 0 := by
  have hSlow := tubeRatio_subpower_add (Z.slow 0) (tubeRatio_subpower_mul hRank (Z.slow 2))
  intro ε hε
  filter_upwards [hSlow ε hε] with j hj
  have hr : 1 ≤ r j := by
    unfold r
    exact one_le_pow₀ (by norm_num)
  have hInv : (r j)⁻¹ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans hr))
      (inv_le_one_of_one_le₀ hr) 2
  let p := stageFractionPair d Z hTwo hSecond j
  rw [abs_of_nonneg (norm_nonneg _)]
  have hCorrection : (r j)⁻¹ ^ 2 * (((S j).modes.d : ℝ) / 2 * Z.price j 2) ≤
      (S j).modes.d * (Z.price j 2 : ℝ) := calc
    _ ≤ 1 * (((S j).modes.d : ℝ) / 2 * Z.price j 2) :=
      mul_le_mul_of_nonneg_right hInv (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by norm_num))
        (NNReal.coe_nonneg _)
  have hNorm : ‖p.middle‖ ≤
      (Z.price j 0 : ℝ) + (S j).modes.d * (Z.price j 2 : ℝ) :=
    p.norm_le.trans (add_le_add (le_refl _) hCorrection)
  exact hNorm.trans ((le_abs_self _).trans hj)

/-- The installed family supplies the three operator premises of the native
coherent-jet theorem with subpower middle norms on the same choice. -/
theorem registeredFractionClock_realizes (count : Plateau) (Z : RegisteredFractionExtension P S)
    (hTwo : ∀ j, ContDiff ℝ 2 (Z.symbol j))
    (hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (Z.symbol j) w‖ ≤ Z.price j 2)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0) :
    let d' := registeredFractionClock d count Z hTwo hSecond
    ∃ (M : ℕ → Op x.H) (A : ∀ j, RegularCutPairAnalysis x.H (Fin (S j).count)),
      (∀ j,
        CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3)))
          (r j) (fun i => dilate (length c (r j)) ((S j).probe i)) (A j)) ∧
      (∀ j (hL : 0 < length c (r j)),
        let P := physicalModes (S j).modes hL
        DS.antiWick ((NativeAntiWickOperator.sectors x.F).fock 1) P
          (fun w => corrected (S j).modes (Z.symbol j) (r j)⁻¹ ((r j)⁻¹ • label P w))
          (M j)) ∧
      (∀ j,
        let T := d'.data.windows.counts.window x.F.number j ((r j)^2)
        let U := spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar
        d'.data.windows.Z j = T * (((length c (r j))^3)⁻¹ •
          fractionPairOperator (M j) U (spatialTranslation_cont _ _) (A j)) * T) ∧
      (∀ j,
        let U := spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar
        registeredFractionCore d Z hTwo hSecond j = ((length c (r j))^3)⁻¹ •
          fractionPairOperator (M j) U (spatialTranslation_cont _ _) (A j)) ∧
      subpower atTop r (fun j => ‖M j‖) 0 := by
  let pair := stageFractionPair d Z hTwo hSecond
  exact ⟨fun j => (pair j).middle, fun j => (pair j).legs, fun j => (pair j).realizes,
    fun j => (pair j).correctedMiddle, fun _ => rfl, fun _ => rfl,
    correctedFractionMiddle_subpower d Z hTwo hSecond hRank⟩

end QG.Scalar.Integration
