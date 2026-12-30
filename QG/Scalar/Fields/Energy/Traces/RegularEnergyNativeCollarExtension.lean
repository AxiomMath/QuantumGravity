import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalGateGerm
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarScheduledSymbol
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAperture

/-! Compact localization and division in the native energy coordinates. -/

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativeAperture NativePairCoherent
open ScalarModel.BH (Schedule)
open private scheduled_probe_map scheduled_probe_map_apply
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledMultiplier
open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

abbrev NativeCollarEnergySpace (S : Stage s j) :=
  EuclideanSpace ℂ (Fin (Module.finrank ℂ (LinearMap.range (nativeCollarEnergyMap S))))

def nativeCollarDecode (S : Stage s j) : NativeCollarEnergySpace S →L[ℝ] Coeff S :=
  (nativeCollarEnergyCoordinates S).symm.toContinuousLinearMap.restrictScalars ℝ

def nativeCollarProbeRead (S : Stage s j) (x : Space3) :
    NativeCollarEnergySpace S →L[ℝ] (Fin S.count → ℂ) :=
  (scheduled_probe_map S (fun i => DS.translate (-x) (S.probe i))).comp (nativeCollarDecode S)

theorem nativeCollarProbeRead_apply (S : Stage s j) (x : Space3)
    (p : NativeCollarEnergySpace S) (i : Fin S.count) :
    nativeCollarProbeRead S x p i =
      pairAmp (S.probe i) (scalar (DS.translate x (amplitude S (nativeCollarDecode S p)))) := by
  change scheduled_probe_map S (fun i => DS.translate (-x) (S.probe i)) (nativeCollarDecode S p) i = _
  rw [scheduled_probe_map_apply S (fun i => amplitude_translated (S.probes i).1.1 (-x)),
    pairAmp_translate_probe, pair_scalar (S.probes i).2]

def nativeCollarPower (S : Stage s j) (p : NativeCollarEnergySpace S) : ℝ :=
  probePower S.probe (amplitude S (nativeCollarDecode S p))

private theorem nativeCollarPower_eq (S : Stage s j) (p : NativeCollarEnergySpace S) :
    nativeCollarPower S p = ∑ i, ‖nativeCollarProbeRead S 0 p i‖ ^ 2 := by
  unfold nativeCollarPower probePower
  simp only [nativeCollarProbeRead_apply]
  congr 1
  funext i
  have h (z : Amp) : DS.translate 0 z = z := by funext k c; simp [DS.translate, cis]
  rw [h]

/-- Extend the literal quotient on the energy collar of any compact family
of admitted projected labels. The support lies within three collar widths
of that family, so a bound on the centre energy gives an energy support ball.
All the jets through order three vanish at and below the original edge. -/
theorem nativeCollar_quotient_extension (S : Stage s j) (F : Amp → ℝ)
    {K : Set (NativeCollarEnergySpace S)} (hK : IsCompact K) {a d A : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hA : 0 ≤ A)
    (M P : ℕ → ℝ) (hM₀ : ∀ n, 0 ≤ M n) (hP₀ : ∀ n, 0 ≤ P n) :
    let I := thickening (4 * a) K
    let E := regularEnergyNativeFree S
    let v (p : NativeCollarEnergySpace S) := amplitude S (nativeCollarDecode S p)
    let G (p : NativeCollarEnergySpace S) := F (v p) - E (v p)
    let D := aperture S ∘ nativeCollarDecode S
    let Φ := regularHeatNativeMultiplier S ∘ nativeCollarDecode S
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E ∘ v
    let L := regularHeatScheduled_meshOrderPrice
      (Module.finrank ℂ (LinearMap.range (nativeCollarEnergyMap S))) a
    let R := regularHeatScheduledQuotientPrice d A P
    ContDiffOn ℝ 3 G I →
    (∀ p ∈ I, d ≤ D p) →
    (∀ n, 1 ≤ n → n ≤ 3 → ∀ p ∈ I, ‖iteratedFDeriv ℝ n D p‖ ≤ A ^ n) →
    (∀ n ≤ 3, ∀ p ∈ I, ‖iteratedFDeriv ℝ n G p‖ ≤ P n) →
    (∀ n ≤ 3, ∀ p ∈ I, ‖iteratedFDeriv ℝ n Φ p‖ ≤ M n) →
    ∃ B : NativeCollarEnergySpace S → ℝ, ContDiff ℝ 3 B ∧ HasCompactSupport B ∧
      tsupport B ⊆ cthickening (3 * a) K ∧
      (∀ p ∈ K, B =ᶠ[𝓝 p] Q) ∧
      (∀ n ≤ 3, ∀ p, nativeCollarPower S p ≤ S.edge → iteratedFDeriv ℝ n B p = 0) ∧
      ∀ n ≤ 3, ∀ p, ‖iteratedFDeriv ℝ n B p‖ ≤
        regularHeatCutoffExtensionBound L (regularHeatCutoffExtensionBound M R) n := by
  intro I E v G D Φ Q L R hG hFloor hAjet hGjet hMjet
  have hI : IsOpen I := isOpen_thickening
  have hD : ContDiff ℝ 3 D := (aperture_contDiff S 3).1.comp (nativeCollarDecode S).contDiff
  have hΦ : ContDiff ℝ 3 Φ :=
    (regularHeatNativeMultiplier_contDiff S 3).comp (nativeCollarDecode S).contDiff
  obtain ⟨hRatio, hR₀, hR⟩ := regularHeatScheduled_quotient_bound hI hG hD.contDiffOn hd hA
    hFloor P hP₀ hGjet hAjet
  let f := Φ * (fun p => G p / D p)
  have hf : ContDiffOn ℝ 3 f I := hΦ.contDiffOn.mul hRatio
  have hf₀ (n : ℕ) : 0 ≤ regularHeatCutoffExtensionBound M R n :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hM₀ i)) (hR₀ (n - i))
  have hfJet (n : ℕ) (hn : n ≤ 3) (p : NativeCollarEnergySpace S) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ n f p‖ ≤ regularHeatCutoffExtensionBound M R n := by
    have hProduct := norm_iteratedFDerivWithin_mul_le hΦ.contDiffOn hRatio hI.uniqueDiffOn hp
      (n := n) (by exact_mod_cast hn)
    simp only [iteratedFDerivWithin_of_isOpen _ hI hp] at hProduct
    refine hProduct.trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hMjet i (hi'.trans hn) p hp) (by positivity))
      (hR (n - i) ((Nat.sub_le _ _).trans hn) p hp) (norm_nonneg _)
      (mul_nonneg (by positivity) (hM₀ i))
  obtain ⟨χ, hχ, hχc, hχs, hEq, hχJet⟩ := (regularHeatScheduled_meshCutoffsThrough ha 3).2 K hK
  obtain ⟨B, hB, hBc, hBs, hBPlateau, hBZero, hBJet⟩ :=
    regularHeatCutoff_extension_of_profile ha hχ hχc hχs hEq L
      (regularHeatScheduled_meshOrderPrice_nonneg _ ha) hχJet hf _ hf₀ hfJet
  have hQ : f = Q := by
    funext p
    simp only [f, Φ, Q, regularEnergyLocalQuotient, regularEnergyProbePower_eq_stage,
      regularEnergyNormalization_eq_stage, regularHeatNativeMultiplier, Function.comp_apply,
      Pi.mul_apply, aperture, G, D, v, E]
  refine ⟨B, hB, hBc, hBs, ?_, ?_, hBJet⟩
  · intro p hp
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening ha K hp)] with q hq
    exact (hBPlateau (thickening_subset_cthickening _ _ hq)).trans (congrFun hQ q)
  · intro n hn p hp
    have hPowerEq : nativeCollarPower S =
        fun q => ∑ i, ‖nativeCollarProbeRead S 0 q i‖ ^ 2 := funext (nativeCollarPower_eq S)
    have hPower : Continuous (nativeCollarPower S) := by
      rw [hPowerEq]
      exact continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp (nativeCollarProbeRead S 0).continuous).norm).pow 2
    have hQuad (t : ℝ) (q : NativeCollarEnergySpace S) :
        nativeCollarPower S (t • q) = t ^ 2 * nativeCollarPower S q := by
      rw [hPowerEq]
      simp only [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, Finset.mul_sum]
    refine signedLocal_gateExtension_inactive_jet hPower hQuad S.edgePositive ?_ hB hn hp
    intro q hq
    apply hBZero q
    have hcut := S.cutoffStep.2.2.2.1 _ hq
    change Φ q * (G q / D q) = 0
    change S.cutoff (nativeCollarPower S q) / (nativeCollarPower S q) ^ 2 * (G q / D q) = 0
    rw [hcut, zero_div, zero_mul]

end QG.Scalar.Fields
