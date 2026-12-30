import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeExtension
import QG.Scalar.Geometry.CalibrationNative.NativeMeshInputSymbol
import QG.Scalar.Geometry.CalibrationNative.NativePhysicalHeatMiddle

/-! Quantitative extensions of the literal native symbol on the projected
and pre-projection meshes, with exact transport to the physical label. -/

noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativePhysicalHeatMiddle
  NativeAperture NativeMeshInputSymbol NativeRadialRatio NativeRatioExtension
  NativeStageDifferentiation Dirichlet

open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture

variable {s : Schedule} {j : ℕ}

/-- The continuous real-linear map of the installed mesh projection. -/
def regularHeatMeshProjection (S : Stage s j) : MeshSpace S.modes →L[ℝ] Coeff S :=
  (S.mesh.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.comp
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin S.modes.d => ℂ)).toContinuousLinearMap.restrictScalars ℝ)

@[simp] theorem regularHeatMeshProjection_apply (S : Stage s j) (w : MeshSpace S.modes) :
    regularHeatMeshProjection S w = projectCoefficients S w := rfl

/-- The original multiplier of the native area-six ratio. -/
def regularHeatNativeMultiplier (S : Stage s j) (p : Coeff S) : ℝ :=
  let P := probePower S.probe (amplitude S p)
  S.cutoff P / P ^ 2

theorem regularHeatNativeMultiplier_contDiff (S : Stage s j) (k : ℕ) :
    ContDiff ℝ k (regularHeatNativeMultiplier S) := by
  let P (p : Coeff S) := probePower S.probe (amplitude S p)
  have hP : ContDiff ℝ k P := by
    have hPair (i : Fin S.count) (p : Coeff S) :
        pairAmp (S.probe i) (scalar (amplitude S p)) =
          ∑ l, p l * pairAmp (S.probe i) (S.modes.b l) := by
      rw [pair_scalar (S.probes i).2, NativeAperture.amplitude,
        DifferenceProof.pairSumRight _ (fun l _ => amplitude_smul _ (S.modes.valid l)) (S.probes i).1.1]
      simp only [pair_smul_right]
    unfold P probePower
    simp_rw [hPair]
    exact ContDiff.sum fun i _ => ContDiff.norm_sq ℂ
      (ContDiff.sum fun l _ => (contDiff_apply ℝ ℂ l).mul contDiff_const)
  exact (cutoff_div_sq_contDiff S k).comp hP

/-- The two cutoff bounds, with the mesh projection cost between them.
The profiles `M` and `D` bound the original multiplier and ratio, respectively. -/
def regularHeatNativeDerivativePrice (S : Stage s j) (a b : ℝ) (M D : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  let productPrice m :=
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M i * D (m - i)
  let preProjectionPrice m :=
    regularHeatCutoffExtensionPrice (Coeff S) a productPrice m * ‖regularHeatMeshProjection S‖ ^ m
  regularHeatCutoffExtensionPrice (MeshSpace S.modes) b preProjectionPrice n

/-- A compact set of pre-projection labels has a common native symbol with
the given derivative bound. Installed tube membership is used on the
active projected closure. The original multiplier preserves the zeros at
and below the cutoff edge. -/
theorem regularHeatNative_quantitative_symbol (S : Stage s j) (hValid : S.valid)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k : ℕ) (M D : ℕ → ℝ)
    (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    ContDiffOn ℝ k (ratio S) (thickening (4 * a) V) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) →
    (∀ p ∈ V, S.edge < probePower S.probe (amplitude S p) → amplitude S p ∈ S.tube) →
    ∃ B : MeshSpace S.modes → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n B w‖ ≤ regularHeatNativeDerivativePrice S a b M D n) ∧
      (∀ w ∈ U, B w = S.localSymbol (amplitude S (projectCoefficients S w))) ∧
      ∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0 := by
  intro active V hRatio hM hD hTube
  let T := regularHeatMeshProjection S
  have hProj : Continuous (projectCoefficients S) := T.continuous
  have hImage := hU.image hProj
  have hV : IsCompact V :=
    hImage.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono (fun _ h => h.1)) hImage.isClosed)
  let A := thickening (4 * a) V
  have hA : IsOpen A := isOpen_thickening
  let f (p : Coeff S) := regularHeatNativeMultiplier S p * ratio S p
  have hf : ContDiffOn ℝ k f A := (regularHeatNativeMultiplier_contDiff S k).contDiffOn.mul hRatio
  let P (m : ℕ) := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M i * D (m - i)
  have hP₀ (n : ℕ) : 0 ≤ P n := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM₀ i)) (hD₀ _)
  have hPrice (n : ℕ) (hn : n ≤ k) (p : Coeff S) (hp : p ∈ A) :
      ‖iteratedFDeriv ℝ n f p‖ ≤ P n := by
    have hProduct := norm_iteratedFDerivWithin_mul_le (s := A)
      (regularHeatNativeMultiplier_contDiff S k).contDiffOn hRatio hA.uniqueDiffOn hp
      (n := n) (by exact_mod_cast hn)
    have hFull (g : Coeff S → ℝ) (i : ℕ) :
        iteratedFDerivWithin ℝ i g A p = iteratedFDeriv ℝ i g p :=
      iteratedFDerivWithin_of_isOpen i hA hp
    simp only [hFull] at hProduct
    refine hProduct.trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
    have hj' : n - i ≤ k := (Nat.sub_le _ _).trans hn
    refine mul_le_mul ?_ (hD (n - i) hj' p hp) (norm_nonneg _) ?_
    · exact mul_le_mul_of_nonneg_left (hM i hi' p hp) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (hM₀ i)
  obtain ⟨C, hC, _, _, hEqC, hZeroC, hBC⟩ :=
    regularHeatCutoff_extension hV ha k hf P hP₀ hPrice
  let G := C ∘ T
  have hG : ContDiff ℝ k G := hC.comp T.contDiff
  let D' (n : ℕ) := regularHeatCutoffExtensionPrice (Coeff S) a P n * ‖T‖ ^ n
  have hD'₀ (n : ℕ) : 0 ≤ D' n := by
    unfold D' regularHeatCutoffExtensionPrice
    exact mul_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (regularHeatCutoffKernelPrice_nonneg _ _)))
        (hP₀ _)) (pow_nonneg (norm_nonneg _) _)
  have hPriceG (n : ℕ) (hn : n ≤ k) (w : MeshSpace S.modes) :
      ‖iteratedFDeriv ℝ n G w‖ ≤ D' n := by
    change ‖iteratedFDeriv ℝ n (C ∘ T) w‖ ≤ D' n
    rw [T.iteratedFDeriv_comp_right hC w (by exact_mod_cast hn)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n C (T w)‖ * ‖T‖ ^ n := by
        simpa using (iteratedFDeriv ℝ n C (T w)).norm_compContinuousLinearMap_le (fun _ => T)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hBC n hn (T w)) (pow_nonneg (norm_nonneg _) _)
  obtain ⟨B, hB, hCompB, _, hEqB, hZeroB, hBoundB⟩ :=
    regularHeatCutoff_extension hU hb k hG.contDiffOn D' hD'₀ (fun n hn w _ => hPriceG n hn w)
  have hZeroF (p : Coeff S) (hp : probePower S.probe (amplitude S p) ≤ S.edge) : f p = 0 := by
    dsimp only [f, regularHeatNativeMultiplier]
    rw [S.cutoffStep.2.2.2.1 _ hp, zero_div, zero_mul]
  have hZero (w : MeshSpace S.modes)
      (hw : probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge) : B w = 0 :=
    hZeroB w (hZeroC (T w) (hZeroF (T w) hw))
  refine ⟨B, hB, hCompB, hBoundB, ?_, hZero⟩
  intro w hw
  by_cases h : S.edge < probePower S.probe (amplitude S (projectCoefficients S w))
  · have hp : T w ∈ V := subset_closure ⟨w, ⟨hw, h⟩, rfl⟩
    rw [hEqB (self_subset_cthickening (δ := b) U hw)]
    change C (T w) = _
    rw [hEqC (self_subset_cthickening (δ := a) V hp)]
    obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
    exact (hLaw _ (hTube (T w) hp h)).2.2.2.2.2.2.2.2.symm
  · rw [hZero w (le_of_not_gt h), hValid.1 _ (le_of_not_gt h)]

/-- The fourth derivative on the physical mesh carries the same quantitative
price multiplied by the prescribed physical factor (L^{-3}). -/
theorem regularHeatNative_quantitative_physical_symbol (S : Stage s j) (hValid : S.valid)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U) {a b L r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hr : r ≠ 0) (M D : ℕ → ℝ)
    (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    ContDiffOn ℝ 4 (ratio S) (thickening (4 * a) V) →
    (∀ n ≤ 4, ∀ p ∈ thickening (4 * a) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ 4, ∀ p ∈ thickening (4 * a) V, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) →
    (∀ p ∈ V, S.edge < probePower S.probe (amplitude S p) → amplitude S p ∈ S.tube) →
    ∃ B : MeshSpace (physicalModes S.modes hL) → ℝ, ContDiff ℝ 4 B ∧ HasCompactSupport B ∧
      (∀ w, ‖iteratedFDeriv ℝ 4 B w‖ ≤ (L ^ 3)⁻¹ * regularHeatNativeDerivativePrice S a b M D 4) ∧
      ∀ (z : Amp) (x : Space3), label S.modes (DS.translate x z) ∈ U →
        B (r⁻¹ • label (physicalModes S.modes hL) (DS.translate (L • x) (r • dilate L z))) =
          (L ^ 3)⁻¹ * S.localSymbol (S.project (DS.translate x z)) := by
  intro active V hRatio hM hD hTube
  obtain ⟨B, hB, hBC, hBound, hEq, _⟩ :=
    regularHeatNative_quantitative_symbol S hValid hU ha hb 4 M D hM₀ hD₀ hRatio hM hD hTube
  let Bphys (w : MeshSpace S.modes) := (L ^ 3)⁻¹ * B w
  refine ⟨Bphys, hB.const_smul ((L ^ 3)⁻¹), hBC.mul_left, ?_, ?_⟩
  · intro w
    change MeshSpace S.modes at w
    change ‖iteratedFDeriv ℝ 4 (fun u : MeshSpace S.modes => (L ^ 3)⁻¹ • B u) w‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hB.contDiffAt, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (L ^ 3)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hBound 4 le_rfl w) (by positivity)
  · intro z x hx
    change (L ^ 3)⁻¹ * B (r⁻¹ • label (physicalModes S.modes hL)
      (DS.translate (L • x) (r • dilate L z))) = _
    rw [physical_label S.modes hL hr, hEq _ hx]
    rfl

end QG.Scalar.Fields
