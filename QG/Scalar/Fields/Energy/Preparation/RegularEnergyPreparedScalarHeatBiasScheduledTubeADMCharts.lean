import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMBounds
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedSymbolMeasurable

/-! ADM prices and radius bounds on the installed activation charts. -/

noncomputable section

open Set
open scoped ContDiff Nat

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeCoefficientPlacedCover
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

/-- For each depth and reference, choose the ADM extension price before
the stage and its mesh. Its zeroth-order price and the installed positive
mass floor place the greatest sphere in an annulus for all coefficients. -/
theorem regularHeatScheduledTube_activation_ADM_radius_price {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (k : ℕ) :
    ∃ ε C : ℕ → Bool → ℝ, (∀ n i, 0 < ε n i ∧ 0 ≤ C n i) ∧
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
        ∀ {R₀ : ℝ}, 0 < R₀ → ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
          regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1 →
        ∀ {X ρ lower B : ℝ}, 0 < lower → 0 ≤ B →
        let I := placedCoefficients S (regularHeatScheduledTubeReference a γ) X ρ
        let Y (p : Coeff S) := dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum S p))
        (∀ p ∈ I, amplitude S p ∈ S.tube ∧ lower ≤ adm S p ∧
          xNorm 6 (Y p - referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
        ContDiffOn ℝ k (fun p => coordinates 6 (Y p)) I →
        (∀ m, 1 ≤ m → m ≤ k → ∀ p ∈ I,
          ‖iteratedFDeriv ℝ m (fun q => coordinates 6 (Y q)) p‖ ≤ B ^ m) →
        ContDiffOn ℝ k (adm S) I ∧
        (∀ m ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ m (adm S) p‖ ≤
          4 * ((m ! : ℝ) * C (s.m j) γ.val.2.1 * B ^ m)) ∧
        ∀ p ∈ I, radius S p ∈ Ioc (2 * lower) (24 * C (s.m j) γ.val.2.1) := by
  have hNonempty (n : ℕ) (i : Bool) : (regularHeatScheduledTubeSlab a n i).Nonempty := by
    refine ⟨(a.ref i).evolution.launch 8, le_rfl, le_add_of_nonneg_right ?_⟩
    positivity
  choose ε hε C hC hCost using fun n i =>
    regularHeatScheduledTube_compact_ADM_price (a.ref i).evolution isCompact_Icc (hNonempty n i) k
  refine ⟨ε, C, fun n i => ⟨hε n i, hC n i⟩, ?_⟩
  intro s j S hValid R₀ hR₀ γ hDate X ρ lower B hLower hB I Y hNear hCoords hJet
  let i := γ.val.2.1
  have hw : Amplitude (regularHeatScheduledTubeReference a γ) :=
    NativePlaneLocality.amplitude_native (hR₀.trans_le γ.property.1) j
      ((a.ref i).evolution.lift _).2.2.1
  have hOpen : IsOpen I := isOpen_placedCoefficients S hw X ρ
  obtain ⟨hAdm, hPrice⟩ := hCost (s.m j) i ⟨_, hDate⟩ S hValid
    (active_ratio _ _ γ.property.2.1) hOpen (fun p hp => ⟨(hNear p hp).1, (hNear p hp).2.2⟩)
    hCoords hB hJet
  refine ⟨hAdm, hPrice, ?_⟩
  obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
  intro p hp
  have hM : 0 < adm S p := hLower.trans_le (hNear p hp).2.1
  have hSolve := (hLaw _ (hNear p hp).1).2.2.2.2.1
  obtain ⟨hLeft, hRight, _⟩ := regularSolve_outerSixSphere_increasing_ray hSolve hM
  have hUpper : adm S p ≤ 4 * C (s.m j) i := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hM.le, Nat.factorial_zero,
      Nat.cast_one, one_mul, pow_zero, mul_one] using hPrice 0 (Nat.zero_le _) p hp
  exact ⟨(mul_le_mul_of_nonneg_left (hNear p hp).2.1 (by norm_num)).trans_lt hLeft,
    hRight.trans ((mul_le_mul_of_nonneg_left hUpper (by norm_num)).trans_eq (by ring))⟩

end QG.Scalar.Fields
