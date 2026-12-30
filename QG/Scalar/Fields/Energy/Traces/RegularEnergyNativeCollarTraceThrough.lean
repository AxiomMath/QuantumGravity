import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarRegisteredThrough
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceGerm
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceGrowth

/-! Apply the full-strip registration to the actual gated high-band inputs. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Canonical.ClockMargins
open ScalarModel.BH (Schedule activation e₀ r units)
open QG.Scalar.Integration
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

variable {s : Schedule}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same fitted and reference labels admitted by the original gate give
the literal translated integral germ after the original `P⁺` cutoff. -/
theorem registeredTrace_installed_germThrough {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {V : RegisteredFractionInstallation a s} {F : ℕ → Amp → ℝ}
    {order : ℕ} (B : NativeCollarInstallationThrough order a V F) (P : FittedPath s a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy V.stage F) :
    ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
      ∀ (f : Bool) (v : E) (rep : E → Amp),
        let S := V.stage j
        let u := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        rep v = registeredTrace_highBand (s.band j) u →
        ∀ Q : Space3 → E →L[ℝ] NativeCollarEnergySpace S,
          (∀ w y, Q y w = nativeCollarProjectedLabel S (DS.translate y (rep w))) →
          (∃ K : ℝ, ∀ y, ‖Q y‖ ≤ K) →
          Continuous (fun y => Q y v) →
          (fun w => ∫ y : Space3, (regularEnergyProbePower S.probe (DS.translate y (rep w))) ^ 2 *
            B.extension j (Q y w)) =ᶠ[𝓝 v]
          fun w => ∫ y : Space3, (regularEnergyProbePower S.probe (DS.translate y (rep w))) ^ 2 *
            regularEnergyLocalQuotient S.probe S.cutoff (F j) (regularEnergyNativeFree S)
              (S.project (DS.translate y (rep w))) := by
  obtain ⟨j₀, h₀⟩ := B.fullGerm P hP
  obtain ⟨j₁, h₁⟩ := eventually_atTop.mp ((s.slow s.band (by simp)).1.eventually_ge_atTop 2)
  refine ⟨max j₀ j₁, fun i => ?_⟩
  filter_upwards [h₀ i] with R hR t ht j hj hGate f v rep S u hRep Q hQEq hQ hCont
  obtain ⟨hIn, hExt⟩ := hR t ht j ((le_max_left _ _).trans hj) hGate f
  obtain ⟨K, hK⟩ := hQ
  refine registeredTrace_native_integral_germ S (V.modes j) (h₁ j ((le_max_right _ _).trans hj))
    (B.extension j) (F j) u v rep hRep Q hQEq hK hCont ?_ hIn hExt
  intro p hp
  have h := B.inactive j 0 (Nat.zero_le order) p hp
  have he := congrArg (fun L : NativeCollarEnergySpace S [×0]→L[ℝ] ℝ => L (fun i => Fin.elim0 i)) h
  simpa only [iteratedFDeriv_zero_apply, zero_apply] using he

/-- The bound for the complete finite expansion on the installed bank,
with the radius of the deterministic energy ball supplied independently. -/
theorem registeredTrace_installed_second_price_subpower {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {V : RegisteredFractionInstallation a s} {F : ℕ → Amp → ℝ}
    {order : ℕ} (B : NativeCollarInstallationThrough order a V F) {M : ℕ → ℝ} (hM : subpower atTop r M 0) :
    let A (j : ℕ) := (1 + Real.sqrt ((2 * Real.pi) ^ (3 : ℕ))) * registeredTraceProbePrice (V.stage j) +
      (3 + (2 * units.hbar) * s.band j)
    let J₄ (j : ℕ) := B.price j 0 + B.price j 1 + B.price j 2 + B.price j 3 + B.price j 4
    subpower atTop r (fun j => registeredTracePolynomial 2 ((V.stage j).count : ℝ)
      (2 * ((V.stage j).modes.d : ℝ)) (M j) (A j) (J₄ j)) 0 := by
  intro A J₄
  have hN : subpower atTop r (fun j => ((V.stage j).count : ℝ)) 0 := by
    apply tubeRatio_subpower_of_paid_le B.profileSlow
    exact .of_forall fun j => ⟨Nat.cast_nonneg _, (registeredTraceProbePrice_bound (V.stage j)).1⟩
  have hd := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) V.rank
  have hA : subpower atTop r A 0 :=
    tubeRatio_subpower_add (tubeRatio_subpower_mul (tubeRatio_subpower_const _) B.profileSlow)
      (tubeRatio_subpower_add (tubeRatio_subpower_const 3)
        (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (s.slow s.band (by simp)).2.1))
  have hJ : subpower atTop r J₄ 0 :=
    tubeRatio_subpower_add (tubeRatio_subpower_add (tubeRatio_subpower_add
      (tubeRatio_subpower_add (B.slow 0) (B.slow 1)) (B.slow 2)) (B.slow 3)) (B.slow 4)
  exact registeredTrace_polynomial_subpower 2 hN hd hM hA hJ

end QG.Scalar.Fields
