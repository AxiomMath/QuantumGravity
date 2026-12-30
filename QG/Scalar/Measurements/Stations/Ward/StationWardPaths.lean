import QG.Scalar.Measurements.Stations.Ward.StationWardVelocity
import QG.Scalar.Measurements.Stations.Ward.StationWardComplexVelocity
import QG.Scalar.Measurements.Stations.Ward.StationWardDriven
import QG.Scalar.Measurements.Stations.Ward.StationWardForceEnergy

/-! Complex loaded paths controlled by the driven energy. -/

open Filter MeasureTheory QG.ScalarModel.Null
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardPaths {T b : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : ℝ × ℝ → ℝ} (cut : StationWaveWindow 0 T b ψ) :
    ∃ D > (0:ℝ), ∀ {h : ℝ}, h < b →
    ∀ (J : Finset ModeIndex) (Y Z : ModeIndex → ℝ × ℝ → ℝ)
      (w : ModeIndex → ℝ × ℝ → ℂ) (F : ModeIndex → ℝ → Lp ℂ 2 (volume : Measure ℝ)),
    (∀ j, Continuous (w j)) → (∀ j t, ⇑(F j t) =ᵐ[volume] fun r => w j (t,r)) →
    (∀ j, StationWardDriven b h (Y j)) → (∀ j, StationWardDriven b h (Z j)) →
    ∃ P Q : ModeIndex → ℝ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ j, Continuous (Q j) ∧ (∀ t, HasDerivAt (P j) (Q j t) t) ∧
        P j 0 = 0 ∧ P j T = 0) ∧
      (∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖Q j t‖^2) ≤
        D * ((∑ j ∈ J, stationWardDriveCost b (Y j)) +
          ∑ j ∈ J, stationWardDriveCost b (Z j)) ∧
      ∀ j, (∫ t in (0:ℝ)..T, (⟪P j t,F j t⟫_ℂ).im) =
        ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
          Y j (t,r) * stationWaveLoad ψ (Complex.im ∘ w j) (t,r) -
          Z j (t,r) * stationWaveLoad ψ (Complex.re ∘ w j) (t,r) := by
  obtain ⟨D, hD, hVelocity⟩ := stationWardVelocity ht hb cut
  refine ⟨2 * D, mul_pos two_pos hD, ?_⟩
  intro h hh J Y Z w F hw hF hy hz
  have realVelocity {A : ModeIndex → ℝ × ℝ → ℝ}
      (hA : ∀ j, StationWardDriven b h (A j)) (j : ModeIndex) :=
    hVelocity (A j) (hA j).regular (fun t ht => ((hA j).axis t ht).2)
      ((hA j).continuous (ht.trans hb) hh).1 ((hA j).continuous (ht.trans hb) hh).2
  choose U V _hU hV hUDeriv hUZero hUEnd hULoad hVCost using realVelocity hy
  choose W X _hW hX hWDeriv hWZero hWEnd hWLoad hXCost using realVelocity hz
  obtain ⟨P, Q, hQ, hCost, hPair⟩ :=
    stationWardComplexVelocity ht hb cut J Y Z w F hw hF U V W X
      (fun j => ⟨hV j, hUDeriv j, hUZero j, hUEnd j, hULoad j⟩)
      (fun j => ⟨hX j, hWDeriv j, hWZero j, hWEnd j, hWLoad j⟩)
  refine ⟨P, Q, hQ, hCost.trans ?_, hPair⟩
  calc
    _ ≤ 2 * ((∑ j ∈ J, D * stationWardDriveCost b (Y j)) +
      ∑ j ∈ J, D * stationWardDriveCost b (Z j)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum fun j _ => hVCost j)
        (Finset.sum_le_sum fun j _ => hXCost j)) zero_le_two
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_assoc]

end QG.Scalar.Measurements.Stations
