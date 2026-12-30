import QG.Scalar.Measurements.Stations.Ward.StationWardSignals
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Summing the low-frequency estimates for the Green master modes. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Barriers (modes)
open private summable_inverse_degree_four from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

/-- Squaring the degree-two mode estimate gives a summable degree-four
bound and one constant for all marks, cutoffs, and energy orders. -/
theorem stationWardLowModes (A : ℝ) :
    ∃ K > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {a τ b : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      {C : StationRankCone D B θ u v H} {ψ : QuotientPoint → ℝ} {m : ℕ},
    (∀ w : Label, Annular (amplitude c.hbar w) →
      (∀ z : Space3, 1 ≤ ‖z‖ → amplitude c.hbar w z = 0) →
      ∀ Z, C.MasterRead (amplitude c.hbar w) Z → ∀ j : ModeIndex,
      ∀ q ∈ tsupport ψ, 0 < q.2 →
        |Z j q| + |angularSliceDeriv (Z j) q| ≤
          A * xNorm m (energyData c w) / (1+(j.degree:ℝ))^2) →
    C.WardLow ψ m K := by
  let weight (j : ModeIndex) : ℝ := (((j.degree : ℝ) + 1)^4)⁻¹
  have hWeight (j : ModeIndex) : 0 ≤ weight j := by
    dsimp only [weight]
    positivity
  have hSummable : Summable weight := summable_inverse_degree_four
  let total := ∑' j, weight j
  have hTotal : 0 ≤ total := tsum_nonneg hWeight
  refine ⟨total * A^2 + 1, by positivity, ?_⟩
  intro c x e χ hχ a τ b p θ D B H u v C ψ m hRead f hf hSupport
  obtain ⟨w, hw, J₀, R, G, hR, hG, hVariation, V, _⟩ := C.ward f hf
  let Z := fun j q => V.wave true modes j (D.bondi θ b q)
  have hZ : C.MasterRead f Z := ⟨w, hw, J₀, R, G, hR, hG, hVariation, V, rfl⟩
  have hLabel := hRead w (by rwa [hw]) (by simpa only [hw] using hSupport) Z (by rwa [hw])
  refine ⟨Z, hZ, ?_⟩
  intro J q hq hqPos
  let price := xNorm m (toEnergy c f)
  have hPoint (j : ModeIndex) :
      (Z j q)^2 + (angularSliceDeriv (Z j) q)^2 ≤ (A^2 * price^2) * weight j := by
    have hMode :
        |Z j q| + |angularSliceDeriv (Z j) q| ≤ A * price / (1 + (j.degree : ℝ))^2 := by
      simpa only [energyData, hw, price] using hLabel j q hq hqPos
    calc
      _ ≤ (|Z j q| + |angularSliceDeriv (Z j) q|)^2 := by
        nlinarith only [sq_abs (Z j q), sq_abs (angularSliceDeriv (Z j) q),
          mul_nonneg (abs_nonneg (Z j q)) (abs_nonneg (angularSliceDeriv (Z j) q))]
      _ ≤ (A * price / (1 + (j.degree : ℝ))^2)^2 :=
        pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hMode 2
      _ = _ := by
        dsimp only [weight]
        rw [div_pow, mul_pow, ← pow_mul, div_eq_mul_inv, add_comm 1 (j.degree : ℝ)]
  calc
    _ ≤ ∑ j ∈ J, (A^2 * price^2) * weight j := Finset.sum_le_sum fun j _ => hPoint j
    _ = (A^2 * price^2) * (∑ j ∈ J, weight j) := (Finset.mul_sum ..).symm
    _ ≤ (A^2 * price^2) * total :=
      mul_le_mul_of_nonneg_left (hSummable.sum_le_tsum J fun j _ => hWeight j) (by positivity)
    _ = (total * A^2) * price^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end QG.Scalar.Measurements.Stations
