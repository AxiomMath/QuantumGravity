import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingRestored

/-! The fixed-degree Cartesian exterior bound supplies the original
number-graph integral with its exact weight. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalFillingGraph

open PhysicalFillingExterior (exteriorShell exteriorMass positionCoefficient fillingPositionWave)
open PhysicalHardShellTranslation (positionWave_zero_of_ae)
open PhysicalFillingRestored (integrable_of_energy)
open PhysicalFillingWindowTransfer (wave_off_of_supported)
open QG.Canonical.BodyPlacement (Supported)

variable {c : Constants} (x : Realized c)

/-- The physical Cartesian exterior mass of the one occupied sector
contributes exactly the original number-graph weight. -/
theorem graph_witness (v : x.H.E) {n : ℕ} {E : ℝ}
    (hv : Supported x v (fun m k _ => m = n ∧ Body.energy c k ≤ E))
    (aperture : ℝ) (l : ℕ) :
    ∃ z : ∀ m, Spins m → Shell m → ℂ,
      (∀ m σ, positionWave c (fun k => x.F.wave m v k σ) (z m σ)) ∧
      (∑' m, ∫⁻ y in exteriorShell m aperture,
        ∑ σ, ENNReal.ofReal ((1+(m:ℝ))^(2*l)*‖z m σ y‖^2)) =
          ENNReal.ofReal ((1+(n:ℝ))^(2*l)) * exteriorMass aperture (positionCoefficient x n v) := by
  let z (m : ℕ) (σ : Spins m) : Shell m → ℂ :=
    if m = n then positionCoefficient x m v σ else 0
  have hInt (σ : Spins n) : Integrable (fun k => x.F.wave n v k σ) :=
    integrable_of_energy x ((hv n).mono fun _ hk j hNZ => (hk j hNZ).2) σ
  have hOff := wave_off_of_supported x hv (fun _ _ _ h => h.1)
  refine ⟨z, ?_, ?_⟩
  · intro m σ
    by_cases hm : m = n
    · subst m
      rw [show z n σ = positionCoefficient x n v σ from ite_eq_left rfl]
      exact fillingPositionWave x n v σ (hInt σ)
    · rw [show z m σ = 0 from ite_eq_right hm]
      exact positionWave_zero_of_ae ((hOff m hm).mono fun _ hk => congrFun hk σ)
  · rw [tsum_eq_single n]
    · simp only [z, ite_eq_left rfl, ENNReal.ofReal_mul (by positivity : 0 ≤ (1+(n:ℝ))^(2*l)),
        ← Finset.mul_sum, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, exteriorMass]
      congr 1
      apply lintegral_finsetSum'
      intro σ _
      obtain ⟨_, _, hPos, _, _⟩ := fillingPositionWave x n v σ (hInt σ)
      exact (hPos.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).ennreal_ofReal.restrict
    · intro m hm
      simp [z, hm]

end QG.Scalar.Microscopic.PhysicalFillingGraph
