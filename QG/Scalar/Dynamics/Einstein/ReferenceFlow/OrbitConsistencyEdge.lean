import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgePrices
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyCopy

/-! Uniform ordered-to-plateau consistency on the physical lower edges. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay Canonical.CellRegion Canonical.CellFrame QG.Scalar.Laboratory
open Geometry.Dirichlet
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- On a fixed small phase ball, the actual ordered copy approaches the
plateau copy uniformly in the admissible centre and lower edge. -/
theorem orbit_consistency_edge (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, P.controls → 0 < C₀ → 0 < t → t ≤ r → K*t^7 ≤ P.b₀*a^3 →
        Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
        ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
          ∀ (hj : P.first ≤ j) (z : ℝ × ℝ × ℝ), ‖z‖ ≤ 16*a →
            ∀ (y : ↥freeSpace), ‖y‖ ≤ t → ∀ q : ℝ, 1 ≤ q →
              let W := P.words ⟨j, hj⟩
              let w := newtonPhysicalEdge c a (P.start.trans hj)
                (P.lower j hj) (P.upper j hj) (P.widths j hj) y q
              |newtonOrderedCopyValue c a j (b j) W.saturation W.slack z w -
                newtonPlateauCopy c a j W.saturation w| ≤ ε := by
  obtain ⟨r, M, hr, hM, mass⟩ := newton_edge_mass_price c
  obtain ⟨C, hC, gram⟩ := newton_edge_gram_price
  refine ⟨r, 2*M, hr, by positivity, ?_⟩
  intro x U a C₀ m b ℓ d A P t hP hC₀ ht htr hCap hb hℓ ε hε
  have hMassBound : M*t^7 ≤ P.b₀*a^3/2 := by
    rw [mul_assoc] at hCap
    linarith only [hCap]
  let G := C*t^6
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  obtain ⟨J, B, _, compare⟩ := orbit_consistency_copy (c := c) A.a_pos P.positive hC₀ G hG hε
  have hbReal : Tendsto (fun j => (b j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  have hBias : Tendsto (fun j : ℕ => trialOrderedStageBeta a j) atTop (𝓝 0) :=
    (edge_parameters a (tendsto_id : Tendsto (fun j : ℕ => j) atTop atTop)).2
  filter_upwards [eventually_ge_atTop J, hbReal.eventually_ge_atTop B,
    hℓ.eventually_ge_atTop 1, hBias.eventually_le_const ht] with j hJ hB hWidth hβ
  intro hj z hz y hy q hq W w
  have hj₃ := P.start.trans hj
  have hLower := P.lower j hj
  have hUpper := P.upper j hj
  have hWidth₀ := P.widths j hj
  have hβ₀ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
  have hMass : |w.1| ≤ P.b₀*a^3/2 := by
    simp only [w, newtonPhysicalEdge, dite_eq_left hq]
    exact (mass trialProfiles j hj₃ hq (ℓ j) hWidth₀ hWidth
      (j^4-2) hβ₀ hβ htr y hy).1.trans hMassBound
  have hUnit : |w.2.1| ≤ G := by
    simp only [w, newtonPhysicalEdge, dite_eq_left hq]
    simpa only [G, mul_one] using (gram c trialProfiles j hj₃ hq (ℓ j) hWidth₀ hWidth
      (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le) y hy).1
  let weight (k : Space3) := trialReserveWeight j (b j) (omega c 1 k)
  have hWeight : Measurable weight :=
    (trialReserveWeight_measurable j (b j)).comp trialOmega_continuous.measurable
  have hWeightBound (k : Space3) : |weight k| ≤ (b j : ℝ)⁻¹ := by
    have h := trialReserveWeight_bound hj₃ hLower hUpper (omega c 1 k)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hReserve : |w.2.2| ≤ (b j : ℝ)⁻¹*G := by
    simp only [w, newtonPhysicalEdge, dite_eq_left hq]
    calc
      _ ≤ C * (b j : ℝ)⁻¹ * t^6 :=
        (gram c trialProfiles j hj₃ hq (ℓ j) hWidth₀ hWidth hWeight hWeightBound y hy).1
      _ = _ := by dsimp only [G]; ring
  exact compare j hJ (b j) hB W (hP ⟨j, hj⟩) z w hz hMass hUnit hReserve

end QG.Scalar.Dynamics.Einstein
