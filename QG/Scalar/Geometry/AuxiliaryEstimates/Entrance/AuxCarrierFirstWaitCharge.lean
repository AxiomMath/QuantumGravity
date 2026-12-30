import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceMassSurface

/-! The actual ADM four-vector of the first wait at its entrance. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem carrierFour_norm_le {m : ℝ} {p : Axis → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hm : |m| ≤ A) (hp : ∀ i, |p i| ≤ A) :
    ‖((m,WithLp.toLp 2 p) : Four)‖ ≤ 2 * A := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨hm.trans (by linarith), ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * A)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    ∑ i, ‖p i‖ ^ 2 ≤ ∑ _i : Axis, A ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hp i) _
    _ ≤ (2 * A) ^ 2 := by simp [Axis]; nlinarith [sq_nonneg A]

/-- The first Einstein wait has the same entrance ADM four-vector as the
unlocalized periodic Newton solution and a joint first and second jet cap
across phases and space. The charge is quadratic in the weak scale. -/
theorem eventually_exists_carrierFirstWait_withCharge_andJetCap (c : Constants) {B η δ : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B' ≥ 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      Q ≤ S * Real.log S ^ (1/20 : ℝ) → ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (Z : ℝ → Development),
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S B' a ∧
        S ^ (-1 + δ) < 1 ∧
        (∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p.1 ∈ Icc (-2) 5 →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 2 →
            ‖exteriorD4Word L (carrierField (Z θ) j) p‖ ≤ D) ∧
        ∀ θ,
          Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          developsFrom (Z θ) (-1) c (E.amplitude θ) (a θ) ∧
          (∀ x, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,x) (-1,x)) ∧
          ∃ p : Four, Lab.EndCharge c (Z θ) (-1) p ∧ ‖p‖ ≤ K * weakScale S ^ 2 := by
  obtain ⟨B',hB',hWait⟩ := eventually_exists_carrierFirstWait_withEntrance_andJetCap c hB hη hηδ hδ
  obtain ⟨K,hK,hCharge⟩ := eventually_CarrierEntranceSlice_ADM_charges_of_graph c hB hB'
  refine ⟨B',hB',2 * K,by positivity,?_⟩
  filter_upwards [hWait,hCharge] with S hWait hCharge
  intro Q hSQ hQ d hd
  obtain ⟨a,E,Z,hAux,hGraph,hδS,hJet,hZ⟩ := hWait Q hSQ hQ d hd
  have hSolves : QG.Canonical.solvesCarrier c Q d a Z := fun θ =>
    ⟨E.amplitude θ,(E.slice θ).smooth,E.data θ,E.stationary θ,(hZ θ).2.1⟩
  refine ⟨a,E,Z,hSolves,hAux,hGraph,hδS,hJet,fun θ => ⟨(hZ θ).1,(hZ θ).2.1,(hZ θ).2.2.1,?_⟩⟩
  let m := ∫ x, Energy.bulk c (Energy.data (E.amplitude θ)) (Energy.potentials (a θ)) x
  let P := fun i => -(∫ x, entranceTranslationDensity c (E.amplitude θ) (a θ) i x)
  obtain ⟨hM,hP,hm,hp⟩ := hCharge hd E hGraph θ
  refine ⟨(m,WithLp.toLp 2 P),((hZ θ).2.2.2 _).mpr ⟨hM,hP⟩,?_⟩
  simpa only [mul_assoc] using carrierFour_norm_le (mul_nonneg hK (sq_nonneg _)) hm hp

/-- The first Einstein wait has the same entrance ADM four-vector as the
unlocalized periodic Newton solution. Its size is quadratic in the weak
scale, uniformly in the admitted input, carrier frequency and phase. -/
theorem eventually_exists_carrierFirstWait_withCharge (c : Constants) {B η δ : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B' ≥ 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      Q ≤ S * Real.log S ^ (1/20 : ℝ) → ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (Z : ℝ → Development),
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S B' a ∧
        S ^ (-1 + δ) < 1 ∧ ∀ θ,
          Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          developsFrom (Z θ) (-1) c (E.amplitude θ) (a θ) ∧
          (∀ x, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,x) (-1,x)) ∧
          ∃ p : Four, Lab.EndCharge c (Z θ) (-1) p ∧ ‖p‖ ≤ K * weakScale S ^ 2 := by
  obtain ⟨B',hB',K,hK,hWait⟩ := eventually_exists_carrierFirstWait_withCharge_andJetCap c hB hη hηδ hδ
  refine ⟨B',hB',K,hK,hWait.mono fun _ h Q hSQ hQ d hd => ?_⟩
  obtain ⟨a,E,Z,hSolves,hAux,hGraph,hδS,_,hWait⟩ := h Q hSQ hQ d hd
  exact ⟨a,E,Z,hSolves,hAux,hGraph,hδS,hWait⟩

end QG.Scalar.Geometry.AuxiliaryPrice
