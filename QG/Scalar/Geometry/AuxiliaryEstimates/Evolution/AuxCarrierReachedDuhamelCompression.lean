import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

/-! The actual divided time-block defect supplied by the cutoff-uniform
bootstrap size and the same coefficient and rate prices as Duhamel. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
/-- The fixed high bootstrap bound pays the discarded lower tail, while
the instantaneous divided acceleration pays the leading retained defect.
The cutoff threshold is selected before the reached state and time. -/
theorem exists_eventually_carrierReachedDuhamel_defect_of_tame {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {m : ℕ} (hm : 3 ≤ m)
    {A A_mass : ℝ} (hA : 1 ≤ A) (hA_mass : 0 ≤ A_mass) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {s : ℕ} (hs : 0 < s) (Q : ℝ) {μ Hmass Cap : ℝ},
    0 < μ → μ ≤ 1 → 0 ≤ Hmass → 0 ≤ Cap →
    C*(A_mass*μ+Hmass*ε^(-3/2 : ℝ)) ≤ 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      {E H : ℝ}, 0 ≤ E → 0 ≤ H →
    let Z := configurationSources s n a u
    let B := cylinderMassSource M s Z
    let C k := normalizedCylinderCoefficient s (coefficientTail P s Z k)
    let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
      (coefficientTail P s Z (.inl (i,b)))
    let v (k : ReducedRate) := cylinderCut n (u (.inr k))
    let T := μ+E+H
    T ≤ Cap →
    u.FourierReal →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s Z →
    (∀ θ x k, reachedConfigurationReadout s n Q θ x a u ∈ eball
      (0 : ReducedComponent → ℝ) (P.radius k)) →
    ‖B‖ < 1 →
      (∃ dB : Axis → CylinderL1,
        (∀ i, ⇑(dB i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i B) ∧
        ((fun p => B (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (B p)) ∧
        (∀ i, ModeConjugateSymmetric (fun l k => dB i (l,k))) ∧
        (∀ t x, ‖(evalMode 0 (fun l k => B (l,k)) t x).re‖ ≤ A_mass*μ) ∧
        (∀ i t x, ‖(evalMode 0 (fun l k => dB i (l,k)) t x).re‖ ≤ A_mass*μ) ∧
        carrierRescaledNorm ε m (fun l k => B (l,k)) ≤ ENNReal.ofReal Hmass ∧
        (∀ i, carrierRescaledNorm ε m (fun l k => dB i (l,k)) ≤ ENNReal.ofReal Hmass)) →
      (∀ k, ModeConjugateSymmetric (carrierCutJetDensity n (u (.inr k))) ∧
        (∀ t x, ‖(evalMode 0 (fun l ξ => v k (l,ξ)) t x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => v k (l,ξ)) ≤ ENNReal.ofReal E) →
      (∀ k, ModeConjugateSymmetric (fun l ξ => C k (l,ξ)) ∧
        (∀ t x, ‖(evalMode 0 (fun l ξ => C k (l,ξ)) t x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => C k (l,ξ)) ≤ ENNReal.ofReal (A*T)) →
      (∀ i b, ModeConjugateSymmetric (fun l ξ => dC i b (l,ξ)) ∧
        (∀ t x, ‖(evalMode 0 (fun l ξ => dC i b (l,ξ)) t x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => dC i b (l,ξ)) ≤ ENNReal.ofReal (A*T)) →
    ∀ j : ReducedComponent,
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      carrierDividedRescaledNorm ε Q m
        (cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f) ≤
          ENNReal.ofReal (D*(μ^2+μ*(E+H))) := by
  obtain ⟨K,J,hK,hJ,hProducts⟩ := exists_carrierReachedDuhamel_products_le P m hm hA
  obtain ⟨C,hC,hDefect⟩ := exists_eventually_carrierReachedDuhamel_defect_le P M hm hA_mass hJ
  refine ⟨C,2*C*A_mass*J+1,hC,by positivity,?_⟩
  intro ε hε hε₁ s hs Q μ Hmass Cap hμ hμ₁ hHmass hCap hSmall
  filter_upwards [hDefect hε hε₁ s Q hμ hHmass (mul_nonneg hJ hCap) hSmall] with n hn
  intro a u E H hE hH Z B C' dC v T hT hu ha hFit hRad hB hMass hV hC' hdC j f
  have hf := (hProducts hs n hε hε₁ Q a u hμ.le hμ₁ hE hH hV hC' hdC j).2.2.2
  have hReal := cylinderReducedAcceleration_fourierReal P s n Q a u hu ha hFit hRad j
  exact hn a u j hE hH hB hMass hReal
    (hf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT hJ))) hf

end QG.Scalar.Geometry.AuxiliaryPrice
