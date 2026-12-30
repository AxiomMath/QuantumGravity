import QG.Scalar.Measurements.Survey.Rim.PilotRimTimeJets
import QG.Scalar.Measurements.Survey.Rim.PilotRimTimePair

/-! The time Hessian of the actual returned rim skew. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations Set
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
open scoped InnerProductSpace

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotRimTime (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ d > 0, ∃ R ≥ (1:ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), Canonical.Regular e [(P.z θ.val,-P.time)] →
    xNorm 6 (energyData c (P.z θ.val)) ≤ d →
    ∀ {f : Amp}, Amplitude f → SmoothEnergy (toEnergy c f) →
    ∀ {M K : ℝ}, 0 ≤ M → 1 ≤ K → normAmp f ≤ M →
    (∀ m : ℕ, m ≤ 2 → xNorm m (toEnergy c f) ≤ M * K^m * Real.sqrt K) →
    let g := fun s => (S [(P.z θ.val,s)]).inverse f
    let q := fun p : ℝ × ℝ => (pairAmp (g p.1) (g p.2)).im
    ∀ p ∈ Ioo (-P.time) P.time ×ˢ Ioo (-P.time) P.time,
      DifferentiableAt ℝ q p ∧ DifferentiableAt ℝ (fderiv ℝ q) p ∧
        ‖fderiv ℝ (fderiv ℝ q) p‖ ≤ R*M^2*K^2 := by
  obtain ⟨d,hd,C,hC,hJets⟩ := pilotRimTime_boundedJets hF
  let R := 4*C^2
  have hC₀ := zero_le_one.trans hC
  have hR : 1 ≤ R := (one_le_pow₀ hC).trans (le_mul_of_one_le_left (sq_nonneg C) (by norm_num))
  refine ⟨d,hd,R,hR,?_⟩
  intro χ b H P θ hRegular hSize f hf hs M K hM hK hfM hGraph g q
  obtain ⟨v₂,hJet⟩ := hJets θ hRegular hSize hf hs
  let I := Ioo (-P.time) P.time
  let U := fun s => S [(P.z θ.val,s)]
  let v₁ := fun s => stationInverseVelocity F (energyData c (P.z θ.val)) U s f
  let g₀ := fun t => ampLp (g t)
  let g₁ := fun t => ampLp (v₁ t)
  let g₂ := fun t => ampLp (v₂ t)
  have d₀ (t : ℝ) (ht : t ∈ I) : HasDerivAt g₀ (g₁ t) t := (hJet t ht).2.1
  have d₁ (t : ℝ) (ht : t ∈ I) : HasDerivAt g₁ (g₂ t) t := (hJet t ht).2.2.1
  have h₀ (t : ℝ) (ht : t ∈ I) : ‖g₀ t‖ ≤ C*M :=
    (hJet t ht).2.2.2.1.trans (mul_le_mul_of_nonneg_left hfM hC₀)
  have hK₀ := zero_le_one.trans hK
  have hAdjacent (m : ℕ) (hm : m+1 ≤ 2) :
      xNorm m (toEnergy c f) * xNorm (m+1) (toEnergy c f) ≤ (M*K^(m+1))^2 := by
    calc
      _ ≤ (M*K^m*Real.sqrt K) * (M*K^(m+1)*Real.sqrt K) :=
        mul_le_mul (hGraph m (by omega)) (hGraph (m+1) hm) (xNorm_nonneg _ _) (by positivity)
      _ = _ := by
        have hSqrt := Real.sq_sqrt hK₀
        rw [pow_succ K m]
        calc
          _ = (M*K^m)^2 * K * (Real.sqrt K)^2 := by ring
          _ = _ := by rw [hSqrt]; ring
  have h₁ (t : ℝ) (ht : t ∈ I) : ‖g₁ t‖ ≤ C*M*K := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ C^2 * (xNorm 0 (toEnergy c f) * xNorm 1 (toEnergy c f)) := (hJet t ht).2.2.2.2.1
      _ ≤ C^2 * (M*K^1)^2 := mul_le_mul_of_nonneg_left (hAdjacent 0 (by decide)) (sq_nonneg _)
      _ = _ := by ring
  have h₂ (t : ℝ) (ht : t ∈ I) : ‖g₂ t‖ ≤ C*M*K^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ C^2 * (xNorm 1 (toEnergy c f) * xNorm 2 (toEnergy c f)) := (hJet t ht).2.2.2.2.2
      _ ≤ C^2 * (M*K^2)^2 := mul_le_mul_of_nonneg_left (hAdjacent 1 (by decide)) (sq_nonneg _)
      _ = _ := by ring
  have hPairEq : (fun p : ℝ × ℝ => (⟪g₀ p.1,g₀ p.2⟫_ℂ).im) = q := by
    have hAmp (t : ℝ) : Amplitude (g t) := mapValid (U t).continuous.2 hf
    funext p
    exact congrArg Complex.im (ampLp_inner (hAmp p.1) (hAmp p.2))
  have hHessian := pilotRimTime_pairHessian (I := I) isOpen_Ioo g₀ g₁ g₂ d₀ d₁ h₀ h₁ h₂
  rw [hPairEq] at hHessian
  intro p hp
  obtain ⟨hDiff,hDiff₂,hNorm⟩ := hHessian p hp
  refine ⟨hDiff,hDiff₂,hNorm.trans_eq ?_⟩
  dsimp only [R]
  ring

end QG.Scalar.Measurements.Stations
