import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetIntegral
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick

/-! Differentiating the complete spin sum of one ordinary Wick arity. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel

open private ordinaryWickFactor ordinaryWickTerm fixedTotalLifted_ordinary_eq_restTerms
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

/-- The exact Wick prefactor and all five spin sums of one arity, kept
on the original shared-spectator measure. -/
def fixedTotalRestOrdinaryLiftLogJet (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  ordinaryWickFactor a b n *
    ∑ i : Spins (2+a), ∑ j : Spins (2+b), ∑ k : Spins n,
      ∑ r : Spins (2+(b+n)), ∑ l : Spins (2+(a+n)),
        ∫ z, fixedTotalOrdinaryWickLogJet A c S a b n order i j k l r
          (u (a+n)) (v (b+n)) x z ∂μ[a,b,n]

/-- The zeroth jet is the given physical lift carried to unit rest. -/
theorem fixedTotalRestOrdinaryLiftLogJet_zero_eq (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (u v : RestSum) (x : ℝ)
    {D : ℝ} (hD : Real.exp (logMassOfLogCollision c x) ≤ D)
    (hbound : ∀ (i : Spins (2+a)) (j : Spins (2+b)), ∃ B ≥ (0 : ℝ),
      ∀ p q, total p = total q → (total p).1 ≤ D →
        ‖energyNormalizedOrdinary A c p q i j‖ * invariantMass (total p)^(a+b) ≤ B) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P,futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalRestOrdinaryLiftLogJet A c S a b n 0 u v x =
      fixedTotalLifted (higherOrdinaryBlock A c S) P a b n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  rw [fixedTotalLifted_ordinary_eq_restTerms A c S a b n u v hP hD hbound]
  simp only [fixedTotalRestOrdinaryLiftLogJet,fixedTotalOrdinaryWickLogJet,iteratedDeriv_zero,
    ordinaryWickTerm,P,fixedTotalOccupationSumWave]

/-- A single cap on the physical active mass for the arity and two
successive orders can be chosen independently of the spectator count.
Every derivative of this finite spin sum uses the same physical measure
and the same square-root Wick factor. -/
theorem exists_hasDerivAt_fixedTotalRestOrdinaryLiftLogJet
    (A : CollisionData) (a b order : ℕ) (hd : 5 ≤ 2+a+(2+b)) :
    ∃ R : ℝ, 0 < R ∧ R ≤ Real.exp (-2) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → A'.R (2+a+(2+b)) ≤ R →
      ∀ (c : Constants) (S : Set ℕ) (n : ℕ) (u v : RestSum) (x : ℝ),
        HasDerivAt (fixedTotalRestOrdinaryLiftLogJet A' c S a b n order u v)
          (fixedTotalRestOrdinaryLiftLogJet A' c S a b n (order+1) u v x) x := by
  obtain ⟨R,hR,hCap,hD⟩ := exists_hasDerivAt_integral_fixedTotalOrdinaryWickLogJet A a b order hd
  refine ⟨R,hR,hCap,?_⟩
  intro A' hχ hA' c S n u v x
  unfold fixedTotalRestOrdinaryLiftLogJet
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun l _ =>
      hD A' hχ hA' c S n i j k l r (u (a+n)) (v (b+n)) x)

end QG.Scalar.Scattering
