import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogIntegral
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogBound
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkWick

/-! Exact forward and reverse original-mark Wick jets and their finite-cut pairings. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private ordinaryWickFactor from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick
open private fixedTotalLifted_marked_eq_restTerms markedWickTerm
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWick
open private originalMarkBlock_eq_slots from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkWick
open private fixedTotalLifted_marked_zero from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCore

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

theorem originalMarkRelativeLogBlock_zero (A : CollisionData) (c : Constants) :
    originalMarkRelativeLogBlock A c 0 = originalMarkBlock A c := by
  funext r s
  by_cases h : (r,s) = (2,3)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    funext p q i j
    rw [originalMarkRelativeLogBlock_two_three, originalMarkBlock_eq_slots]
    simp only [originalMarkWickLogSlot_zero]
  by_cases h' : (r,s) = (3,2)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h'
    funext q p j i
    rw [originalMarkRelativeLogBlock_three_two, originalMarkBlock_three_two]
    change conj (∑ a, originalMarkWickLogSlot A c 0 a i j (p,q)) =
      conj (originalMarkBlock A c 2 3 p q i j)
    rw [originalMarkBlock_eq_slots]
    simp only [originalMarkWickLogSlot_zero]
  simp [originalMarkRelativeLogBlock, originalMarkBlock, h, h']

/-- The Wick prefactor and the original finite spin and slot sums,
on the unchanged shared-spectator measure. -/
def fixedTotalOriginalMarkForwardLogJet (A : CollisionData) (c : Constants)
    (n order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  ordinaryWickFactor 0 1 n *
    ∑ i : Spins 2, ∑ j : Spins 3, ∑ k : Spins n,
      ∑ r : Spins (2+(1+n)), ∑ l : Spins (2+(0+n)), ∑ a : Fin 3,
        ∫ z, fixedTotalOriginalMarkWickLogJet A c a n order u v i j k l r x z ∂μ[n]

theorem hasDerivAt_fixedTotalOriginalMarkForwardLogJet (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (n order : ℕ) (u v : RestSum) (x : ℝ) :
    HasDerivAt (fixedTotalOriginalMarkForwardLogJet A c n order u v)
      (fixedTotalOriginalMarkForwardLogJet A c n (order+1) u v x) x := by
  unfold fixedTotalOriginalMarkForwardLogJet
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun l _ =>
      HasDerivAt.fun_sum fun a _ =>
        hasDerivAt_integral_fixedTotalOriginalMarkWickLogJet A c hA a n order u v i j k l r x)

def fixedTotalOriginalMarkLiftLogJet (A : CollisionData) (c : Constants)
    (a b n order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  if (a,b) = (0,1) then fixedTotalOriginalMarkForwardLogJet A c n order u v x
  else if (a,b) = (1,0) then conj (fixedTotalOriginalMarkForwardLogJet A c n order v u x)
  else 0

theorem hasDerivAt_fixedTotalOriginalMarkLiftLogJet (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (a b n order : ℕ) (u v : RestSum) (x : ℝ) :
    HasDerivAt (fixedTotalOriginalMarkLiftLogJet A c a b n order u v)
      (fixedTotalOriginalMarkLiftLogJet A c a b n (order+1) u v x) x := by
  unfold fixedTotalOriginalMarkLiftLogJet
  split_ifs
  · exact hasDerivAt_fixedTotalOriginalMarkForwardLogJet A c hA n order u v x
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_fixedTotalOriginalMarkForwardLogJet A c hA n order v u x)
  · exact hasDerivAt_const x 0

set_option maxHeartbeats 800000 in
private theorem fixedTotalOriginalMarkForwardLogJet_eq (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (n order : ℕ) (u v : RestSum) (x : ℝ) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalOriginalMarkForwardLogJet A c n order u v x =
      ((1/2 : ℝ)^order) • fixedTotalLifted (originalMarkRelativeLogBlock A c order) P 0 1 n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  rw [fixedTotalLifted_marked_eq_restTerms _ (originalMarkWickLogSlot A c order)
    (by intro p q i j; rw [originalMarkRelativeLogBlock_two_three])
    (measurable_originalMarkWickLogSlot A c order) (originalMarkWickLogSlot_softBound A c order hA)
    n u v hP]
  simp only [fixedTotalOriginalMarkForwardLogJet, fixedTotalOriginalMarkWickLogJet, Complex.real_smul,
    integral_const_mul, ← Finset.mul_sum]
  rw [mul_left_comm]

theorem fixedTotalOriginalMarkLiftLogJet_eq (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (a b n order : ℕ) (u v : RestSum) (x : ℝ) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalOriginalMarkLiftLogJet A c a b n order u v x =
      ((1/2 : ℝ)^order) • fixedTotalLifted (originalMarkRelativeLogBlock A c order) P a b n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  unfold fixedTotalOriginalMarkLiftLogJet
  by_cases h : (a,b) = (0,1)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    exact (ite_eq_left rfl).trans (fixedTotalOriginalMarkForwardLogJet_eq A c hA n order u v x)
  by_cases h' : (a,b) = (1,0)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h'
    rw [ite_eq_right h, ite_eq_left rfl, fixedTotalOriginalMarkForwardLogJet_eq A c hA n order v u x,
      fixedTotalLifted_adjoint _ (symmetric_originalMarkRelativeLogBlock A c order) P 0 1 n _ _]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    rfl
  rw [ite_eq_right h, ite_eq_right h', fixedTotalLifted_marked_zero
    (originalMarkRelativeLogBlock_support A c order) _ _ _ _ _ _ h h', smul_zero]

def fixedTotalOriginalMarkFiniteLogJet (A : CollisionData) (c : Constants)
    (N order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
    fixedTotalOriginalMarkLiftLogJet A c a b n order u v x

theorem hasDerivAt_fixedTotalOriginalMarkFiniteLogJet (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (N order : ℕ) (u v : RestSum) (x : ℝ) :
    HasDerivAt (fixedTotalOriginalMarkFiniteLogJet A c N order u v)
      (fixedTotalOriginalMarkFiniteLogJet A c N (order+1) u v x) x := by
  unfold fixedTotalOriginalMarkFiniteLogJet
  exact HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
    hasDerivAt_fixedTotalOriginalMarkLiftLogJet A c hA a b n order u v x

theorem fixedTotalOriginalMarkFiniteLogJet_eq (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (N order : ℕ) (u v : RestSum) (x : ℝ) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalOriginalMarkFiniteLogJet A c N order u v x =
      ((1/2 : ℝ)^order) • fixedTotalLiftElement (originalMarkRelativeLogBlock A c order) P N
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  unfold fixedTotalOriginalMarkFiniteLogJet fixedTotalLiftElement
  simp only [Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => fixedTotalOriginalMarkLiftLogJet_eq A c hA a b n order u v x

theorem fixedTotalOriginalMarkFiniteLogJet_zero (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (N : ℕ) (u v : RestSum) (x : ℝ) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalOriginalMarkFiniteLogJet A c N 0 u v x =
      fixedTotalLiftElement (originalMarkBlock A c) P N
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  rw [fixedTotalOriginalMarkFiniteLogJet_eq A c hA, originalMarkRelativeLogBlock_zero, pow_zero, one_smul]

end QG.Scalar.Scattering
