import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogIntegral
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogBound
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkWick

/-! Exact forward and reverse added-mark Wick jets and their finite-cut pairings. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private ordinaryWickFactor from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick
open private fixedTotalLifted_marked_eq_restTerms markedWickTerm
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWick
open private addedMarkBlock_eq_slots from QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkWick
open private fixedTotalLifted_marked_zero from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCore

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

theorem addedMarkRelativeLogBlock_zero (A : CollisionData) (c : Constants) :
    addedMarkRelativeLogBlock A c 0 = addedMarkBlock A c := by
  have hslot (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
      addedMarkRelativeLogSlot A c 0 p q a i j = addedMarkSlot A c p q a i j := by
    by_cases hp : total p ∈ futureCone
    · simp [addedMarkRelativeLogSlot, hp]
    have hm : invariantMass (total p) = 0 := by
      have h := Real.sqrt_nonneg (-minkowski (total p) (total p))
      by_contra hne
      exact hp (ordinary_total_future_of_mass_pos p (lt_of_le_of_ne h (fun hzero => hne hzero.symm)))
    have hw : markedWindow A c p q a = 0 := by
      have hχ : A.χ 0 = 0 := A.step.2.1 0 (by norm_num)
      simp [markedWindow, hm, hχ]
    rw [addedMarkRelativeLogSlot, ite_eq_right hp, addedMarkSlot_eq_zero_of_window_zero A c p q a i j hw]
  funext r s
  by_cases h : (r,s) = (2,3)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    funext p q i j
    rw [addedMarkRelativeLogBlock_two_three, addedMarkBlock_eq_slots]
    simp only [hslot]
  by_cases h' : (r,s) = (3,2)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h'
    funext q p j i
    rw [addedMarkRelativeLogBlock_three_two, addedMarkBlock_three_two]
    change conj (∑ a, addedMarkRelativeLogSlot A c 0 p q a i j) =
      conj (addedMarkBlock A c 2 3 p q i j)
    rw [addedMarkBlock_eq_slots]
    simp only [hslot]
  rw [addedMarkRelativeLogBlock_eq_zero A c 0 r s h h', addedMarkBlock_eq_zero A c r s h h']

/-- The Wick prefactor and the original finite spin and slot sums,
on the unchanged shared-spectator measure. -/
def fixedTotalAddedMarkForwardLogJet (A : CollisionData) (c : Constants)
    (n order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  ordinaryWickFactor 0 1 n *
    ∑ i : Spins 2, ∑ j : Spins 3, ∑ k : Spins n,
      ∑ r : Spins (2+(1+n)), ∑ l : Spins (2+(0+n)), ∑ a : Fin 3,
        ∫ z, fixedTotalAddedMarkWickLogJet A c a n order u v i j k l r x z ∂μ[n]

theorem hasDerivAt_fixedTotalAddedMarkForwardLogJet (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (n order : ℕ) (u v : RestSum) (x : ℝ) :
    HasDerivAt (fixedTotalAddedMarkForwardLogJet A c n order u v)
      (fixedTotalAddedMarkForwardLogJet A c n (order+1) u v x) x := by
  unfold fixedTotalAddedMarkForwardLogJet
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun l _ =>
      HasDerivAt.fun_sum fun a _ =>
        hasDerivAt_integral_fixedTotalAddedMarkWickLogJet A c hA a n order u v i j k l r x)

def fixedTotalAddedMarkLiftLogJet (A : CollisionData) (c : Constants)
    (a b n order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  if (a,b) = (0,1) then fixedTotalAddedMarkForwardLogJet A c n order u v x
  else if (a,b) = (1,0) then conj (fixedTotalAddedMarkForwardLogJet A c n order v u x)
  else 0

theorem hasDerivAt_fixedTotalAddedMarkLiftLogJet (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (a b n order : ℕ) (u v : RestSum) (x : ℝ) :
    HasDerivAt (fixedTotalAddedMarkLiftLogJet A c a b n order u v)
      (fixedTotalAddedMarkLiftLogJet A c a b n (order+1) u v x) x := by
  unfold fixedTotalAddedMarkLiftLogJet
  split_ifs
  · exact hasDerivAt_fixedTotalAddedMarkForwardLogJet A c hA n order u v x
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_fixedTotalAddedMarkForwardLogJet A c hA n order v u x)
  · exact hasDerivAt_const x 0

set_option maxHeartbeats 800000 in
private theorem fixedTotalAddedMarkForwardLogJet_eq (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (n order : ℕ) (u v : RestSum) (x : ℝ) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalAddedMarkForwardLogJet A c n order u v x =
      ((1/2 : ℝ)^order) • fixedTotalLifted (addedMarkRelativeLogBlock A c order) P 0 1 n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  rw [fixedTotalLifted_marked_eq_restTerms _ (fun a i j pq =>
    addedMarkRelativeLogSlot A c order pq.1 pq.2 a i j)
    (by intro p q i j; rw [addedMarkRelativeLogBlock_two_three])
    (measurable_addedMarkRelativeLogSlot A c order) (addedMarkRelativeLogSlot_softBound A c order hA)
    n u v hP]
  simp only [fixedTotalAddedMarkForwardLogJet, fixedTotalAddedMarkWickLogJet, Complex.real_smul,
    integral_const_mul, ← Finset.mul_sum]
  rw [mul_left_comm]

theorem fixedTotalAddedMarkLiftLogJet_eq (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (a b n order : ℕ) (u v : RestSum) (x : ℝ) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalAddedMarkLiftLogJet A c a b n order u v x =
      ((1/2 : ℝ)^order) • fixedTotalLifted (addedMarkRelativeLogBlock A c order) P a b n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  unfold fixedTotalAddedMarkLiftLogJet
  by_cases h : (a,b) = (0,1)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    exact (ite_eq_left rfl).trans (fixedTotalAddedMarkForwardLogJet_eq A c hA n order u v x)
  by_cases h' : (a,b) = (1,0)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h'
    rw [ite_eq_right h, ite_eq_left rfl, fixedTotalAddedMarkForwardLogJet_eq A c hA n order v u x,
      fixedTotalLifted_adjoint _ (symmetric_addedMarkRelativeLogBlock A c order) P 0 1 n _ _]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    rfl
  rw [ite_eq_right h, ite_eq_right h', fixedTotalLifted_marked_zero
    (addedMarkRelativeLogBlock_support A c order) _ _ _ _ _ _ h h', smul_zero]

def fixedTotalAddedMarkFiniteLogJet (A : CollisionData) (c : Constants)
    (N order : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
    fixedTotalAddedMarkLiftLogJet A c a b n order u v x

theorem hasDerivAt_fixedTotalAddedMarkFiniteLogJet (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (N order : ℕ) (u v : RestSum) (x : ℝ) :
    HasDerivAt (fixedTotalAddedMarkFiniteLogJet A c N order u v)
      (fixedTotalAddedMarkFiniteLogJet A c N (order+1) u v x) x := by
  unfold fixedTotalAddedMarkFiniteLogJet
  exact HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
    hasDerivAt_fixedTotalAddedMarkLiftLogJet A c hA a b n order u v x

theorem fixedTotalAddedMarkFiniteLogJet_eq (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (N order : ℕ) (u v : RestSum) (x : ℝ) :
    let P : Four := (Real.exp (logMassOfLogCollision c x),0)
    let hP : P ∈ futureCone := by simpa [P, futureCone] using Real.exp_pos (logMassOfLogCollision c x)
    fixedTotalAddedMarkFiniteLogJet A c N order u v x =
      ((1/2 : ℝ)^order) • fixedTotalLiftElement (addedMarkRelativeLogBlock A c order) P N
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) := by
  intro P hP
  unfold fixedTotalAddedMarkFiniteLogJet fixedTotalLiftElement
  simp only [Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => fixedTotalAddedMarkLiftLogJet_eq A c hA a b n order u v x

end QG.Scalar.Scattering
