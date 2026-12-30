import QG.Scalar.Scattering.LateTime.Angles.LateRestRow
import QG.Scalar.Scattering.LateTime.Angles.LateBlockBoost
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary

/-! Spin pullback to the single physical mass, simultaneously in every
occupied angular band. The angular variables in the rest curve are
fixed as the log mass varies. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical LogMass ActiveBands
open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private shellAt_leg_ne_zero_iff from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary

variable {r s m l : ℕ} {P : Four}

private theorem late_offPoles_shellAt (hP : P ∈ futureCone)
    {p : Shell r} {q : Shell s} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hp : total p = (1,0)) (hq : total q = (1,0)) (h : OffPairPoles r s p q) :
    OffPairPoles r s (shellAt p (invariantMass P) P) (shellAt q (invariantMass P) P) := by
  obtain ⟨r,rfl⟩ : ∃ a, r = a+2 := ⟨r-2,by omega⟩
  obtain ⟨s,rfl⟩ : ∃ a, s = a+2 := ⟨s-2,by omega⟩
  rcases r with _ | r <;> rcases s with _ | s <;> try trivial
  rw [shellAt_eq_momentumMap p hP,shellAt_eq_momentumMap q hP]
  have hp' : total p ∈ futureCone := by rw [hp]; exact unitOccupationTotal_future
  intro i j
  unfold pairDistance
  rw [pairCos_momentumMap_smul _ (invariantMass_pos_of_future P hP) p q hp' (hp.trans hq.symm)]
  exact h i j

private theorem late_massShell_shellAt (hP : P ∈ futureCone) {p : Shell r}
    (hp : total p = (1,0)) (hn : ∀ i, p i ≠ 0) :
    massShell (shellAt p (invariantMass P) P) := by
  refine ⟨fun i => (shellAt_leg_ne_zero_iff p hP i).mpr (hn i),?_⟩
  rw [total_shellAt p hp P hP]
  exact invariantMass_pos_of_future _ hP

private theorem late_rest_momentum (hP : P ∈ futureCone) (p : Shell r) :
    momentumMap (inverseBoost (pairBoost P hP)) ∘ shellAt p (invariantMass P) P =
      invariantMass P • p := by
  rw [shellAt_eq_momentumMap p hP]
  funext i
  exact momentum_inverse _ _

def lateRestSpin (P : Four) (p : Shell r) (i j : Spins r) : ℂ :=
  ∏ a, componentTransport (rest P) (p a) (i a) (j a)

theorem late_rest_boost (d : Data) (A : CollisionData) (c : Constants) (b : ℕ)
    {p : Shell r} {q : Shell s} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hp : total p = (1,0)) (hq : total q = (1,0)) (hn : ∀ i, p i ≠ 0)
    (hn' : ∀ j, q j ≠ 0) (ho : OffPairPoles r s p q) (hP : P ∈ futureCone)
    (i : Spins r) (j : Spins s) :
    let K := ActiveBands.block d A c b r s
    let M := invariantMass P
    let u := shellAt p M P
    let v := shellAt q M P
    K u v i j = ∑ a, ∑ z, lateRestSpin P v j z *
      K (M • p) (M • q) a z * lateRestSpin P u i a := by
  let L := inverseBoost (pairBoost P hP)
  have h := late_block_boost d A c b L _ _ hr hs (late_massShell_shellAt hP hp hn)
    (late_massShell_shellAt hP hq hn') ((total_shellAt p hp P hP).trans
      (total_shellAt q hq P hP).symm) (late_offPoles_shellAt hP hr hs hp hq ho) i j
  dsimp only [L] at h
  simp only [boostSpin_conj,late_rest_momentum hP] at h
  exact h

/-- The log-mass translation contributes unit derivative. The two
real spin factors are on the physical legs, before interchanging the
two columns. -/
theorem late_rest_curve (d : Data) (A : CollisionData) (c : Constants) (b : ℕ)
    {p : Shell (2+m)} {q : Shell (2+l)}
    (hp : total p = (1,0)) (hq : total q = (1,0)) (hn : ∀ i, p i ≠ 0)
    (hn' : ∀ j, q j ≠ 0) (ho : OffPairPoles (2+m) (2+l) p q)
    (i : Spins (2+m)) (j : Spins (2+l)) (ϑ : Cutoff) (v : Space3) (y : ℝ) (f : ℂ) :
    let K := ActiveBands.block d A c b (2+m) (2+l)
    let P := momentumAt ϑ v y
    let M := massAt ϑ y
    let u := shellAt p M P
    let w := shellAt q M P
    ((M^(m+l) : ℝ) : ℂ) * K u w i j * f =
      ∑ a, ∑ z, lateRestSpin P w j z * (lateRestSpin P u i a *
        (lateRestCurve K p q a z (Real.log ϑ.massUnit + y) * f)) := by
  intro K P M u w
  have hP : P ∈ futureCone := momentumAt_future ϑ v y
  have hm : invariantMass P = M := invariantMass_momentumAt ϑ v y
  have he : Real.exp (Real.log ϑ.massUnit + y) = M := by
    rw [Real.exp_add,Real.exp_log ϑ.massUnit_pos]
    rfl
  have h := late_rest_boost d A c b (by omega) (by omega) hp hq hn hn' ho hP i j
  dsimp only at h
  rw [hm] at h
  dsimp only [K,u,w]
  rw [h]
  simp only [Finset.mul_sum, Finset.sum_mul, lateRestCurve, he]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  ring

end QG.Scalar.Scattering
