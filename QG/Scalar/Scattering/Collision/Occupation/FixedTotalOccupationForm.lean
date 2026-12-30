import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing
import QG.Scalar.Scattering.Collision.Generators.LiftCoreOperator

/-! The finite-count Wick form on the screened occupation Hilbert sum. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}

private theorem occupationSumWave_add_ae (u v : FixedTotalOccupationSum P hP) (n : ℕ) :
    fixedTotalOccupationSumWave (u + v) n =ᵐ[occupationFibreMeasure n P]
      fixedTotalOccupationSumWave u n + fixedTotalOccupationSumWave v n := by
  let f : fixedTotalOccupation n P hP := u n
  let g : fixedTotalOccupation n P hP := v n
  filter_upwards [fixedTotalOccupationWave_ae (f + g), fixedTotalOccupationWave_ae f,
    fixedTotalOccupationWave_ae g, Lp.coeFn_add f.val g.val] with q hfg hf hg hadd
  change fixedTotalOccupationWave (f + g) q = fixedTotalOccupationWave f q + fixedTotalOccupationWave g q
  rw [hfg, hf, hg]
  exact congrArg WithLp.ofLp hadd

private theorem occupationSumWave_smul_ae (z : ℂ) (u : FixedTotalOccupationSum P hP) (n : ℕ) :
    fixedTotalOccupationSumWave (z • u) n =ᵐ[occupationFibreMeasure n P]
      z • fixedTotalOccupationSumWave u n := by
  let f : fixedTotalOccupation n P hP := u n
  filter_upwards [fixedTotalOccupationWave_ae (z • f), fixedTotalOccupationWave_ae f,
    Lp.coeFn_smul z f.val] with q hzf hf hsmul
  change fixedTotalOccupationWave (z • f) q = z • fixedTotalOccupationWave f q
  rw [hzf, hf]
  exact congrArg WithLp.ofLp hsmul

/-- Absolute integrability of the spin entries of a given finite-count
compression, for every pair of screened Bose occupation vectors. -/
def FixedTotalCompressionIntegrable (M : BlockLaw) (P : Four) (hP : P ∈ futureCone) (N : ℕ) : Prop :=
  ∀ n ∈ Finset.range (N+1), ∀ a ∈ Finset.range (N-n+1), ∀ b ∈ Finset.range (N-n+1),
    ∀ (u v : FixedTotalOccupationSum P hP) i j,
      Integrable (fixedTotalEntry M a b n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j)
        (fixedTotalSpectatorMeasure a b n P)

private def occupationCompressionElement (M : BlockLaw) (N : ℕ)
    (u v : FixedTotalOccupationSum P hP) : ℂ :=
  fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)

private theorem occupationCompressionElement_add (M : BlockLaw) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) (u v w : FixedTotalOccupationSum P hP) :
    occupationCompressionElement M N (u + v) w =
      occupationCompressionElement M N u w + occupationCompressionElement M N v w := by
  simp only [occupationCompressionElement, fixedTotalLiftElement, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [fixedTotalLifted_congr_ae M a b n P
    (u' := fun k => fixedTotalOccupationSumWave u k + fixedTotalOccupationSumWave v k)
    (occupationSumWave_add_ae u v (a+n)) Filter.EventuallyEq.rfl]
  simp only [fixedTotalLifted, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_add (hI n hn a ha b hb u w i j) (hI n hn a ha b hb v w i j)]
  congr 1
  funext q
  simp only [fixedTotalEntry, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem occupationCompressionElement_smul (M : BlockLaw) (N : ℕ)
    (z : ℂ) (u v : FixedTotalOccupationSum P hP) :
    occupationCompressionElement M N (z • u) v = z * occupationCompressionElement M N u v := by
  simp only [occupationCompressionElement, fixedTotalLiftElement, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [fixedTotalLifted_congr_ae M a b n P (u' := fun k => z • fixedTotalOccupationSumWave u k)
    (occupationSumWave_smul_ae z u (a+n)) Filter.EventuallyEq.rfl]
  let f (i : Spins (2+a)) (j : Spins (2+b)) :=
    fixedTotalEntry M a b n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j
  let f' (i : Spins (2+a)) (j : Spins (2+b)) :=
    fixedTotalEntry M a b n (fun k => z • fixedTotalOccupationSumWave u k) (fixedTotalOccupationSumWave v) i j
  have he (i j) : f' i j = fun q => z * f i j q := by
    funext q
    simp only [f, f', fixedTotalEntry, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold fixedTotalLifted
  change _ * (∑ i, ∑ j, ∫ q, f' i j q ∂fixedTotalSpectatorMeasure a b n P) =
    z * (_ * (∑ i, ∑ j, ∫ q, f i j q ∂fixedTotalSpectatorMeasure a b n P))
  simp_rw [he, integral_const_mul, ← Finset.mul_sum]
  ac_rfl

private theorem occupationCompressionElement_adjoint (M : BlockLaw) (hs : SymmetricBlocks M)
    (N : ℕ) (u v : FixedTotalOccupationSum P hP) :
    occupationCompressionElement M N v u = conj (occupationCompressionElement M N u v) :=
  fixedTotalLiftElement_adjoint M hs P N _ _

/-- The physical Wick expression is a sesquilinear form on the screened
occupation sum at any finite cutoff with absolute spin integrability. -/
def fixedTotalOccupationForm (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) :
    FixedTotalOccupationSum P hP →ₗ[ℂ] FixedTotalOccupationSum P hP →ₛₗ[starRingEnd ℂ] ℂ where
  toFun u := {
    toFun := occupationCompressionElement M N u
    map_add' v w := by
      rw [occupationCompressionElement_adjoint M hs N (v + w) u,
        occupationCompressionElement_add M N hI, map_add,
        occupationCompressionElement_adjoint M hs N v u, occupationCompressionElement_adjoint M hs N w u]
    map_smul' z v := by
      rw [occupationCompressionElement_adjoint M hs N (z • v) u,
        occupationCompressionElement_smul, map_mul, occupationCompressionElement_adjoint M hs N v u]
      rfl }
  map_add' u v := LinearMap.ext fun w => occupationCompressionElement_add M N hI u v w
  map_smul' z u := LinearMap.ext fun v => occupationCompressionElement_smul M N z u v

theorem fixedTotalOccupationForm_apply (M : BlockLaw) (hs : SymmetricBlocks M) (N : ℕ)
    (hI : FixedTotalCompressionIntegrable M P hP N) (u v : FixedTotalOccupationSum P hP) :
    fixedTotalOccupationForm M hs N hI u v =
      fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) := rfl

end QG.Scalar.Scattering
