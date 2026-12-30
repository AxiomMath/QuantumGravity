import QG.Scalar.Fields.Newton.Readings.HighPhaseBand
import QG.Scalar.Fields.Newton.Angular.HighPriceCut
import QG.Scalar.Fields.Newton.Angular.HighPriceSum
import QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree

/-! Phase regularity and finite-band factorization of the weighted row sum. -/

noncomputable section

open Filter
open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private strongFree
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private free_smooth from QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree
open private strongFree_eq_half_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

/-- The finite row sum has a smooth physical gradient and is invariant
under spatial translations. The total energy factors through the free energy
and one spectral cutoff that works for every row in the sum. -/
theorem high_phase_sum (c : Constants) {a ρ : ℝ} (ha : 0 < a) (hρ : ρ ≤ 1)
    (I : Finset ℕ) (s : ℕ → ℝ) {f : ℕ → E → ℝ}
    (hf : ∀ i ∈ I, HighPhaseBand {z : E | ‖z‖ ≤ ρ ∧ s i * strongFree z ≤ 2*(c.mass*a)} (f i)) :
    let g := fun i e => movingOrderedWaitTaylorMassProfile c a (s i * e)^2
    let V := fun z : E => ∑ i ∈ I, g i (strongFree z) * f i z
    HighPhasePrice {z : E | ‖z‖ ≤ ρ} V ∧
      (∀ b z, V (newtonTranslate b z) = V z) ∧
      ∃ (N : ℕ) (Φ : ℝ → E → ℝ),
        (∀ z, strongFree z + V z = Φ (strongFree z) (newtonCut N z)) ∧
        (∀ x, Differentiable ℝ (fun e => Φ e x)) ∧
        Continuous (fun z : E => deriv (fun e => Φ e (newtonCut N z)) (strongFree z)) := by
  intro g V
  have hg (i : ℕ) : ContDiff ℝ ∞ (g i) := high_price_profile_smooth c ha (s i)
  have hDiff (i : ℕ) : Differentiable ℝ (g i) := (hg i).differentiable (by simp)
  have hDeriv (i : ℕ) : ContDiff ℝ ∞ (deriv (g i)) :=
    (contDiff_infty_iff_deriv.mp (hg i)).2
  have hPrice : HighPhasePrice {z : E | ‖z‖ ≤ ρ} V :=
    high_price_sum I (f := fun i z => g i (strongFree z) * f i z)
      (fun i hi => high_price_cut c ha _ hρ (hf i hi).1)
  refine ⟨hPrice,?_,?_⟩
  · intro b z
    have hFree : strongFree (newtonTranslate b z) = strongFree z := by
      simp only [strongFree_eq_half_pair, newton_weak_pair_translate]
    dsimp only [V]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hFree, (hf i hi).2.1 b z]
  · obtain ⟨N, hN⟩ := ((Finset.eventually_all I).mpr fun i hi => (hf i hi).2.2).exists
    let Φ (e : ℝ) (x : E) := e + ∑ i ∈ I, g i e * f i x
    have hD (x : E) (e : ℝ) :
        HasDerivAt (fun v => Φ v x) (1 + ∑ i ∈ I, deriv (g i) e * f i x) e :=
      (hasDerivAt_id e).add (HasDerivAt.fun_sum
        (fun i _ => ((hDiff i e).hasDerivAt).mul_const (f i x)))
    refine ⟨N, Φ, ?_, fun x e => (hD x e).differentiableAt, ?_⟩
    · intro z
      apply congrArg (strongFree z + ·)
      exact Finset.sum_congr rfl fun i hi =>
        congrArg (fun y => g i (strongFree z) * y) (hN i hi z).symm
    · have hFormula :
          (fun z : E => deriv (fun e => Φ e (newtonCut N z)) (strongFree z)) =
            fun z => 1 + ∑ i ∈ I, deriv (g i) (strongFree z) * f i (newtonCut N z) :=
        funext fun z => (hD (newtonCut N z) (strongFree z)).deriv
      rw [hFormula]
      refine continuous_const.add (continuous_finsetSum I fun i hi => ?_)
      exact ((hDeriv i).continuous.comp free_smooth.continuous).mul
        ((show Continuous (f i) from continuous_iff_continuousAt.mpr fun z =>
          ((hf i hi).1.1 z).continuousAt).comp (newtonCut N).continuous)

end QG.Scalar.Fields
