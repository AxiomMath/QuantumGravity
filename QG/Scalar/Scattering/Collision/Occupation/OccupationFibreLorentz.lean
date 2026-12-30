import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.Radial.RadialLegMeasure

/-! Lorentz covariance of the conditional phase-space integrals at every occupation. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel QG.Boson

private theorem momentumMap_snoc (A : Lorentz) {m : ℕ} (p : Shell m) (k : Space3) :
    (fun j : Fin (m+1) => momentumMap A ((Fin.snoc p k : Shell (m+1)) j)) =
      Fin.snoc (fun j => momentumMap A (p j)) (momentumMap A k) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- The exact fixed-total phase-space integral is covariant at every
occupation of at least two legs. The identity holds on all four-momenta,
with the same zero convention outside the future timelike cone. -/
theorem occupationFibreIntegral_lorentz (A : Lorentz) (n : ℕ) (P : Four)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral n (A.L P) F =
      occupationFibreIntegral n P (fun p => F (fun j => momentumMap A (p j))) := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreIntegral, hP, lorentz_mem_futureCone A hP, ite_true]
      exact lintegral_boostedRestPair_lorentz A P hP hF
    · have hPA : A.L P ∉ futureCone := fun h => hP ((lorentz_mem_futureCone_iff A P).mp h)
      simp only [occupationFibreIntegral, hP, hPA, ite_false]
  | succ n ih =>
    let G (k : Space3) :=
      occupationFibreIntegral n (A.L P - nullVec k) (fun p => F (Fin.snoc p k))
    have hQ : Measurable (fun k : Space3 => A.L P - nullVec k) := by
      unfold nullVec
      fun_prop
    let snocFlip (z : Space3 × Shell (2+n)) : Shell (2+n+1) := Fin.snoc z.2 z.1
    have hsnoc : Measurable snocFlip :=
      (measurable_shell_snoc (2+n)).comp (measurable_snd.prodMk measurable_fst)
    let test (z : Space3 × Shell (2+n)) := F (snocFlip z)
    have htest : Measurable test := hF.comp hsnoc
    have hG : Measurable G := measurable_occupationFibreIntegral_param n hQ htest
    have hchange : (∫⁻ k, G k ∂occupationLegMeasure) =
        ∫⁻ k, G (momentumMap A k) ∂occupationLegMeasure :=
      lintegral_radialLegMeasure_lorentz A hG
    have hpoint (k : Space3) :
        G (momentumMap A k) =
          occupationFibreIntegral n (P - nullVec k) (fun p : Shell (2+n) =>
            F (fun j => momentumMap A ((Fin.snoc p k : Shell (2+n+1)) j))) := by
      have hFk : Measurable (fun p : Shell (2+n) => F (Fin.snoc p (momentumMap A k))) := by
        change Measurable (test ∘ fun p : Shell (2+n) => (momentumMap A k, p))
        exact htest.comp (measurable_prodMk_left (x := momentumMap A k))
      dsimp only [G]
      rw [← momentum_null A, ← map_sub, ih _ hFk]
      apply congrArg (occupationFibreIntegral n (P - nullVec k))
      funext p
      exact congrArg F (momentumMap_snoc A p k).symm
    simp only [occupationFibreIntegral]
    change (∫⁻ k, G k ∂occupationLegMeasure) = _
    exact hchange.trans (lintegral_congr hpoint)


end QG.Scalar.Scattering
