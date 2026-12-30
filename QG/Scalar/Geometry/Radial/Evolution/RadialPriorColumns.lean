import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalCoefficients
import QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

/-! Compact order-six inverse prices from the signed physical
variational equation and the comparison with the installed readings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)

/-- Physical squared-energy representatives on one signed slab. The forcing
has to include the TT projection and all commuted stationary contributions.
The constants in the representation and force estimate are common
over the specified family of columns. -/
structure RadialVariationOn (A : Canonical.BH.Continuation g J)
    (d T m M L : ℝ) (w : ℝ → Amp) where
  state : ℝ → RadialEnergySlotSix → SpatialL2Real
  rate : ℝ → RadialEnergySlotSix → SpatialL2Real
  remainder : ℝ → RadialEnergySlotSix → SpatialL2Real
  path : ∀ s ∈ Icc (-T) T, ∀ i,
    HasDerivAt (fun t => state t i) (rate s i) s ∧
    ⇑(state s i) =ᵐ[volume] radialSymmetrizedProfileSix A (d+s) (w s) i
  spatial : ∀ s ∈ Icc (-T) T, ∀ i,
    ContDiff ℝ 1 (radialSymmetrizedProfileSix A (d+s) (w s) i) ∧
    ∀ k, MemLp (partialD (radialSymmetrizedProfileSix A (d+s) (w s) i) k) 2 volume
  equation : ∀ s ∈ Icc (-T) T, ∀ i, ⇑(rate s i) =ᵐ[volume] fun x =>
    remainder s i x + ∑ k, ∑ j, radialSymmetricPrincipalSix A (d+s) k x i j *
      partialD (radialSymmetrizedProfileSix A (d+s) (w s) j) k x
  remainderBound : ∀ s ∈ Icc (-T) T,
    (∑ i, ‖remainder s i‖ ^ 2) ≤ L * ∑ i, ‖state s i‖ ^ 2
  normComparison : ∀ s ∈ Icc (-T) T,
    m * xNorm 6 (toEnergy units (w s)) ^ 2 ≤ (∑ i, ‖state s i‖ ^ 2) ∧
    (∑ i, ‖state s i‖ ^ 2) ≤ M * xNorm 6 (toEnergy units (w s)) ^ 2

/-- With a single signed slab containing the compact date set and the prior,
the price is uniform in date and both quadratures at the fixed stage.
The forward endpoint observations and pairing conservation identify the
bounded representatives with the original `A.tangent` inverse. -/
theorem compact_inverse_prior_orderSix_of_radial_equation
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ}
    {T m M L : ℝ} (hT : 0 ≤ T) (hm : 0 < m) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hCover : ∀ a ∈ K, |a-p.date| ≤ T)
    (forward : ℝ → Amp → Amp)
    (hForward : ∀ a ∈ K, ∀ b, Annular b → Amplitude (forward a b) ∧
      ∀ c, Annular c → HasDerivAt
        (fun s => ell units c (A.flow a p.date (ray (A.y a) b s)))
        (2 * (pairAmp (forward a b) c).im) 0)
    (hBackward : ∀ a ∈ K, ∀ j : Fin (p.count n),
      ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
        ∃ w : ℝ → Amp, Nonempty (RadialVariationOn A p.date T m M L w) ∧
          w 0 =ᵐ[volume] f ∧ Amplitude (w (a-p.date)) ∧
          SmoothEnergy (toEnergy units (w (a-p.date))) ∧
          ∀ b, Annular b → (pairAmp (w (a-p.date)) b).im = (pairAmp f (forward a b)).im) :
    ∃ E ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ E ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ E := by
  obtain ⟨B, _, N, hN, hCoefficients⟩ := radial_principal_coefficients_on_compact A
    (K := Icc (p.date-T) (p.date+T)) isCompact_Icc
  have hSignedCoefficients (s : ℝ) (hs : s ∈ Icc (-T) T) :
      ∀ k i j, ContDiff ℝ 1 (fun x => radialSymmetricPrincipalSix A (p.date+s) k x i j) ∧
        (∀ x, ‖radialSymmetricPrincipalSix A (p.date+s) k x i j‖ ≤ B) ∧
        ∀ x, ‖partialD (fun y => radialSymmetricPrincipalSix A (p.date+s) k y i j) k x‖ ≤ N :=
    hCoefficients (p.date+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let G := Real.sqrt (M / m * Real.exp
    ((2 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + L) * T))
  apply compact_inverse_prior_orderSix_of_signed_variation A p n (G := G) hT (Real.sqrt_nonneg _) hCover
  intro a ha j f hf
  obtain ⟨w, ⟨V⟩, hStart, hEnd, hReg, hPair⟩ := hBackward a ha j f hf
  have hBound : xNorm 6 (toEnergy units (w (a-p.date))) ≤ G * xNorm 6 (toEnergy units (w 0)) :=
    radial_order_six_signed_bound A p.date hm hM hN hL w V.state V.rate V.remainder
      hSignedCoefficients V.path V.spatial V.equation V.remainderBound V.normComparison _ (hCover a ha)
  have hStart' : toEnergy units (w 0) =ᵐ[volume] toEnergy units f := by
    filter_upwards [hStart] with k hk
    simp [toEnergy, weightedAmp, hk]
  rw [← QG.Scalar.Geometry.xNorm_eq_of_ae 6 hStart']
  refine ⟨w (a-p.date), hEnd, hReg, hBound, fun b hb => ?_⟩
  exact ⟨forward a b, (hForward a ha b hb).1, (hForward a ha b hb).2, hPair b hb⟩

end QG.Scalar.Geometry.Dirichlet
