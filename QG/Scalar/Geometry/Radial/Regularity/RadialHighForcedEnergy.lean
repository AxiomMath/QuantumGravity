import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

/-! Signed order-six physical energy with an additive squared force. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Fields

open private spatialOrderSixEnergy from QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)

/-- Propagate the squared energy in either time direction with an additive
uniform squared source budget, independently of the entrance and path. -/
theorem radial_order_six_forced_bound
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T m M B N L ε : ℝ}
    (hm : 0 < m) (hN : 0 ≤ N) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (w : ℝ → Amp) (U V R : ℝ → RadialEnergySlotSix → SpatialL2Real)
    (hcoeff : ∀ s ∈ Icc (-T) T, ∀ k i j,
      ContDiff ℝ 1 (fun x => radialSymmetricPrincipalSix A (d+s) k x i j) ∧
      (∀ x, ‖radialSymmetricPrincipalSix A (d+s) k x i j‖ ≤ B) ∧
      ∀ x, ‖partialD (fun y => radialSymmetricPrincipalSix A (d+s) k y i j) k x‖ ≤ N)
    (hPath : ∀ s ∈ Icc (-T) T, ∀ i,
      HasDerivAt (fun t => U t i) (V s i) s ∧
      ⇑(U s i) =ᵐ[volume] radialSymmetrizedProfileSix A (d+s) (w s) i)
    (hSpatial : ∀ s ∈ Icc (-T) T, ∀ i,
      ContDiff ℝ 1 (radialSymmetrizedProfileSix A (d+s) (w s) i) ∧
      ∀ k, MemLp (partialD (radialSymmetrizedProfileSix A (d+s) (w s) i) k) 2 volume)
    (hEq : ∀ s ∈ Icc (-T) T, ∀ i, ⇑(V s i) =ᵐ[volume] fun x =>
      R s i x + ∑ k, ∑ j, radialSymmetricPrincipalSix A (d+s) k x i j *
        partialD (radialSymmetrizedProfileSix A (d+s) (w s) j) k x)
    (hR : ∀ s ∈ Icc (-T) T, spatialOrderSixEnergy (R s) ≤ L * spatialOrderSixEnergy (U s) + ε)
    (hNorm : ∀ s ∈ Icc (-T) T,
      m * xNorm 6 (toEnergy units (w s)) ^ 2 ≤ spatialOrderSixEnergy (U s) ∧
      spatialOrderSixEnergy (U s) ≤ M * xNorm 6 (toEnergy units (w s)) ^ 2) :
    ∀ s, |s| ≤ T →
      xNorm 6 (toEnergy units (w s)) ^ 2 ≤
        (M * xNorm 6 (toEnergy units (w 0)) ^ 2 + ε) *
          Real.exp ((2 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + L) * T) / m := by
  let E (s : ℝ) := spatialOrderSixEnergy (U s)
  let D := 1 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + L
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE (s : ℝ) : 0 ≤ E s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRate (s : ℝ) (hs : s ∈ Icc (-T) T) :
      HasDerivAt E (deriv E s) s ∧ |deriv E s| ≤ D * E s + ε := by
    let Q := radialSymmetricPrincipalSix A (d+s)
    let u := radialSymmetrizedProfileSix A (d+s) (w s)
    have hA (k i j) : ContDiff ℝ 1 (fun x => Q k x i j) := (hcoeff s hs k i j).1
    have hB (k i j x) : ‖Q k x i j‖ ≤ B := (hcoeff s hs k i j).2.1 x
    have hd (k i j x) : ‖partialD (fun y => Q k y i j) k x‖ ≤ N := (hcoeff s hs k i j).2.2 x
    have hu (i) : ⇑(U s i) =ᵐ[volume] u i := (hPath s hs i).2
    have hder := symmetricWave_energy_derivative Q u U (V s) (R s) s B N
      (fun i => (hPath s hs i).1) hu (hEq s hs)
      (radialSymmetricPrincipalSix_isSymm A (d+s)) hA (fun i => (hSpatial s hs i).1)
      (fun i k => (hSpatial s hs i).2 k) hB hd
    change HasDerivAt E _ s at hder
    refine ⟨hder.congr_deriv hder.deriv.symm, ?_⟩
    rw [hder.deriv, abs_le]
    have hUpper := symmetricWave_rate_upper Q u (U s) (R s) hN hA hd hu
    have hNeg (k i j : _) (x : Space3) :
        partialD (fun y => (-Q k y) i j) k x = -partialD (fun y => Q k y i j) k x := by
      change fderiv ℝ (fun y => -(Q k y i j)) x (axis k) = _
      simp [partialD]
    have hLower := symmetricWave_rate_upper (fun k x => -Q k x) u (U s) (-R s) hN
      (fun k i j => (hA k i j).neg)
      (fun k i j x => by rw [hNeg, norm_neg]; exact hd k i j x) hu
    have hR' : (∑ i, ‖R s i‖ ^ 2) ≤ L * (∑ i, ‖U s i‖ ^ 2) + ε := hR s hs
    dsimp only [E, spatialOrderSixEnergy, D]
    simp only [Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, norm_neg] at hLower
    simp_rw [hNeg, neg_mul, Finset.sum_neg_distrib, integral_neg] at hLower
    rw [Finset.sum_neg_distrib] at hLower
    constructor <;> linarith only [hUpper, hLower, hR']
  intro s hs
  have hT : 0 ≤ T := (abs_nonneg _).trans hs
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hs' := abs_le.mp hs
  have hG := gronwall_with_error_two_sided hD hε
    (fun t _ => hE t) (fun t ht => (hRate t ht).1)
    (fun t ht => (hRate t ht).2) hs
  have hExponent : (1 + D) = 2 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + L := by
    dsimp only [D]
    ring
  let M₀ := M * xNorm 6 (toEnergy units (w 0)) ^ 2
  have hInit : E 0 ≤ M₀ := (hNorm 0 h0).2
  have hM₀ : 0 ≤ M₀ := (hE 0).trans hInit
  have hExp : Real.exp ((1+D)*|s|) ≤ Real.exp ((1+D)*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (add_nonneg zero_le_one hD))
  have hSum : E 0 + ε ≤ M₀ + ε := by linarith only [hInit]
  have hProd : (E 0 + ε) * Real.exp ((1+D)*|s|) ≤ (M₀ + ε) * Real.exp ((1+D)*T) := by
    calc
      _ ≤ (M₀ + ε) * Real.exp ((1+D)*|s|) :=
        mul_le_mul_of_nonneg_right hSum (Real.exp_nonneg ((1+D)*|s|))
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (add_nonneg hM₀ hε)
  have hUpper : E s ≤ (M₀ + ε) * Real.exp ((1+D)*T) := hG.trans hProd
  rw [← hExponent]
  apply (le_div_iff₀ hm).2
  simpa only [mul_comm _ m] using (hNorm s hs').1.trans hUpper


end QG.Scalar.Geometry.Dirichlet
