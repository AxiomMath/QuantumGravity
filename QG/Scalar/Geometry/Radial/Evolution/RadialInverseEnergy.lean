import QG.Scalar.Fields.Reconstruction.WaveEnergyEstimate
import QG.Canonical.BlackHoles.Collapse
import QG.Scalar.Geometry.Flow.CutStability

/-! A signed energy estimate in the symmetrized physical radial variables,
and identification of a backward endpoint with the installed inverse. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Fields

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

abbrev RadialSpatialWordSix := Σ n : Fin 7, Fin n.val → Axis

/-- The momentum slot is `none`, and the Cartesian configuration
gradient slots are `some i`. Each block is copied for each ordered word. -/
abbrev RadialEnergySlotSix := (RadialSpatialWordSix × Component) × Option Axis

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)

def radialPrincipalWeight (A : Canonical.BH.Continuation g J) (t : ℝ) (x : Space3)
    (c : Component) (i : Option Axis) : ℝ :=
  let N := 1 + (A.a t).2.1 x
  let ψ := conf (A.D t) ‖x‖
  match c, i with
  | .inr _, none => N * (ψ ^ 6)⁻¹
  | .inr _, some _ => N * ψ ^ 2
  | .inl _, none => N * ψ ^ 2
  | .inl _, some _ => N * (ψ ^ 6)⁻¹

/-- The diagonal-square-root conjugate of the Volume IV principal block. The TT projection
and coefficient commutators enter the forcing. -/
def radialSymmetricPrincipalSix (A : Canonical.BH.Continuation g J) (t : ℝ) (k : Axis)
    (x : Space3) : Matrix RadialEnergySlotSix RadialEnergySlotSix ℝ := fun i j =>
  if i.1 = j.1 then
    if i.2 = j.2 then (A.a t).2.2 k x
    else if (i.2 = none ∧ j.2 = some k) ∨ (j.2 = none ∧ i.2 = some k) then
      Real.sqrt (radialPrincipalWeight A t x i.1.2 none *
        radialPrincipalWeight A t x i.1.2 (some k))
    else 0
  else 0

theorem radialSymmetricPrincipalSix_isSymm (A : Canonical.BH.Continuation g J) (t : ℝ)
    (k : Axis) (x : Space3) : (radialSymmetricPrincipalSix A t k x).IsSymm := by
  ext i j
  change radialSymmetricPrincipalSix A t k x j i = radialSymmetricPrincipalSix A t k x i j
  by_cases h : i.1 = j.1
  · rw [radialSymmetricPrincipalSix, ite_eq_left h.symm, radialSymmetricPrincipalSix, ite_eq_left h]
    by_cases hs : i.2 = j.2
    · rw [ite_eq_left hs, ite_eq_left hs.symm]
    · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs)]
      rw [show j.1.2 = i.1.2 from congrArg Prod.snd h.symm]
      simp only [or_comm]
  · simp [radialSymmetricPrincipalSix, h, Ne.symm h]

/-- The symmetrized position-gradient and momentum real-space profiles of
an ordinary amplitude perturbation, using the selected radial coefficients. -/
def radialSymmetrizedProfileSix (A : Canonical.BH.Continuation g J) (t : ℝ) (v : Amp)
    (i : RadialEnergySlotSix) (x : Space3) : ℝ :=
  let z := toEnergy units v
  let f := match i.2 with
    | none => velocity z i.1.2
    | some k => partialD (position z i.1.2) k
  Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) *
    spatialDerivative f (List.ofFn i.1.1.2) x

private def spatialOrderSixEnergy (U : RadialEnergySlotSix → SpatialL2Real) : ℝ :=
  ∑ i, ‖U i‖ ^ 2

/-- Two-sided energy estimate on the prior-centred slab. The assumptions supply the
projected differentiated equation in physical coordinates, the no-loss remainder, and norm
equivalence. The estimate uses the explicit Volume IV principal matrices and spatial
Lebesgue integration by parts. -/
theorem radial_order_six_signed_bound
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T m M B N L : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hN : 0 ≤ N) (hL : 0 ≤ L)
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
    (hR : ∀ s ∈ Icc (-T) T, spatialOrderSixEnergy (R s) ≤ L * spatialOrderSixEnergy (U s))
    (hNorm : ∀ s ∈ Icc (-T) T,
      m * xNorm 6 (toEnergy units (w s)) ^ 2 ≤ spatialOrderSixEnergy (U s) ∧
      spatialOrderSixEnergy (U s) ≤ M * xNorm 6 (toEnergy units (w s)) ^ 2) :
    ∀ s, |s| ≤ T →
      xNorm 6 (toEnergy units (w s)) ≤
        Real.sqrt (M / m * Real.exp
          ((2 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + L) * T)) *
          xNorm 6 (toEnergy units (w 0)) := by
  let E (s : ℝ) := spatialOrderSixEnergy (U s)
  let D := 1 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + L
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE (s : ℝ) : 0 ≤ E s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRate (s : ℝ) (hs : s ∈ Icc (-T) T) :
      HasDerivAt E (deriv E s) s ∧ |deriv E s| ≤ D * E s := by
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
    have hR' : (∑ i, ‖R s i‖ ^ 2) ≤ L * (∑ i, ‖U s i‖ ^ 2) := hR s hs
    dsimp only [E, spatialOrderSixEnergy, D]
    simp only [Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, norm_neg] at hLower
    simp_rw [hNeg, neg_mul, Finset.sum_neg_distrib, integral_neg] at hLower
    rw [Finset.sum_neg_distrib] at hLower
    constructor <;> linarith only [hUpper, hLower, hR']
  intro s hs
  have hT : 0 ≤ T := (abs_nonneg _).trans hs
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hs' := abs_le.mp hs
  have hG := gronwall_with_error_two_sided hD (E := 0) le_rfl
    (fun t _ => hE t) (fun t ht => (hRate t ht).1)
    (fun t ht => by simpa using (hRate t ht).2) hs
  rw [add_zero] at hG
  have hG' : E s ≤ E 0 * Real.exp ((1 + D) * T) := hG.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs (add_nonneg zero_le_one hD))) (hE 0))
  let C := M / m * Real.exp ((1 + D) * T)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hM hm.le) (Real.exp_nonneg _)
  have hSq : xNorm 6 (toEnergy units (w s)) ^ 2 ≤ C * xNorm 6 (toEnergy units (w 0)) ^ 2 := by
    apply le_of_mul_le_mul_left ?_ hm
    have hh := (hNorm s hs').1.trans (hG'.trans
      (mul_le_mul_of_nonneg_right (hNorm 0 h0).2 (Real.exp_nonneg _)))
    calc
      m * xNorm 6 (toEnergy units (w s)) ^ 2 ≤
          M * xNorm 6 (toEnergy units (w 0)) ^ 2 * Real.exp ((1 + D) * T) := hh
      _ = m * (C * xNorm 6 (toEnergy units (w 0)) ^ 2) := by
        dsimp only [C]
        field_simp
  have hStart := xNorm_nonneg 6 (toEnergy units (w 0))
  have hnon := mul_nonneg (Real.sqrt_nonneg C) hStart
  have hGrowth : xNorm 6 (toEnergy units (w s)) ≤
      Real.sqrt C * xNorm 6 (toEnergy units (w 0)) := by
    have hSq' := hSq
    rw [← Real.sq_sqrt hC, ← mul_pow] at hSq'
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hnon hSq'
  have hD' : 1 + D = 2 + 3 * (N * (Fintype.card RadialEnergySlotSix : ℝ) ^ 2) + L := by
    dsimp only [D]
    ring
  simpa only [C, hD'] using hGrowth

end QG.Scalar.Geometry.Dirichlet
