import QG.Scalar.Fields.Occupation.OccupiedCreationCoefficient
import QG.Boson.LegActions

/-! Reflection and the Fock dilation on the original Cartesian momentum plane. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson
open private planeTriple_neg from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicReflection

private theorem screen_conj {k : Space3} {v : Fibre} (hv : Screen k v) :
    Screen k (fun a => conj (v a)) := by
  obtain ⟨hs, ht, hp⟩ := hv
  refine ⟨fun i j => congrArg (starRingEnd ℂ) (hs i j), ?_, fun j => ?_⟩
  · rw [← map_sum, ht, map_zero]
  · simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg (starRingEnd ℂ) (hp j)

private theorem planeLegs_nonzero :
    ∀ᵐ p : Space3 × Space3 ∂volume, ∀ l, planeTriple p l ≠ 0 :=
  ae_all_iff.mpr fun l => (plane_leg_quasiMeasurePreserving l).ae (Measure.ae_ne volume 0)

/-- The Cartesian conserving-plane density, with the finite spin sum
and the unweighted measure in the two independent momenta. -/
def cubicPlaneContraction (C : Shell 3 → Spins 3 → ℂ) (u : Fin 3 → Amp)
    (p : Space3 × Space3) : ℂ :=
  ∑ a : Spins 3, C (planeTriple p) a * ∏ l, u l (planeTriple p l) (a l)

set_option maxHeartbeats 800000 in
/-- The projected Fourier coefficient gives the same conserving-plane
matrix element as putting the Weyl creation shift in each white slot. -/
theorem cubicLabCreation_plane (c : Constants) (cut : ShearCut) (j : ℕ)
    (g : Fin 3 → Amp) (hg : ∀ l, Amplitude (g l)) :
    (∫ p, cubicPlaneContraction (cubicLabCreation c cut j)
      (fun l k a => conj (g l k a)) p) =
    ∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j)
      (fun l => cubicCreationTest (g l)) p := by
  let R := MeasurableEquiv.neg (Space3 × Space3)
  have hR : MeasurePreserving R volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure Space3)).prod
      (Measure.measurePreserving_neg (volume : Measure Space3))
  let L := cubicPlaneContraction (cubicLabWhiteShell c cut j)
    (fun l => cubicCreationTest (g l))
  change (∫ p, _) = ∫ p, L p
  rw [← hR.integral_comp' L]
  have hs : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ l, Screen (planeTriple p l) (g l (planeTriple p l)) :=
    ae_all_iff.mpr fun l => (plane_leg_quasiMeasurePreserving l).ae (hg l).2
  apply integral_congr_ae
  filter_upwards [planeLegs_nonzero, hs] with p hp hs
  simp only [L, R, MeasurableEquiv.neg_apply, cubicPlaneContraction, planeTriple_neg,
    Pi.neg_apply, cubicCreationTest, neg_neg]
  exact cubicLabCreation_pair c cut j _ hp _ fun l => screen_conj (hs l)

private theorem planeTriple_smul (s : ℝ) (p : Space3 × Space3) :
    planeTriple (s • p) = s • planeTriple p := by
  funext i
  fin_cases i <;> simp [planeTriple, smul_neg, smul_sub]

/-- The plane Jacobian is σ^6 and the three normalized tests contribute
σ^(9/2). Their quotient gives the σ^(3/2) density in the scaled frame. -/
theorem cubicPlaneContraction_dilate {s : ℝ} (hs : 0 < s)
    (C : Shell 3 → Spins 3 → ℂ) (u : Fin 3 → Amp) :
    (∫ p, cubicPlaneContraction C u p) =
    ∫ p, cubicPlaneContraction
      (fun k a => ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * C (s • k) a)
      (fun l => dilate s (u l)) p := by
  let L := cubicPlaneContraction C u
  let : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Space3) (volume : Measure Space3)
  have hdim : Module.finrank ℝ (Space3 × Space3) = 6 := by
    simp [Space3, Module.finrank_prod]
  have hnorm : s ^ (3 / 2 : ℝ) * (s ^ (3 / 2 : ℝ)) ^ (3 : ℕ) = s ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hs.le, ← Real.rpow_add hs,
      show (3 / 2 : ℝ) + (3 / 2) * (3 : ℕ) = (6 : ℝ) by norm_num]
    exact Real.rpow_natCast s 6
  have hpoint (p : Space3 × Space3) :
      cubicPlaneContraction (fun k a => ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) * C (s • k) a)
        (fun l => dilate s (u l)) p = (s ^ (6 : ℕ) : ℝ) • L (s • p) := by
    simp only [cubicPlaneContraction, L, planeTriple_smul, Pi.smul_apply, dilate,
      Complex.real_smul, Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro a _
    rw [← hnorm, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [hpoint, integral_smul]
  rw [Measure.integral_comp_smul_of_nonneg volume L s (hR := hs.le), hdim,
    smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_smul]

theorem cubicDimensionlessCreation_plane (c : Constants) (cut : ShearCut) (j : ℕ)
    (u : Fin 3 → Amp) :
    (∫ p, cubicPlaneContraction (cubicLabCreation c cut j) u p) =
    ∫ p, cubicPlaneContraction
      (fun k a => (anchorShellScale j : ℂ) * cubicDimensionlessCreation c cut j k a)
      (fun l => dilate (anchorShellScale j) (u l)) p := by
  simp_rw [cubicDimensionlessCreation_scale]
  exact cubicPlaneContraction_dilate (anchorShellScale_pos j) _ u

end QG.Scalar.Fields.OccupiedSandwich
