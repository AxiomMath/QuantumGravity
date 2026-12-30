import QG.Scalar.Fields.Reconstruction.SymmetricWaveEnergy
import QG.Scalar.Fields.Reconstruction.LocalizedWaveEnergy

/-! Uniform spatial energy cost of the coefficient derivative and the
ordinary L² forcing in the Fourier-projected wave construction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel

private abbrev WaveL2 := Lp ℝ 2 (volume : Measure Space3)

private theorem wave_entry_energy (U : WaveL2) {u : Function3} (hu : ⇑U =ᵐ[volume] u) :
    (∫ x, (u x) ^ 2) = ‖U‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  simp [hx,pow_two]

private theorem wave_quadratic_bound {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (A : ι → ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    |∑ i, ∑ j, A i j * (v i * v j)| ≤
      (C * (Fintype.card ι : ℝ) ^ 2) * (∑ i, v i ^ 2) := by
  let E : ℝ := ∑ i, v i ^ 2
  have hE (i : ι) : v i ^ 2 ≤ E :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hv (i j : ι) : |v i * v j| ≤ E := by
    have h := sq_nonneg (|v i| - |v j|)
    rw [abs_mul]
    nlinarith only [h,hE i,hE j,sq_abs (v i),sq_abs (v j)]
  calc
    _ ≤ ∑ i, |∑ j, A i j * (v i * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * (v i * v j)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, C * E := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i j) (hv i j) (abs_nonneg _) hC
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

/-- The differentiated principal part is bounded solely by the entrywise
supremum of the differentiated coefficient and the squared energy norm. -/
theorem wave_coefficient_energy_bound {ι : Type*} [Fintype ι]
    (B : Space3 → ι → ι → ℝ) (u : ι → Function3) (U : ι → WaveL2) {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ i j, Continuous (fun x => B x i j))
    (hbound : ∀ x i j, |B x i j| ≤ C)
    (hU : ∀ i, ⇑(U i) =ᵐ[volume] u i) :
    |∫ x, ∑ i, ∑ j, B x i j * (u i x * u j x)| ≤
      (C * (Fintype.card ι : ℝ) ^ 2) * ∑ i, ‖U i‖ ^ 2 := by
  have hu (i : ι) : MemLp (u i) 2 volume := (memLp_congr_ae (hU i)).mp (Lp.memLp (U i))
  have hf (i j : ι) : Integrable (fun x => B x i j * (u i x * u j x)) := by
    simpa only [Pi.mul_apply] using ((hu i).integrable_mul (hu j)).bdd_mul
      (hB i j).aestronglyMeasurable (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hbound x i j)
  have hh : Integrable (fun x => ∑ i, ∑ j, B x i j * (u i x * u j x)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j
  have hsq (i : ι) : Integrable (fun x => (u i x) ^ 2) := by
    rw [show (fun x => (u i x) ^ 2) = (u i) * (u i) from funext fun x => pow_two _]
    exact (hu i).integrable_mul (hu i)
  have hq : Integrable (fun x => ∑ i, (u i x) ^ 2) := integrable_finsetSum _ fun i _ => hsq i
  calc
    _ ≤ ∫ x, |∑ i, ∑ j, B x i j * (u i x * u j x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x, (C * (Fintype.card ι : ℝ) ^ 2) * (∑ i, (u i x) ^ 2) :=
      integral_mono hh.abs (hq.const_mul _) fun x =>
        wave_quadratic_bound (fun i => u i x) (B x) hC (hbound x)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hsq i)]
      simp_rw [wave_entry_energy _ (hU _)]

/-- The source and differentiated-coefficient terms in the exact wave
energy derivative are controlled by the ordinary squared L² energies. -/
theorem symmetricWave_rate_upper {ι : Type*} [Fintype ι]
    (A : Axis → Space3 → Matrix ι ι ℝ) (u : ι → Function3) (U F : ι → WaveL2) {N : ℝ}
    (hN : 0 ≤ N) (hA : ∀ k i j, ContDiff ℝ 1 (fun x => A k x i j))
    (hbound : ∀ k i j x, ‖partialD (fun y => A k y i j) k x‖ ≤ N)
    (hU : ∀ i, ⇑(U i) =ᵐ[volume] u i) :
    2 * (∑ i, ⟪U i,F i⟫_ℝ) -
        (∑ k, ∫ x, ∑ i, ∑ j, partialD (fun y => A k y i j) k x * (u i x * u j x)) ≤
      (1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2)) * (∑ i, ‖U i‖ ^ 2) +
        ∑ i, ‖F i‖ ^ 2 := by
  have hp (k : Axis) :
      -(∫ x, ∑ i, ∑ j, partialD (fun y => A k y i j) k x * (u i x * u j x)) ≤
        (N * (Fintype.card ι : ℝ) ^ 2) * ∑ i, ‖U i‖ ^ 2 := (neg_le_abs _).trans
    (wave_coefficient_energy_bound (fun x i j => partialD (fun y => A k y i j) k x) u U hN
      (fun i j => (((hA k i j).fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous)
      (fun x i j => by simpa only [Real.norm_eq_abs] using hbound k i j x) hU)
  have hs : -(∑ k, ∫ x, ∑ i, ∑ j, partialD (fun y => A k y i j) k x * (u i x * u j x)) ≤
      3 * ((N * (Fintype.card ι : ℝ) ^ 2) * ∑ i, ‖U i‖ ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ _k : Axis, (N * (Fintype.card ι : ℝ) ^ 2) * ∑ i, ‖U i‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => hp k
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hf (i : ι) : 2 * ⟪U i,F i⟫_ℝ ≤ ‖U i‖ ^ 2 + ‖F i‖ ^ 2 := by
    have h := real_inner_le_norm (U i) (F i)
    nlinarith only [h,sq_nonneg (‖U i‖ - ‖F i‖)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  nlinarith only [hs,hsum]

end QG.Scalar.Fields
