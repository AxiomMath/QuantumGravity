import QG.Boson.AnnularTests
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.ScalarModel.Packets

/-! Independent annular products separate ordered screened sectors. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests

open private annularCutoff scalar_ae_zero_on_box momentumBox from QG.Boson.AnnularTests
open private annular_profile from QG.Scalar.Fields.Reconstruction.ReadingBasis

private theorem ordered_cutoff_coordinate_zero {n : ℕ} {v : Sector n} (hv : Ordered v)
    (h : ∀ f : Fin n → Amp, (∀ j, Annular (f j)) → sectorInner (productLabel f) v = 0)
    (a : Spins n) {R : ℝ} {χ : Space3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hrange : ∀ k, χ k ∈ Set.Icc 0 1) (hsub : tsupport χ ⊆ Metric.closedBall 0 R)
    (hzero : 0 ∉ tsupport χ) :
    (fun k : Shell n => (∏ j, (χ (k j) : ℂ)) * v k a) =ᵐ[volume] 0 := by
  let χc : Space3 → ℂ := fun k => (χ k : ℂ)
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hSupport : tsupport χc = tsupport χ := by
    unfold tsupport
    congr 1
    ext k
    simp [χc]
  let g (k : Shell n) := (∏ j, χc (k j)) * v k a
  have hg : MemLp g 2 volume := by
    apply (hv.1 a).mono (f := g) ?_ ?_
    · apply AEStronglyMeasurable.mul _ (hv.1 a).aestronglyMeasurable
      apply Finset.aestronglyMeasurable_fun_prod
      intro j _
      exact (hχc.continuous.measurable.comp (measurable_pi_apply j)).aestronglyMeasurable
    · refine ae_of_all _ fun k => ?_
      rw [show g k = _ from rfl, norm_mul, norm_prod]
      have hnorm (j : Fin n) : ‖χc (k j)‖ ≤ 1 := by
        simpa only [χc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrange (k j)).1]
          using (hrange (k j)).2
      have hProd : (∏ j, ‖χc (k j)‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => norm_nonneg (χc (k j))) (fun j _ => hnorm j)
      exact mul_le_of_le_one_left (norm_nonneg _) hProd
  have hOutside (k : Shell n) (hk : k ∉ momentumBox n R) : g k = 0 := by
    change ¬ ∀ j, ‖k j‖ ≤ R at hk
    obtain ⟨j, hj⟩ := not_forall.mp hk
    have hjZero : χc (k j) = 0 := by
      by_contra hne
      have hm := subset_tsupport χc hne
      rw [hSupport] at hm
      exact hj (by simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hm)
    have hProd : (∏ l, χc (k l)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hjZero
    simp only [g, hProd, zero_mul]
  apply scalar_ae_zero_on_box hg hOutside
  intro b hCompact hSmooth
  let q (j : Fin n) : Space3 → ℂ := χc * b j
  let f (j : Fin n) : Amp := fun k => q j k • screenCoordinate (a j) k
  have hf (j : Fin n) : Annular (f j) :=
    annular_profile (a j) (hχc.mul (hSmooth j)) (hCompact j).mul_left
      (fun h0 => hzero (hSupport ▸ tsupport_mul_subset_left h0))
  rw [← h f hf, sectorInner]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 fun j : Fin n => Measure.ae_eval_ne (fun _ => volume) j (0 : Space3),
    hv.2] with k hk hScreen
  simp only [f, productLabel, Pi.smul_apply, smul_eq_mul, map_prod, map_mul,
    Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_coordinate_products k a (v k) hk hScreen]
  simp only [g, q, Pi.mul_apply, map_mul, χc, Complex.conj_ofReal, Finset.prod_mul_distrib]
  ring

/-- Pairings with independent smooth annular packets determine every
square-integrable sector satisfying the physical screen on each leg. -/
theorem ordered_zero_of_annular {n : ℕ} {v : Sector n} (hv : Ordered v)
    (h : ∀ f : Fin n → Amp, (∀ j, Annular (f j)) → sectorInner (productLabel f) v = 0) :
    v =ᵐ[volume] 0 := by
  classical
  choose χ hχ hSmooth hRange hSupport hZero using annularCutoff
  have hTest (a : Spins n) (m : ℕ) :
      ∀ᵐ k : Shell n ∂volume, (∏ j, (χ m (k j) : ℂ)) * v k a = 0 :=
    ordered_cutoff_coordinate_zero hv h a (hSmooth m) (hRange m) (hSupport m) (hZero m)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hTest a),
    ae_all_iff.2 fun j : Fin n => Measure.ae_eval_ne (fun _ => volume) j (0 : Space3)] with k hk hk0
  funext a
  choose M hM using fun j : Fin n => exists_nat_ge (max ‖k j‖ ‖k j‖⁻¹)
  let m : ℕ := Finset.univ.sup M
  have hm (j : Fin n) : max ‖k j‖ ‖k j‖⁻¹ < (m : ℝ) + 1 := by
    have hj : M j ≤ m := Finset.le_sup (Finset.mem_univ j)
    have hj' : (M j : ℝ) ≤ m := by exact_mod_cast hj
    exact ((hM j).trans hj').trans_lt (lt_add_one _)
  have hAnnular (j : Fin n) : k j ∈ (χ m).support := by
    rw [hχ m]
    refine ⟨?_, (le_max_left _ _).trans_lt (hm j)⟩
    have hj := (le_max_right _ _).trans_lt (hm j)
    calc
      ((m : ℝ) + 1)⁻¹ < (‖k j‖⁻¹)⁻¹ :=
        inv_strictAnti₀ (inv_pos.mpr (norm_pos_iff.mpr (hk0 j))) hj
      _ = ‖k j‖ := inv_inv _
  have hProd : (∏ j, (χ m (k j) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Complex.ofReal_ne_zero.mpr (hAnnular j)
  exact (mul_eq_zero.mp (hk a m)).resolve_left hProd

end QG.Scalar.Scattering
