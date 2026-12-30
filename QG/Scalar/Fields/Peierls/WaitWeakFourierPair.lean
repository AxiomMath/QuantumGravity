import QG.Scalar.Fields.Peierls.WaitBoundaryFourier
import QG.Scalar.Fields.Peierls.WaitMomentumFourier
import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import QG.Scalar.Geometry.Dirichlet.ScalarApprox

/-! The homogeneous Fourier pairing of a spatial configuration and a momentum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private scalarCutoffTest spatial_sub cutoffDefect cutoffDefect_smooth
  cutoffDefect_mul_l2 cutoffDefect_mul_l6 from QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff
open private angularFourierL2_spatial_product from QG.Scalar.Fields.Peierls.WaitBoundaryFourier

private def normalFrequency (j : Axis) (k : Space3) : ℂ :=
  Complex.I * ((k j / ‖k‖ : ℝ) : ℂ)

private theorem normalFrequency_bound (j : Axis) (k : Space3) : ‖normalFrequency j k‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,normalFrequency]
  · simp only [normalFrequency,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_div,
      Real.norm_eq_abs,abs_norm]
    exact (div_le_iff₀ (norm_pos_iff.mpr hk)).mpr (by
      simpa only [one_mul, ← Real.norm_eq_abs] using PiLp.norm_apply_le k j)

/-- An angular component of the weighted Fourier momentum. -/
def angularMomentumDirection (j : Axis) (p : FourierLp) : FourierLp :=
  waveL2Multiplier (w := normalFrequency j) (by unfold normalFrequency; fun_prop)
    (normalFrequency_bound j) p

private theorem angularMomentumDirection_ae (j : Axis) (p : FourierLp) :
    ⇑(angularMomentumDirection j p) =ᵐ[volume] fun k => normalFrequency j k * p k :=
  waveL2Multiplier_ae _ _ p

private theorem normalFrequency_partition {k : Space3} (hk : k ≠ 0) :
    (∑ j : Axis, conj (Complex.I * (k j : ℂ)) *
      (normalFrequency j k * ((‖k‖⁻¹ : ℝ) : ℂ))) = 1 := by
  have hsq : (∑ j : Axis, (k j : ℂ) ^ 2) = (‖k‖ : ℂ) ^ 2 := by
    exact_mod_cast (by
      rw [EuclideanSpace.norm_sq_eq]
      simp : (∑ j : Axis, (k j) ^ 2) = ‖k‖ ^ 2)
  have hN : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have he (j : Axis) : conj (Complex.I * (k j : ℂ)) *
      (normalFrequency j k * ((‖k‖⁻¹ : ℝ) : ℂ)) = (k j : ℂ)^2 * ((‖k‖ : ℂ)^2)⁻¹ := by
    simp only [normalFrequency,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_mul,
      Complex.ofReal_inv, div_eq_mul_inv, neg_mul]
    linear_combination -(k j : ℂ)^2 * (‖k‖ : ℂ)⁻¹ ^ 2 * Complex.I_sq
  simp only [he, ← Finset.sum_mul, hsq, mul_inv_cancel₀ (pow_ne_zero _ hN)]

private theorem spatialProduct_eq_directional_inner {f g : Function3}
    (hf : SpatialLpJets 2 1 f) (hg : MemLp g 2 volume)
    (hg₀ : MemLp (fun k => ‖k‖⁻¹ • angularFourierL2 (hg.toLp g) k) 2 volume) :
    (∫ x, f x * g x) = ∑ j : Axis,
      (⟪angularFourierL2 ((hf.diff j).value.toLp (partialD f j)),
        angularMomentumDirection j (hg₀.toLp _)⟫_ℂ).re := by
  let F := angularFourierL2 (hf.value.toLp f)
  let P := angularFourierL2 (hg.toLp g)
  let Z := hg₀.toLp _
  let V (j : Axis) := angularFourierL2 ((hf.diff j).value.toLp (partialD f j))
  let R (j : Axis) := angularMomentumDirection j Z
  have he : (fun k => ∑ j : Axis, ⟪V j k, R j k⟫_ℂ) =ᵐ[volume] fun k => conj (F k) * P k := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3),
      ae_all_iff.mpr (fun j => angularFourierL2_partialD hf j),
      ae_all_iff.mpr (fun j => angularMomentumDirection_ae j Z), hg₀.coeFn_toLp] with k hk hj hr hz
    have hh (j : Axis) : ⟪V j k, R j k⟫_ℂ =
        (conj (Complex.I * (k j : ℂ)) * (normalFrequency j k * ((‖k‖⁻¹ : ℝ) : ℂ))) *
          (conj (F k) * P k) := by
      change Z k = (‖k‖⁻¹ : ℝ) • P k at hz
      simp only [V,R,RCLike.inner_apply', hj j, hr j,hz, F, P, Complex.real_smul, map_mul]
      ring
    simp_rw [hh, ← Finset.sum_mul, normalFrequency_partition hk, one_mul]
  have hI (j : Axis) : Integrable (fun k => ⟪V j k, R j k⟫_ℂ) := L2.integrable_inner _ _
  rw [angularFourierL2_spatial_product hf.value hg]
  change (∫ k, conj (F k) * P k).re = ∑ j : Axis, (⟪V j,R j⟫_ℂ).re
  simp_rw [L2.inner_def, ← Complex.re_sum, ← integral_finsetSum _ (fun j _ => hI j)]
  rw [integral_congr_ae he]

/-- The mixed configuration–momentum integral with the actual spatial
cutoff has a limit in homogeneous Fourier duality. The momentum needs
one inverse power of angular frequency, while the configuration needs
only L⁶ and its spatial gradient in L². -/
theorem spatialCutoff_product_tendsto_of_inverseFourier {f g : Function3}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hf₆ : MemLp f 6 volume)
    (hfD : ∀ j, MemLp (partialD f j) 2 volume) (hg : MemLp g 2 volume)
    (hg₀ : MemLp (fun k => ‖k‖⁻¹ • angularFourierL2 (hg.toLp g) k) 2 volume) :
    Tendsto (fun n => ∫ x, sobolevCutoff n x * (f x * g x)) atTop
      (𝓝 (∑ j : Axis, (⟪angularFourierL2 ((hfD j).toLp (partialD f j)),
        angularMomentumDirection j (hg₀.toLp _)⟫_ℂ).re)) := by
  let F (n : ℕ) := scalarCutoffTest f hf n
  have hDef (n : ℕ) (x : Space3) : F n x = f x * sobolevCutoff n x := rfl
  have hJets (n : ℕ) : SpatialLpJets 2 1 (F n : Function3) := by
    refine ⟨fun m => (F n).smooth m, fun l hl => ?_⟩
    rw [← testDerivatives_apply]
    exact (testDerivatives l (F n)).memLp 2 volume
  have hConv (j : Axis) : Tendsto (fun n =>
      ((hJets n).diff j).value.toLp (partialD (F n) j)) atTop
      (𝓝 ((hfD j).toLp (partialD f j))) := by
    have hlim : Tendsto (fun n => lpNorm (partialD f j - partialD (F n) j) 2 volume)
        atTop (𝓝 0) := by
      have hF (n : ℕ) : f - (F n : Function3) = f * cutoffDefect n := by
        funext x
        change f x - F n x = f x * (1 - sobolevCutoff n x)
        rw [hDef,mul_sub,mul_one]
      have hIdentity (n : ℕ) : partialD f j - partialD (F n) j =
          f * spatialDerivative (cutoffDefect n) [j] + partialD f j * cutoffDefect n := by
        change spatialDerivative f [j] - spatialDerivative (F n) [j] = _
        rw [← spatial_sub hf (fun m => (F n).smooth m),hF]
        change spatialDerivative (fun x => f x * cutoffDefect n x) [j] = _
        rw [spatial_product hf (cutoffDefect_smooth n)]
        funext x
        simp [spatialDerivative, productLists, add_comm]
      obtain ⟨hA,hA₀⟩ := cutoffDefect_mul_l6 hf₆ [j] (by simp)
      obtain ⟨hB,hB₀⟩ := cutoffDefect_mul_l2 (hfD j) []
      have hAB := hA₀.add hB₀
      simp only [zero_add] at hAB
      refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hAB
      rw [hIdentity]
      exact lpNorm_add_le (hA n) (by norm_num)
    have hh := tendsto_cutoffDerivative (g := F) (a := [j]) (hfD j) hlim
    refine hh.congr ?_
    intro n
    apply Lp.ext
    exact ((testD j (F n)).coeFn_toLp 2 volume).trans
      ((EventuallyEq.of_eq (testDerivatives_apply [j] (F n))).trans
        ((hJets n).diff j).value.coeFn_toLp.symm)
  have hL (j : Axis) := Complex.continuous_re.continuousAt.tendsto.comp
    (((angularFourierL2.continuous.tendsto _).comp (hConv j)).inner (tendsto_const_nhds (x := angularMomentumDirection j (hg₀.toLp _))))
  apply (tendsto_finsetSum Finset.univ (fun j _ => hL j)).congr
  intro n
  simp only [Function.comp_apply]
  rw [← spatialProduct_eq_directional_inner (hJets n) hg hg₀]
  apply integral_congr_ae
  exact .of_forall fun x => by
    change F n x * g x = sobolevCutoff n x * (f x * g x)
    rw [hDef]
    ring

private theorem spatialCutoff_product_spectral_pair {f g : Function3} {q : Space3 → ℂ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hf₆ : MemLp f 6 volume)
    (hfD : ∀ j, MemLp (partialD f j) 2 volume) (hg : MemLp g 2 volume)
    (hg₀ : MemLp (fun k => ‖k‖⁻¹ • angularFourierL2 (hg.toLp g) k) 2 volume)
    (hq : ∀ j, ⇑(angularFourierL2 ((hfD j).toLp (partialD f j))) =ᵐ[volume]
      (fun k => Complex.I * (k j : ℂ) * q k)) :
    Integrable (fun k => conj (q k) * angularFourierL2 (hg.toLp g) k) ∧
      Tendsto (fun n => ∫ x, sobolevCutoff n x * (f x * g x)) atTop
        (𝓝 ((∫ k, conj (q k) * angularFourierL2 (hg.toLp g) k).re)) := by
  let P := angularFourierL2 (hg.toLp g)
  let Z := hg₀.toLp _
  let V (j : Axis) := angularFourierL2 ((hfD j).toLp (partialD f j))
  let R (j : Axis) := angularMomentumDirection j Z
  have he : (fun k => ∑ j : Axis, ⟪V j k, R j k⟫_ℂ) =ᵐ[volume] fun k => conj (q k) * P k := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3),
      ae_all_iff.mpr hq,
      ae_all_iff.mpr (fun j => angularMomentumDirection_ae j Z), hg₀.coeFn_toLp] with k hk hj hr hz
    have hh (j : Axis) : ⟪V j k, R j k⟫_ℂ =
        (conj (Complex.I * (k j : ℂ)) * (normalFrequency j k * ((‖k‖⁻¹ : ℝ) : ℂ))) *
          (conj (q k) * P k) := by
      change Z k = (‖k‖⁻¹ : ℝ) • P k at hz
      simp only [V,R,RCLike.inner_apply', hj j, hr j,hz, Complex.real_smul, map_mul]
      ring
    simp_rw [hh, ← Finset.sum_mul, normalFrequency_partition hk, one_mul]
  have hI (j : Axis) : Integrable (fun k => ⟪V j k, R j k⟫_ℂ) := L2.integrable_inner _ _
  have hL : (∑ j : Axis, (⟪V j,R j⟫_ℂ).re) = (∫ k, conj (q k) * P k).re := by
    simp_rw [L2.inner_def, ← Complex.re_sum, ← integral_finsetSum _ (fun j _ => hI j)]
    rw [integral_congr_ae he]
  exact ⟨(integrable_finsetSum _ fun j _ => hI j).congr he,
    hL ▸ spatialCutoff_product_tendsto_of_inverseFourier hf hf₆ hfD hg hg₀⟩

/-- With an identified angular spectrum of the gradient, the cutoff
limit is the real Fourier pairing with the unweighted momentum spectrum. -/
theorem spatialCutoff_product_tendsto_of_spectra {f g : Function3} {q : Space3 → ℂ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hf₆ : MemLp f 6 volume)
    (hfD : ∀ j, MemLp (partialD f j) 2 volume) (hg : MemLp g 2 volume)
    (hg₀ : MemLp (fun k => ‖k‖⁻¹ • angularFourierL2 (hg.toLp g) k) 2 volume)
    (hq : ∀ j, ⇑(angularFourierL2 ((hfD j).toLp (partialD f j))) =ᵐ[volume]
      (fun k => Complex.I * (k j : ℂ) * q k)) :
    Tendsto (fun n => ∫ x, sobolevCutoff n x * (f x * g x)) atTop
      (𝓝 ((∫ k, conj (q k) * angularFourierL2 (hg.toLp g) k).re)) :=
  (spatialCutoff_product_spectral_pair hf hf₆ hfD hg hg₀ hq).2

end QG.Scalar.Fields
