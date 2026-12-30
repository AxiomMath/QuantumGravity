import QG.Scalar.Fields.Peierls.WaitMomentumFourier

/-! The integrated remainder and the angular Fourier summation of the momentum flux. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology FourierTransform SchwartzMap InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry
open QG.Scalar.Geometry (SpatialLpJets FourierLp)
open private angularScaleLp angularScaleLp_ae angularRep angularRep_qmp angularFactor angularUnit
  from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem integral_fourier_pair {f : Space3 → ℂ}
    (hf : Integrable f) (φ : 𝓢(Space3, ℂ)) :
    (∫ x, φ x * 𝓕 f x) = ∫ ξ, (𝓕 φ) ξ * f ξ := by
  have hcont : Continuous (fun z : Space3 × Space3 => ((innerₗ Space3) z.1) z.2) := by
    change Continuous (fun z : Space3 × Space3 => ⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
    ext x y
    exact real_inner_comm x y
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont hf φ.integrable
  rw [hflip] at hs
  change (∫ ξ, 𝓕 f ξ • φ ξ) = ∫ x, f x • 𝓕 (⇑φ) x at hs
  simpa only [smul_eq_mul, mul_comm, SchwartzMap.fourier_coe] using hs

private theorem fourier_ae_eq_Lp_of_integrable {f : Space3 → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    (𝓕 f) =ᵐ[volume] (⇑(𝓕 (hf₂.toLp f) : FourierLp)) := by
  let F : FourierLp := 𝓕 (hf₂.toLp f)
  have hbounded : (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr hf).toLp :
      Space3 → ℂ) = 𝓕 f := Real.fourierTransform_toLp _
  have hcont : Continuous (𝓕 f) := by
    rw [← hbounded]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  let ψ := Complex.ofRealCLM ∘ φ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hψ := Complex.ofRealCLM.contDiff.comp hφ
  let Ψ := hψc.toSchwartzMap hψ
  change (∫ x, Ψ x * 𝓕 f x) = ∫ x, Ψ x * F x
  rw [integral_fourier_pair hf Ψ]
  calc
    (∫ ξ, (𝓕 Ψ) ξ * f ξ) = ∫ ξ, (𝓕 Ψ) ξ * hf₂.toLp f ξ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with ξ hξ
      rw [hξ]
    _ = ∫ x, Ψ x * F x := by
      have he := congrArg (fun T : TemperedDistribution Space3 ℂ => T Ψ)
        (Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f))
      simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, F] using he

private theorem angularFourierL2_bounded {R : Function3} (hR : Integrable R)
    (hR₂ : MemLp R 2 volume) :
    ∃ C : ℝ, ∀ᵐ k : Space3 ∂volume, ‖angularFourierL2 (hR₂.toLp R) k‖ ≤ C := by
  let r := Complex.ofRealCLM ∘ R
  have hr₁ : Integrable r := Complex.ofRealCLM.integrable_comp hR
  have hr₂ : MemLp r 2 volume := Complex.ofRealCLM.comp_memLp' hR₂
  have he : Complex.ofRealCLM.compLpL 2 volume (hR₂.toLp R) = hr₂.toLp r := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (hR₂.toLp R),
      hR₂.coeFn_toLp,hr₂.coeFn_toLp] with k h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    rfl
  refine ⟨‖angularFactor‖ * ∫ x, ‖r x‖,?_⟩
  change ∀ᵐ k ∂volume, ‖angularScaleLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume (hR₂.toLp R))) k‖ ≤ _
  rw [he]
  filter_upwards [angularScaleLp_ae (𝓕 (hr₂.toLp r)),angularRep_qmp.ae
    (fourier_ae_eq_Lp_of_integrable hr₁ hr₂).symm] with k hA hk
  rw [hA,angularRep,hk,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ Space3) r (angularUnit⁻¹ • k)

/-- A smooth (L^2) momentum with a flux decomposition has integrable
infrared Fourier energy with the full inverse-frequency weight. -/
theorem MomentumFlux.fourier_memLp_invNorm {f : Function3} (hf : MemLp f 2 volume)
    (h : MomentumFlux f) :
    MemLp (fun k => (‖k‖⁻¹ : ℝ) • angularFourierL2 (hf.toLp f) k) 2 volume := by
  obtain ⟨F,hF,R,hR,he⟩ := h
  let d (i : Axis) := ScalarModel.partialD (F i) i
  have hd (i : Axis) : MemLp (d i) 2 volume := ((hF i).diff i).value
  have hSum : MemLp (fun x => ∑ i : Axis, d i x) 2 volume := memLp_finsetSum _ fun i _ => hd i
  have hR₂ : MemLp R 2 volume := by
    apply (hf.sub hSum).ae_eq (.of_forall fun x => ?_)
    change f x - (∑ i, d i x) = R x
    rw [congrFun he x]
    exact add_sub_cancel_left _ _
  have hEq : hf.toLp f = (∑ i : Axis, (hd i).toLp (d i)) + hR₂.toLp R := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, ae_all_iff.mpr (fun i => (hd i).coeFn_toLp),hR₂.coeFn_toLp,
      Lp.coeFn_add (∑ i : Axis, (hd i).toLp (d i)) (hR₂.toLp R),
      Lp.coeFn_finsetSum Finset.univ (fun i : Axis => (hd i).toLp (d i))] with k hf hd hR hA hS
    rw [hf,hA,Pi.add_apply,hS,hR]
    simp_rw [Finset.sum_apply,hd]
    exact congrFun he k
  obtain ⟨C,hC⟩ := angularFourierL2_bounded hR hR₂
  apply momentumFourier_memLp_invNorm (Lp.memLp _) (fun i => Lp.memLp (angularFourierL2
    ((hF i).value.toLp (F i)))) hC
  rw [hEq,map_add,map_sum]
  filter_upwards [Lp.coeFn_add (∑ i : Axis, angularFourierL2 ((hd i).toLp (d i)))
      (angularFourierL2 (hR₂.toLp R)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i : Axis => angularFourierL2 ((hd i).toLp (d i))),
    ae_all_iff.mpr (fun i => angularFourierL2_partialD (hF i) i)] with k hA hS hDeriv
  rw [hA,Pi.add_apply,hS]
  exact congrArg (fun s => s + angularFourierL2 (hR₂.toLp R) k)
    (Finset.sum_congr rfl fun i _ => hDeriv i)

end QG.Scalar.Fields
