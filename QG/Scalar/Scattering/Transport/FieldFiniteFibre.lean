import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak decay tested against varying bounded families of finite-dimensional fibre sections. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

set_option autoImplicit false

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem fieldFiniteFibre_norm_sq {a : Y → ℂ} (ha : MemLp a 2 ν) :
    ‖ha.toLp a‖ ^ 2 = ∫ y, ‖a y‖ ^ 2 ∂ν := by
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    L2.inner_def, ← integral_ofReal]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp] with y hy
  simp only [hy, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

private theorem fieldFiniteFibre_inner {a b : Y → ℂ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    ⟪ha.toLp a, hb.toLp b⟫_ℂ = ∫ y, conj (a y) * b y ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y hya hyb
  rw [hya, hyb, RCLike.inner_apply']

private theorem fieldFiniteFibre_projection_bound {u v : ℕ → Y → ℂ}
    (hu : ∀ j, MemLp (u j) 2 ν) (hv : ∀ j, MemLp (v j) 2 ν)
    (hweak : ∀ z : Y → ℂ, MemLp z 2 ν →
      Tendsto (fun j => ∫ y, conj (z y) * u j y ∂ν) atTop (𝓝 0))
    (V : Submodule ℂ (Lp ℂ 2 ν)) [FiniteDimensional ℂ V]
    (hV : ∀ j, ∃ g ∈ V, ∀ᵐ y ∂ν, g y = v j y) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ j,
      ‖∫ y, conj (v j y) * u j y ∂ν‖ ≤ Real.sqrt (∫ y, ‖v j y‖ ^ 2 ∂ν) * b j := by
  let U (j : ℕ) := (hu j).toLp (u j)
  let W (j : ℕ) : V := ⟨(hv j).toLp (v j), by
    obtain ⟨g, hg, heq⟩ := hV j
    have h : (hv j).toLp (v j) = g := Lp.ext ((hv j).coeFn_toLp.trans (Filter.EventuallyEq.symm heq))
    rwa [h]⟩
  let B := stdOrthonormalBasis ℂ V
  have hCoefficient (i : Fin (Module.finrank ℂ V)) :
      Tendsto (fun j => ⟪(B i : Lp ℂ 2 ν), U j⟫_ℂ) atTop (𝓝 0) := by
    refine (hweak _ (Lp.memLp (B i : Lp ℂ 2 ν))).congr fun j => ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu j).coeFn_toLp] with y hy
    rw [RCLike.inner_apply']
    rw [show U j y = u j y from hy]
  have hProj : Tendsto (fun j => V.orthogonalProjectionOnto (U j)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (s := Finset.univ) fun i _ =>
      (hCoefficient i).smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => B i) atTop (𝓝 (B i)))
    simpa only [zero_smul, Finset.sum_const_zero, B.orthogonalProjectionOnto_apply_eq_sum] using h
  refine ⟨fun j => ‖V.orthogonalProjectionOnto (U j)‖, by simpa only [norm_zero] using hProj.norm,
    fun j => ?_⟩
  rw [← fieldFiniteFibre_inner (hv j) (hu j), ← fieldFiniteFibre_norm_sq (hv j),
    Real.sqrt_sq (norm_nonneg _)]
  change ‖⟪(W j : Lp ℂ 2 ν), U j⟫_ℂ‖ ≤ ‖W j‖ * ‖V.orthogonalProjectionOnto (U j)‖
  rw [← V.inner_orthogonalProjectionOnto_eq_of_mem_left (W j) (U j)]
  exact norm_inner_le_norm _ _

private theorem fieldFiniteFibre_excess_le {a b v δ : ℝ} (hδ : 0 < δ)
    (h : a ≤ v * b) : max (a - δ * v ^ 2) 0 ≤ b ^ 2 / (4 * δ) := by
  refine max_le ?_ (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 4 * δ)).mpr
  nlinarith [sq_nonneg (2 * δ * v - b), mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * δ)]

/-- A common square-integrable majorant and a.e. weak convergence on the fibres
suffice for testing against bounded, varying vectors in fixed finite-dimensional
subspaces at almost every base point. The subspace choice need not be measurable. -/
theorem fieldFiniteFibre_pair_tendsto [SigmaFinite μ] [SigmaFinite ν]
    (u v : ℕ → X × Y → ℂ) (hu : ∀ j, MemLp (u j) 2 (μ.prod ν))
    (hv : ∀ j, MemLp (v j) 2 (μ.prod ν))
    (hdom : ∃ d : X × Y → ℝ, MemLp d 2 (μ.prod ν) ∧
      ∀ j, ∀ᵐ z ∂μ.prod ν, ‖u j z‖ ≤ d z)
    (hbound : ∃ C : ℝ, ∀ j, (∫ z, ‖v j z‖ ^ 2 ∂μ.prod ν) ≤ C)
    (hweak : ∀ᵐ x ∂μ, ∀ z : Y → ℂ, MemLp z 2 ν →
      Tendsto (fun j => ∫ y, conj (z y) * u j (x,y) ∂ν) atTop (𝓝 0))
    (hfinite : ∀ᵐ x ∂μ, ∃ V : Submodule ℂ (Lp ℂ 2 ν), FiniteDimensional ℂ V ∧
      ∀ j, ∃ g ∈ V, ∀ᵐ y ∂ν, g y = v j (x,y)) :
    Tendsto (fun j => ∫ z, conj (v j z) * u j z ∂μ.prod ν) atTop (𝓝 0) := by
  obtain ⟨d, hd, hD⟩ := hdom
  obtain ⟨C, hC⟩ := hbound
  let F (j : ℕ) (x : X) := ∫ y, conj (v j (x,y)) * u j (x,y) ∂ν
  let M (j : ℕ) (x : X) := ∫ y, ‖v j (x,y)‖ ^ 2 ∂ν
  let D (x : X) := ∫ y, d (x,y) ^ 2 ∂ν
  have hProduct (j : ℕ) : Integrable (fun z => conj (v j z) * u j z) (μ.prod ν) := by
    have hConj := (hv j).congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (hv j).aestronglyMeasurable)
      (Eventually.of_forall fun z => (Complex.norm_conj (v j z)).symm)
    exact hConj.integrable_mul (hu j)
  have hMass (j : ℕ) : Integrable (fun z => ‖v j z‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm (hv j).aestronglyMeasurable).mp (hv j)
  have hDomSq : Integrable (fun z => d z ^ 2) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hFInt (j : ℕ) : Integrable (F j) μ := (hProduct j).integral_prod_left
  have hMInt (j : ℕ) : Integrable (M j) μ := (hMass j).integral_prod_left
  have hDInt : Integrable D μ := hDomSq.integral_prod_left
  have hMNonneg (j : ℕ) (x : X) : 0 ≤ M j x := integral_nonneg fun _ => sq_nonneg _
  have hDNonneg (x : X) : 0 ≤ D x := integral_nonneg fun _ => sq_nonneg _
  have hUSection : ∀ᵐ x ∂μ, ∀ j, MemLp (fun y => u j (x,y)) 2 ν :=
    ae_all_iff.mpr fun j => trialMemLp_section (hu j)
  have hVSection : ∀ᵐ x ∂μ, ∀ j, MemLp (fun y => v j (x,y)) 2 ν :=
    ae_all_iff.mpr fun j => trialMemLp_section (hv j)
  have hDomSection : ∀ᵐ x ∂μ, ∀ j, ∀ᵐ y ∂ν, ‖u j (x,y)‖ ≤ d (x,y) :=
    ae_all_iff.mpr fun j => Measure.ae_ae_of_ae_prod (hD j)
  have hEnvelope (j : ℕ) : ∀ᵐ x ∂μ, ‖F j x‖ ≤ Real.sqrt (M j x) * Real.sqrt (D x) := by
    filter_upwards [hUSection, hVSection, hDomSection, hDomSq.prod_right_ae] with x hux hvx hdx hdx'
    have hNorm : ‖(hux j).toLp (fun y => u j (x,y))‖ ^ 2 ≤ D x := by
      rw [fieldFiniteFibre_norm_sq (hux j)]
      apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm (hux j).aestronglyMeasurable).mp (hux j)) hdx'
      exact (hdx j).mono fun y hy => by
        have hzero : 0 ≤ ‖u j (x,y)‖ := norm_nonneg _
        nlinarith
    have hU : ‖(hux j).toLp (fun y => u j (x,y))‖ ≤ Real.sqrt (D x) := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hNorm
    change ‖∫ y, conj (v j (x,y)) * u j (x,y) ∂ν‖ ≤ Real.sqrt (M j x) * Real.sqrt (D x)
    rw [← fieldFiniteFibre_inner (hvx j) (hux j)]
    change _ ≤ Real.sqrt (∫ y, ‖v j (x,y)‖ ^ 2 ∂ν) * Real.sqrt (D x)
    rw [← fieldFiniteFibre_norm_sq (hvx j), Real.sqrt_sq (norm_nonneg _)]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
  have hDecay : ∀ᵐ x ∂μ, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ j, ‖F j x‖ ≤ Real.sqrt (M j x) * b j := by
    filter_upwards [hUSection, hVSection, hweak, hfinite] with x hux hvx hwx hfx
    obtain ⟨V, hV, hvxV⟩ := hfx
    let := hV
    exact fieldFiniteFibre_projection_bound hux hvx hwx V hvxV
  have hMTotal (j : ℕ) : (∫ x, M j x ∂μ) ≤ C := by
    rw [← integral_prod _ (hMass j)]
    exact hC j
  have hCNonneg : 0 ≤ C := (integral_nonneg (hMNonneg 0)).trans (hMTotal 0)
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun j => ha.trans_le (norm_nonneg _), fun ε hε => ?_⟩
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  let R (j : ℕ) (x : X) := max (‖F j x‖ - δ * M j x) 0
  have hRNonneg (j : ℕ) (x : X) : 0 ≤ R j x := le_max_right _ _
  have hRMeas (j : ℕ) : AEStronglyMeasurable (R j) μ :=
    (((hFInt j).aestronglyMeasurable.norm.sub ((hMInt j).aestronglyMeasurable.const_mul δ)).aemeasurable.max
      aemeasurable_const).aestronglyMeasurable
  have hRBound (j : ℕ) : ∀ᵐ x ∂μ, ‖R j x‖ ≤ D x / (4 * δ) := by
    filter_upwards [hEnvelope j] with x hx
    have h := fieldFiniteFibre_excess_le hδ hx
    rw [Real.sq_sqrt (hMNonneg j x), Real.sq_sqrt (hDNonneg x)] at h
    simpa only [Real.norm_of_nonneg (hRNonneg j x), R] using h
  have hRInt (j : ℕ) : Integrable (R j) μ :=
    (hDInt.div_const (4 * δ)).mono' (hRMeas j) (hRBound j)
  have hRDecay : ∀ᵐ x ∂μ, Tendsto (fun j => R j x) atTop (𝓝 0) := by
    filter_upwards [hDecay] with x hx
    obtain ⟨b, hb, h⟩ := hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (g := fun _ : ℕ => 0) (h := fun j => b j ^ 2 / (4 * δ)) ?_ (hRNonneg · x) ?_
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
        (hb.pow 2).div_const (4 * δ)
    · intro j
      have h' := fieldFiniteFibre_excess_le hδ (h j)
      rwa [Real.sq_sqrt (hMNonneg j x)] at h'
  have hRTotal : Tendsto (fun j => ∫ x, R j x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (D · / (4 * δ))
      hRMeas (hDInt.div_const (4 * δ)) hRBound hRDecay
  have hδC : δ * C ≤ ε / 2 := by
    calc
      δ * C ≤ δ * (C + 1) := by gcongr; linarith
      _ = ε / 2 := by
        dsimp only [δ]
        field_simp
  filter_upwards [(tendsto_order.mp hRTotal).2 (ε / 2) (by positivity)] with j hj
  rw [integral_prod _ (hProduct j)]
  change ‖∫ x, F j x ∂μ‖ < ε
  calc
    _ ≤ ∫ x, ‖F j x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, R j x + δ * M j x ∂μ := by
      apply integral_mono (hFInt j).norm ((hRInt j).add ((hMInt j).const_mul δ))
      intro x
      change ‖F j x‖ ≤ max (‖F j x‖ - δ * M j x) 0 + δ * M j x
      linarith [le_max_left (‖F j x‖ - δ * M j x) 0]
    _ = (∫ x, R j x ∂μ) + δ * (∫ x, M j x ∂μ) :=
      by rw [integral_add (hRInt j) ((hMInt j).const_mul δ), integral_const_mul]
    _ < ε := by
      have := (mul_le_mul_of_nonneg_left (hMTotal j) hδ.le).trans hδC
      linarith

end QG.Scalar.Scattering
