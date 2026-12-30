import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import QG.ScalarModel.Waves

/-! Uniform dispersion of a Cartesian two-particle scalar kernel. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel
open private fibrePhase_measurable fibrePhase_norm from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

local notation "vol3" => (volume : Measure Space3)
local notation "volPair" => (Measure.prod vol3 volume)

private theorem kernel_conj_memLp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 ν) : MemLp (fun x => conj (f x)) 2 ν :=
  hf.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun _ => (Complex.norm_conj _).symm)

private theorem kernel_pair_memLp {u v : Space3 → ℂ}
    (hu : MemLp u 2 vol3) (hv : MemLp v 2 vol3) :
    MemLp (fun p : Space3 × Space3 => u p.1 * v p.2) 2 volPair := by
  apply (memLp_two_iff_integrable_sq_norm
    (hu.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd)).2
  change Integrable (fun p : Space3 × Space3 => ‖u p.1 * v p.2‖^2) volPair
  simp only [norm_mul, mul_pow]
  exact (hu.integrable_norm_pow (by decide : 2 ≠ 0)).mul_prod
    (hv.integrable_norm_pow (by decide : 2 ≠ 0))

private theorem kernel_cs {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {a b : X → ℂ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    (∫ x, ‖a x * b x‖ ∂ν) ≤
      Real.sqrt (∫ x, ‖a x‖^2 ∂ν) * Real.sqrt (∫ x, ‖b x‖^2 ∂ν) := by
  simp only [norm_mul]
  exact integral_mul_le_sqrt_integral_sq_mul ha.norm hb.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private def fieldKernel (F : Space3 × Space3 → ℂ) (t : ℝ)
    (p : Space3 × Space3) : ℂ :=
  cis (-(t * ‖p.1 + p.2‖)) * F p

private theorem fieldKernel_measurable {F : Space3 × Space3 → ℂ} (hm : Measurable F) (t : ℝ) :
    Measurable (fieldKernel F t) :=
  (fibrePhase_measurable ((measurable_fst.add measurable_snd).norm.const_mul t).neg).mul hm

private theorem fieldKernel_norm (F : Space3 × Space3 → ℂ) (t : ℝ) (p : Space3 × Space3) :
    ‖fieldKernel F t p‖ = ‖F p‖ := by
  rw [fieldKernel, norm_mul, fibrePhase_norm, one_mul]

private def fieldKernelOverlap (G : Space3 × Space3 → ℂ) (p : Space3 × Space3) : ℂ :=
  ∫ y, G (p.1,y) * conj (G (p.2,y))

private theorem fieldKernelOverlap_measurable {G : Space3 × Space3 → ℂ} (hG : Measurable G) :
    Measurable (fieldKernelOverlap G) := by
  have h₁ : Measurable (fun z : (Space3 × Space3) × Space3 => G (z.1.1,z.2)) :=
    hG.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun z : (Space3 × Space3) × Space3 => G (z.1.2,z.2)) :=
    hG.comp (measurable_fst.snd.prodMk measurable_snd)
  exact (h₁.mul (Complex.continuous_conj.measurable.comp h₂)).stronglyMeasurable.integral_prod_right'.measurable

private theorem fieldKernel_rows {F : Space3 × Space3 → ℂ} (hm : Measurable F)
    (hF : MemLp F 2 volPair) : ∀ᵐ x ∂vol3, MemLp (fun y => F (x,y)) 2 vol3 := by
  filter_upwards [(hF.integrable_norm_pow (by decide : 2 ≠ 0)).prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hx

private theorem kernel_cis_sub (a b : ℝ) :
    cis (a-b) = cis a * conj (cis b) := by
  rw [cis, cis, cis, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_mul, sub_eq_add_neg, mul_add]

private theorem fieldKernelOverlap_pointwise {F : Space3 × Space3 → ℂ} (hm : Measurable F)
    {x x' : Space3} (hne : x ≠ x')
    (hx : MemLp (fun y => F (x,y)) 2 vol3) (hx' : MemLp (fun y => F (x',y)) 2 vol3) :
    Tendsto (fun t => fieldKernelOverlap (fieldKernel F t) (x,x'))
      (cocompact ℝ) (𝓝 0) := by
  let A (y : Space3) := F (x,y) * conj (F (x',y))
  let B (q : Space3) := A (-x + q)
  have hmA : Measurable A := (hm.comp (measurable_const.prodMk measurable_id)).mul
    (Complex.continuous_conj.measurable.comp (hm.comp (measurable_const.prodMk measurable_id)))
  have hmB : Measurable B := hmA.comp (measurable_const.add measurable_id)
  have hA : Integrable A := hx.integrable_mul (kernel_conj_memLp hx')
  have hB : Integrable B :=
    (measurePreserving_add_left vol3 (-x)).integrable_comp_of_integrable hA
  refine (tendsto_cartesianPair_difference_oscillation (sub_ne_zero.mpr hne) hmB hB).congr fun t => ?_
  rw [← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  exact .of_forall fun y => by
    change cis (-(t * (‖x+y‖ - ‖x-x'-(x+y)‖))) * A (-x+(x+y)) =
      (cis (-(t * ‖x+y‖)) * F (x,y)) * conj (cis (-(t * ‖x'+y‖)) * F (x',y))
    rw [neg_add_cancel_left, show x-x'-(x+y) = -(x'+y) by abel, norm_neg,
      show -(t * (‖x+y‖ - ‖x'+y‖)) = -(t * ‖x+y‖) - -(t * ‖x'+y‖) by ring,
      kernel_cis_sub, map_mul]
    dsimp [A]
    ring

private theorem fieldKernelOverlap_sq_tendsto {F : Space3 × Space3 → ℂ} (hm : Measurable F)
    (hF : MemLp F 2 volPair) :
    (∀ t, MemLp (fieldKernelOverlap (fieldKernel F t)) 2 volPair) ∧
    Tendsto (fun t => ∫ p, ‖fieldKernelOverlap (fieldKernel F t) p‖^2 ∂volPair)
      (cocompact ℝ) (𝓝 0) := by
  let M (x : Space3) := ∫ y, ‖F (x,y)‖^2
  have hM : Integrable M := (hF.integrable_norm_pow (by decide : 2 ≠ 0)).integral_prod_left
  have hM₀ (x : Space3) : 0 ≤ M x := integral_nonneg fun _ => sq_nonneg _
  have hrows := fieldKernel_rows hm hF
  have hrows₂ : ∀ᵐ p : Space3 × Space3 ∂volPair,
      MemLp (fun y => F (p.1,y)) 2 vol3 ∧ MemLp (fun y => F (p.2,y)) 2 vol3 :=
    (Measure.quasiMeasurePreserving_fst.ae hrows).and (Measure.quasiMeasurePreserving_snd.ae hrows)
  have hneq : ∀ᵐ p : Space3 × Space3 ∂volPair, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (μ := vol3) (ν := vol3)
      ((isClosed_eq continuous_fst continuous_snd).measurableSet.compl)).2
    exact .of_forall fun x => by
      rw [ae_iff]
      simp
  have hDom : Integrable (fun p : Space3 × Space3 => M p.1 * M p.2) volPair := hM.mul_prod hM
  have hQ (t : ℝ) : Measurable (fieldKernelOverlap (fieldKernel F t)) :=
    fieldKernelOverlap_measurable (fieldKernel_measurable hm t)
  have hBound (t : ℝ) : ∀ᵐ p : Space3 × Space3 ∂volPair,
      ‖fieldKernelOverlap (fieldKernel F t) p‖^2 ≤ M p.1 * M p.2 := by
    filter_upwards [hrows₂] with p hp
    have hrow (x : Space3) (hx : MemLp (fun y => F (x,y)) 2 vol3) :
        MemLp (fun y => fieldKernel F t (x,y)) 2 vol3 :=
      hx.congr_norm (((fieldKernel_measurable hm t).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (.of_forall fun y => (fieldKernel_norm F t (x,y)).symm)
    have hB : ‖fieldKernelOverlap (fieldKernel F t) p‖ ≤ Real.sqrt (M p.1) * Real.sqrt (M p.2) :=
      (norm_integral_le_integral_norm _).trans (by
        simpa only [Complex.norm_conj, fieldKernel_norm, M] using
          (kernel_cs (hrow p.1 hp.1) (kernel_conj_memLp (hrow p.2 hp.2))))
    exact (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (hM₀ p.1), Real.sq_sqrt (hM₀ p.2)])
  refine ⟨fun t => (memLp_two_iff_integrable_sq_norm (hQ t).aestronglyMeasurable).2
    (hDom.mono' ((hQ t).norm.pow_const 2).aestronglyMeasurable
      ((hBound t).mono fun p hp => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp)), ?_⟩
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  rw [← integral_zero (Space3 × Space3) ℝ (μ := volPair)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : Space3 × Space3 => M p.1 * M p.2)
    (.of_forall fun t => ((hQ t).norm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun t => (hBound t).mono fun p hp => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp) hDom ?_
  filter_upwards [hrows₂, hneq] with p hp hne
  simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (fieldKernelOverlap_pointwise hm hne hp.1 hp.2).norm.pow 2

private theorem fieldKernel_test_sq_le {G : Space3 × Space3 → ℂ}
    (hmG : Measurable G) (hG : MemLp G 2 volPair)
    (hQ : MemLp (fieldKernelOverlap G) 2 volPair)
    {u v : Space3 → ℂ} (hmu : Measurable u) (hu : MemLp u 2 vol3) (hv : MemLp v 2 vol3)
    (hu₁ : (∫ x, ‖u x‖^2) ≤ 1) (hv₁ : (∫ y, ‖v y‖^2) ≤ 1) :
    ‖∫ p, G p * (u p.1 * v p.2) ∂volPair‖^2 ≤
      Real.sqrt (∫ p, ‖fieldKernelOverlap G p‖^2 ∂volPair) := by
  let U := ∫ x, ‖u x‖^2
  let M (y : Space3) := ∫ x, ‖G (x,y)‖^2
  let A (z : Space3 × Space3) := G z * u z.1
  let J (y : Space3) := ∫ x, A (x,y)
  have hA : Measurable A := hmG.mul (hmu.comp measurable_fst)
  have hJ : Measurable J := hA.stronglyMeasurable.integral_prod_left'.measurable
  have hM : Integrable M := (hG.integrable_norm_pow (by decide : 2 ≠ 0)).swap.integral_prod_left
  have hCol : ∀ᵐ y ∂vol3, MemLp (fun x => G (x,y)) 2 vol3 := by
    filter_upwards [(hG.integrable_norm_pow (by decide : 2 ≠ 0)).prod_left_ae] with y hy
    exact (memLp_two_iff_integrable_sq_norm (hmG.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hy
  have hColBound : ∀ᵐ y ∂vol3, (∫ x, ‖A (x,y)‖)^2 ≤ M y * U := by
    filter_upwards [hCol] with y hy
    exact (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) (kernel_cs hy hu) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
  have hJ₂ : MemLp J 2 vol3 := by
    apply (memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable).2
    refine (hM.mul_const U).mono' (hJ.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hColBound] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hy
  let B (z : Space3 × (Space3 × Space3)) := A (z.2.1,z.1) * conj (A (z.2.2,z.1))
  have hB : Measurable B := (hA.comp (measurable_snd.fst.prodMk measurable_fst)).mul
    (Complex.continuous_conj.measurable.comp (hA.comp (measurable_snd.snd.prodMk measurable_fst)))
  have hBint : Integrable B (Measure.prod vol3 volPair) := by
    refine (integrable_prod_iff hB.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hCol] with y hy
      have h1 : Integrable (fun x => A (x,y)) := hy.integrable_mul hu
      have h2 : Integrable (fun x => conj (A (x,y))) :=
        h1.mono (Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable)
          (.of_forall fun _ => (Complex.norm_conj _).le)
      exact h1.mul_prod h2
    · refine (hM.mul_const U).mono' hB.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hColBound] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [B, norm_mul, Complex.norm_conj]
      rw [integral_prod_mul (fun x : Space3 => ‖A (x,y)‖) (fun x : Space3 => ‖A (x,y)‖),
        ← pow_two]
      exact hy
  let W (p : Space3 × Space3) := u p.1 * conj (u p.2)
  have hW : MemLp W 2 volPair := kernel_pair_memLp hu (kernel_conj_memLp hu)
  have hW₁ : (∫ p, ‖W p‖^2 ∂volPair) ≤ 1 := calc
    _ = U^2 := by
      simp only [W, norm_mul, Complex.norm_conj, mul_pow]
      rw [integral_prod_mul (fun x : Space3 => ‖u x‖^2) (fun x : Space3 => ‖u x‖^2), ← pow_two]
    _ ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀
        (integral_nonneg (fun x : Space3 => sq_nonneg ‖u x‖)) hu₁ 2
  have hGram : ((∫ y, ‖J y‖^2 : ℝ) : ℂ) =
      ∫ p, fieldKernelOverlap G p * W p ∂volPair := calc
    _ = ∫ y, ∫ p, B (y,p) ∂volPair := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact .of_forall fun y => by
        change ((‖J y‖^2 : ℝ) : ℂ) = ∫ p, A (p.1,y) * conj (A (p.2,y)) ∂volPair
        rw [integral_prod_mul (fun x : Space3 => A (x,y)) (fun x : Space3 => conj (A (x,y))),
          integral_conj, Complex.mul_conj']
        norm_cast
    _ = ∫ z, B z ∂(Measure.prod vol3 volPair) := (integral_prod B hBint).symm
    _ = _ := by
      rw [integral_prod_symm _ hBint]
      apply integral_congr_ae
      exact .of_forall fun p => by
        change (∫ y, B (y,p)) = (∫ y, G (p.1,y) * conj (G (p.2,y))) * W p
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact .of_forall fun y => by
          simp only [B, A, W, map_mul]
          ring
  have hJbound : (∫ y, ‖J y‖^2) ≤ Real.sqrt (∫ p, ‖fieldKernelOverlap G p‖^2 ∂volPair) := calc
    _ = ‖((∫ y, ‖J y‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    _ = ‖∫ p, fieldKernelOverlap G p * W p ∂volPair‖ := by rw [hGram]
    _ ≤ Real.sqrt (∫ p, ‖fieldKernelOverlap G p‖^2 ∂volPair) *
        Real.sqrt (∫ p, ‖W p‖^2 ∂volPair) :=
      (norm_integral_le_integral_norm _).trans (kernel_cs hQ hW)
    _ ≤ _ := by
      simpa only [Real.sqrt_one, mul_one] using
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW₁) (Real.sqrt_nonneg _)
  have hInt : Integrable (fun p : Space3 × Space3 => G p * (u p.1 * v p.2)) volPair :=
    hG.integrable_mul (kernel_pair_memLp hu hv)
  have hPair : (∫ p, G p * (u p.1 * v p.2) ∂volPair) = ∫ y, J y * v y := by
    rw [integral_prod_symm _ hInt]
    simp only [J, ← integral_mul_const, A, mul_assoc]
  rw [hPair]
  calc
    _ ≤ (Real.sqrt (∫ y, ‖J y‖^2) * Real.sqrt (∫ y, ‖v y‖^2))^2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_integral_le_integral_norm _).trans (kernel_cs hJ₂ hv)) 2
    _ = (∫ y, ‖J y‖^2) * (∫ y, ‖v y‖^2) := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    _ ≤ ∫ y, ‖J y‖^2 := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hv₁ (integral_nonneg (fun _ => sq_nonneg _))
    _ ≤ _ := hJbound

/-- A square-integrable Cartesian kernel with the two-leg null phase
decays uniformly over the two scalar L² unit balls at either time end. -/
theorem fieldKernel_decay {F : Space3 × Space3 → ℂ} (hF : MemLp F 2 volPair)
    (out : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in times out, ∀ u v : Space3 → ℂ,
      MemLp u 2 vol3 → MemLp v 2 vol3 →
      (∫ x, ‖u x‖^2) ≤ 1 → (∫ y, ‖v y‖^2) ≤ 1 →
      ‖∫ p, cis (-(t * ‖p.1 + p.2‖)) * F p * (u p.1 * v p.2) ∂volPair‖ ≤ ε := by
  let K := hF.aestronglyMeasurable.mk F
  have hFK : F =ᵐ[volPair] K := hF.aestronglyMeasurable.ae_eq_mk
  have hKm : Measurable K := hF.aestronglyMeasurable.measurable_mk
  have hK : MemLp K 2 volPair := (memLp_congr_ae hFK).mp hF
  obtain ⟨hQ, hLim⟩ := fieldKernelOverlap_sq_tendsto hKm hK
  have hEnd : times out ≤ cocompact ℝ := by
    cases out
    · exact atBot_le_cocompact
    · exact atTop_le_cocompact
  have hSqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hLim).mono_left hEnd
  have hSmall : ∀ᶠ t in times out,
      Real.sqrt (∫ p, ‖fieldKernelOverlap (fieldKernel K t) p‖^2 ∂volPair) < ε^2 :=
    hSqrt.eventually (gt_mem_nhds (by rw [Real.sqrt_zero]; positivity))
  filter_upwards [hSmall] with t ht u v hu hv hu₁ hv₁
  let u' := hu.aestronglyMeasurable.mk u
  have hUU : u =ᵐ[vol3] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hU' : MemLp u' 2 vol3 := (memLp_congr_ae hUU).mp hu
  have hUm : Measurable u' := hu.aestronglyMeasurable.measurable_mk
  have hU₁' : (∫ x, ‖u' x‖^2) ≤ 1 :=
    (integral_congr_ae (hUU.mono fun x hx => by rw [hx])).symm.le.trans hu₁
  have hG : MemLp (fieldKernel K t) 2 volPair := hK.congr_norm
    (fieldKernel_measurable hKm t).aestronglyMeasurable
    (.of_forall fun p => (fieldKernel_norm K t p).symm)
  have hEq : (∫ p, cis (-(t * ‖p.1 + p.2‖)) * F p * (u p.1 * v p.2) ∂volPair) =
      ∫ p, fieldKernel K t p * (u' p.1 * v p.2) ∂volPair := by
    apply integral_congr_ae
    filter_upwards [hFK, Measure.quasiMeasurePreserving_fst.ae hUU] with p hp hpu
    change u p.1 = u' p.1 at hpu
    rw [hp, hpu, fieldKernel]
  rw [hEq]
  exact (sq_le_sq₀ (norm_nonneg _) hε.le).1
    ((fieldKernel_test_sq_le (fieldKernel_measurable hKm t) hG (hQ t)
      hUm hU' hv hU₁' hv₁).trans ht.le)

end QG.Scalar.Scattering
