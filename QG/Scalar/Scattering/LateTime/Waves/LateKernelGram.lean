import QG.Scalar.Scattering.LateTime.Waves.FieldKernelDecay
import QG.Scalar.Scattering.LateTime.Groups.LateRelativeSphere
import QG.Scalar.Scattering.LateTime.Waves.LateOverlapIntegral

/-! Uniform Gram estimates at a signed date. The release of the second
momentum is the only continuity input on an opening component. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private fieldKernel fieldKernelOverlap fieldKernel_norm kernel_cis_sub from
  QG.Scalar.Scattering.LateTime.Waves.FieldKernelDecay

/-- A bounded representative supported on two unit balls. Only the second
argument is tested with a small translation. -/
structure LateKernelWindow (F : Space3 × Space3 → ℂ) (η h D : ℝ) : Prop where
  measurable : Measurable F
  bound : ∀ p, ‖F p‖ ≤ D
  support : ∀ p, 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ → F p = 0
  shift : ∀ x y u, ‖u‖ ≤ h → ‖F (x,y+u) - F (x,y)‖ ≤ D*η

variable {F : Space3 × Space3 → ℂ} {t η h D : ℝ}

private theorem late_overlap_product (hf : LateKernelWindow F η h D)
    (hD : 0 ≤ D) (p : Space3 × Space3) :
    ‖fieldKernelOverlap (fieldKernel F t) p‖ ≤
      (volume : Measure Space3).real (Metric.closedBall 0 1) * D^2 := by
  let B := Metric.closedBall (0 : Space3) 1
  let g (y : Space3) := fieldKernel F t (p.1,y) * conj (fieldKernel F t (p.2,y))
  have hz : ∀ᵐ y ∂volume, y ∉ B → g y = 0 := by
    refine .of_forall fun y hy => ?_
    have hy' : 1 < ‖y‖ := lt_of_not_ge fun hh => hy (mem_closedBall_zero_iff.mpr hh)
    simp only [g,fieldKernel,hf.support (p.1,y) (.inr hy'),mul_zero,zero_mul]
  change ‖∫ y, g y‖ ≤ _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  have hi : IntegrableOn (fun _ => D^2) B volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine (norm_integral_le_of_norm_le hi (.of_forall ?_)).trans_eq ?_
  · intro y
    simp only [g,norm_mul,Complex.norm_conj,fieldKernel_norm,pow_two]
    exact mul_le_mul (hf.bound _) (hf.bound _) (norm_nonneg _) hD
  · rw [setIntegral_const,smul_eq_mul]

private theorem late_overlap_support (hf : LateKernelWindow F η h D)
    (p : Space3 × Space3) (hp : 1 < ‖p.1‖ ∨ 1 < ‖p.2‖) :
    fieldKernelOverlap (fieldKernel F t) p = 0 := by
  unfold fieldKernelOverlap
  rw [← integral_zero (μ := (volume : Measure Space3)) (G := ℂ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rcases hp with hp | hp
  · simp only [fieldKernel,hf.support (p.1,y) (.inl hp),mul_zero,zero_mul]
  · simp only [fieldKernel,hf.support (p.2,y) (.inl hp),mul_zero,map_zero]

private theorem late_overlap_relative (hη : η ∈ Ioc (0 : ℝ) 1)
    (hbig : 1 ≤ |t| * η^6) (hD : 0 ≤ D)
    (hf : LateKernelWindow F η (1/(|t| * η^2)) D) (p : Space3 × Space3) :
    ‖fieldKernelOverlap (fieldKernel F t) p‖ ≤ 2*(2*D^2) *
      (3 * (volume : Measure Space3).real (Metric.closedBall 0 2) * η +
        volume.real (lateVelocityBad η (-1) p)) := by
  let g (y : Space3) := F (p.1,y) * conj (F (p.2,y))
  have hm : Measurable g := (hf.measurable.comp (measurable_const.prodMk measurable_id)).mul
    (Complex.continuous_conj.measurable.comp
      (hf.measurable.comp (measurable_const.prodMk measurable_id)))
  have hb (y : Space3) : ‖g y‖ ≤ 2*D^2 := by
    simp only [g,norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hf.bound _) (hf.bound _) (norm_nonneg _) hD).trans (by nlinarith)
  have hs (y : Space3) (hy : 1 < ‖y‖) : g y = 0 := by
    simp only [g,hf.support (p.1,y) (.inr hy),zero_mul]
  have hd (y u : Space3) (hu : ‖u‖ ≤ 1/(|-t| * η^2)) :
      ‖g (y+u) - g y‖ ≤ 2*D^2*η := by
    rw [abs_neg] at hu
    have h₁ := hf.shift p.1 y u hu
    have h₂ := hf.shift p.2 y u hu
    unfold g
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (F (p.1,y+u) * conj (F (p.2,y))) _).trans ?_
    rw [← mul_sub,← map_sub,← sub_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    exact (add_le_add (mul_le_mul (hf.bound _) h₂ (norm_nonneg _) hD)
      (mul_le_mul h₁ (hf.bound _) (norm_nonneg _) (by positivity [hη.1]))).trans_eq (by ring)
  have h := late_relative_bound (t := -t) (σ := -1) hm hη
    (by rwa [abs_neg]) (by norm_num) (by positivity) hb hs hd p
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) h
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  dsimp only [g,fieldKernel]
  rw [show -t * (‖p.1+y‖ + -1 * ‖p.2+y‖) =
      -(t * ‖p.1+y‖) - -(t * ‖p.2+y‖) by ring,kernel_cis_sub,map_mul]
  ring

open private fieldKernel_measurable fieldKernelOverlap_measurable from
  QG.Scalar.Scattering.LateTime.Waves.FieldKernelDecay

/-- The overlap is square small after integrating both remaining
momenta. No lower bound on either radius or on their separation. -/
theorem late_kernel_gram : ∃ C ≥ (0 : ℝ), ∀ {t η D : ℝ}, η ∈ Ioc (0 : ℝ) 1 →
    1 ≤ |t| * η^6 → 0 ≤ D → ∀ {F : Space3 × Space3 → ℂ},
    LateKernelWindow F η (1/(|t| * η^2)) D →
    (∫ p, ‖fieldKernelOverlap (fieldKernel F t) p‖^2 ∂(volume : Measure Space3).prod volume)
      ≤ C*D^4*η := by
  obtain ⟨C,hC,h⟩ := late_overlap_integral
  refine ⟨C,hC,?_⟩
  intro t η D hη ht hD F hf
  exact h η hη (-1) D hD _
    (fieldKernelOverlap_measurable (fieldKernel_measurable hf.measurable t))
    (late_overlap_product hf hD) (late_overlap_support hf)
    (late_overlap_relative hη ht hD hf)

end QG.Scalar.Scattering
