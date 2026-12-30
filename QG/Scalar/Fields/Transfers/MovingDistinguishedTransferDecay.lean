import QG.Scalar.Fields.Transfers.MovingDistinguishedFibreDecay
import QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

/-! Strong dispersion of the translated contraction on its original
labelled product measure, with all spectator coordinates present. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Canonical.LogMass
open private tendsto_L2_zero_of_dominated from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

private theorem distinguished_endEnergy_measurable (d n : ℕ) :
    Measurable (movingDistinguishedEndEnergy (d := d) (n := n) 1) := by
  unfold movingDistinguishedEndEnergy movingDistinguishedSoftRadius
  fun_prop

set_option maxHeartbeats 1200000 in
/-- The incoming free phase acts at the translated hard momentum.
An active incoming soft leg suffices for strong decay of the
Hilbert–Schmidt contraction at both free time ends. -/
theorem movingDistinguished_transfer_freeDecay {d l n : ℕ} (ϑ : Cutoff)
    {K : MovingDistinguishedKernel d (l+1) n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive (l+1) → ℂ}
    {v : MovingDistinguishedActive (l+1) × (Space3 × Modes n) → ℂ}
    (hK : AEStronglyMeasurable K
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure (l+1))))
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod
      (movingDistinguishedActiveMeasure (l+1))))
    (hv : MemLp v 2 ((movingDistinguishedActiveMeasure (l+1)).prod (volume.prod (dm n))))
    (hMajor : ∀ᵐ z ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure (l+1)), ‖K z‖ ≤ ‖D (z.1.1,z.2)‖)
    (g : ℝ → Lp ℂ 2 ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))))
    (hg : ∀ t, ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      g t p = movingDistinguishedTransfer (movingDistinguishedActiveMeasure (l+1))
        (movingDistinguishedPhysicalTransfer 1 1) K
        (fun z => cis (-(t * movingDistinguishedEndEnergy 1 z)) * v z) p) :
    Tendsto g (cocompact ℝ) (𝓝 0) := by
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure (l+1)
  let ρ := dm n
  let η := (volume : Measure Space3).prod ρ
  let q := movingDistinguishedPhysicalTransfer (d := d) (e := l+1) 1 1
  have hq : Measurable q := movingDistinguishedPhysicalTransfer_measurable 1 1
  let K₀ (z : (MovingDistinguishedActive d × (Space3 × Modes n)) ×
      MovingDistinguishedActive (l+1)) : ℂ := ‖K z‖
  let v₀ (z : MovingDistinguishedActive (l+1) × (Space3 × Modes n)) : ℂ := ‖v z‖
  let B (p : MovingDistinguishedActive d × (Space3 × Modes n)) :=
    ∫ a, ‖K (p,a) * v (movingDistinguishedIncoming (p,a))‖ ∂ν
  have hK₀ : AEStronglyMeasurable K₀ ((μ.prod η).prod ν) :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hK.norm
  have hv₀ : MemLp v₀ 2 (ν.prod η) := Complex.ofRealCLM.comp_memLp' hv.norm
  have hMajor₀ : ∀ᵐ z ∂(μ.prod η).prod ν, ‖K₀ z‖ ≤ ‖D (z.1.1,z.2)‖ := by
    filter_upwards [hMajor] with z hz
    rwa [show ‖K₀ z‖ = ‖K z‖ by simp [K₀]]
  have hB₀ := (movingDistinguished_transfer_bound μ ν ρ hq hK₀ hD hv₀ hMajor₀).1
  have hB : Integrable (fun p => B p ^ 2) (μ.prod η) := by
    refine (hB₀.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr (ae_of_all _ fun p => ?_)
    have he : movingDistinguishedTransfer ν q K₀ v₀ p = (B p : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with a
      change (‖K (p,a)‖ : ℂ) * (‖v (movingDistinguishedIncoming (p,a))‖ : ℂ) =
        (‖K (p,a) * v (movingDistinguishedIncoming (p,a))‖ : ℂ)
      rw [norm_mul, Complex.ofReal_mul]
    change ‖movingDistinguishedTransfer ν q K₀ v₀ p‖ ^ 2 = B p ^ 2
    rw [he, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  have hDom (i : ℕ) : ∀ᵐ p ∂μ.prod η, ‖g (t i) p‖ ≤ B p := by
    filter_upwards [hg (t i)] with p hp
    rw [hp]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards with a
    change ‖K (p,a) * (cis (-(t i * movingDistinguishedEndEnergy 1
      (movingDistinguishedIncoming (p,a)))) * v (movingDistinguishedIncoming (p,a)))‖ =
      ‖K (p,a) * v (movingDistinguishedIncoming (p,a))‖
    simp [cis, Complex.norm_exp]
  have hInt := movingDistinguished_transfer_integrable μ ν ρ hq hK hD hv hMajor
  have hLim : ∀ᵐ p ∂μ.prod η, Tendsto (fun i => ‖g (t i) p‖) atTop (𝓝 0) := by
    filter_upwards [hInt, ae_all_iff.mpr fun i : ℕ => hg (t i)] with p hp he
    have hF := (movingDistinguished_fibreDecay ϑ p hp).comp ht
    have hNorm := hF.norm
    rw [norm_zero] at hNorm
    refine hNorm.congr fun i => ?_
    dsimp only [Function.comp_apply]
    rw [he i]
    congr 1
    apply integral_congr_ae
    filter_upwards with a
    change cis _ * (K (p,a) * v (movingDistinguishedIncoming (p,a))) =
      K (p,a) * (cis _ * v (movingDistinguishedIncoming (p,a)))
    exact mul_left_comm _ _ _
  exact tendsto_L2_zero_of_dominated (g ∘ t) hB hDom hLim

end QG.Scalar.Fields
