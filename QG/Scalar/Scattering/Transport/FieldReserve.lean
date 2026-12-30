import QG.Scalar.Scattering.Transport.FieldOrbit
import QG.Scalar.Scattering.Transport.FieldReserveRadial
import QG.Scalar.Scattering.Transport.FieldSectorPhase
import QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

/-! Strong decay of the exact reserve projection along the field sector phase. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

open private ae_occupationLogMassShell_cartesian restWave_of_shell_smul
  from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private reserve_fibre_memLp reserve_profile_memLp
  from QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient
open private reserve_time_change from QG.Scalar.Scattering.Reserves.ReserveFockPhase
open private reserve_pair_bound reserve_read_apply from QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem fieldReserve_restLp_phase (x : Realized c) {E : Shell (2+n) → ℝ}
    (hm : Measurable E) (he : ∀ (σ : Equiv.Perm (Fin (2+n))) q, E (q ∘ σ) = E q)
    (i : Spins (2+n)) (t : ℝ) (v : x.H.E) :
    occupationFockRestLp c ϑ x.F n i (fieldSectorPhase x hm t v)
      =ᵐ[occupationLogMassProduct n] fun z =>
        cis (-(t / c.hbar) * E (c.hbar⁻¹ • occupationLogMassShell ϑ z)) *
          occupationFockRestLp c ϑ x.F n i v z := by
  let w := fieldSectorPhase x hm t v
  filter_upwards [occupationFockRestLp_ae c ϑ x.F n i w,
    occupationFockRestLp_ae c ϑ x.F n i v,
    ae_occupationLogMassShell_cartesian c ϑ n (fieldSectorPhase_wave x hm he t v).1]
    with z hw hv hz
  rw [hw, hv]
  apply restWave_of_shell_smul
  funext k
  have hk := congrFun hz k
  change x.F.wave (2+n) w (c.hbar⁻¹ • occupationLogMassShell ϑ z) k = _ at hk
  unfold occupationLogMassShell at hk
  simp only [invariant, hk, occupationLogMassShell, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ (cis (-(t / c.hbar) * E
      (c.hbar⁻¹ • shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2))))]

private theorem fieldReserve_coefficient_tendsto (p : Profile c M ϑ j)
    (f : Lp ℂ 2 (occupationLogMassProduct n)) {e : OccupationLogMassSpace n → ℝ}
    (hm : Measurable e)
    (hac : ∀ᵐ z ∂reserveBaseMeasure n, (volume : Measure ℝ).map (fun y => e (z,y)) ≪
      (volume : Measure ℝ)) :
    Tendsto (fun t : ℝ => ∫ z, ‖∫ y : ℝ,
      ((p.value z.1 y : ℂ) * f (z,y)) * cis (-(t * e (z,y)))‖ ^ 2 ∂reserveBaseMeasure n)
      (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  let : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let : SFinite (reserveBaseMeasure n) := Measure.prod.instSFinite
  let G (z : Space3 × Shell (2+n)) := ∫ y : ℝ, ‖f (z,y)‖ ^ 2
  let a (z : OccupationLogMassSpace n) := (p.value z.1.1 z.2 : ℂ) * f z
  let C (t : ℝ) (z : Space3 × Shell (2+n)) := ∫ y : ℝ, a (z,y) * cis (-(t * e (z,y)))
  have hG : Integrable G (reserveBaseMeasure n) :=
    ((Lp.memLp f).integrable_norm_pow (by decide)).integral_prod_left
  have ha : Measurable a :=
    (Complex.continuous_ofReal.measurable.comp
      (p.measurable.comp (measurable_fst.fst.prodMk measurable_snd))).mul
      (Lp.stronglyMeasurable f).measurable
  change Tendsto (fun t => ∫ z, ‖C t z‖ ^ 2 ∂reserveBaseMeasure n) (cocompact ℝ) (𝓝 0)
  conv_rhs => rw [← integral_zero (Space3 × Shell (2+n)) ℝ (μ := reserveBaseMeasure n)]
  refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
  · apply Eventually.of_forall
    intro t
    have hcis : Measurable (fun z => cis (-(t * e z))) := by
      unfold cis
      fun_prop
    have hC : Measurable (C t) :=
      (ha.mul hcis).stronglyMeasurable.integral_prod_right'.measurable
    exact (hC.norm.pow_const 2).aestronglyMeasurable
  · refine Eventually.of_forall fun t => (reserve_fibre_memLp f).mono fun z hz => ?_
    have hp := reserve_profile_memLp p z.1
    have hbound : ‖C t z‖ ≤ Real.sqrt (G z) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [a, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one]
      refine (integral_mul_le_sqrt_integral_sq_mul hp.1.norm hz.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp.2) (Real.sqrt_nonneg _)).trans_eq
        (by simp only [Real.sqrt_one, one_mul, G])
    change ‖‖C t z‖ ^ 2‖ ≤ G z
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt
      (show 0 ≤ G z from integral_nonneg fun _ => sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  · filter_upwards [hac, reserve_fibre_memLp f] with z hz hf
    have hsec : Measurable (fun y : ℝ => e (z,y)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have hI : Integrable (fun y : ℝ => a (z,y)) volume :=
      (reserve_profile_memLp p z.1).1.integrable_mul hf
    have ht : Tendsto (fun t => C t z) (cocompact ℝ) (𝓝 0) :=
      fieldOrbit_tendsto_of_ac hsec hz _ hI
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht.norm.pow 2

private theorem fieldReserve_read_tendsto (x : Realized c) (p : Profile c M ϑ j)
    {E : Shell (2+n) → ℝ} (hm : Measurable E)
    (he : ∀ (σ : Equiv.Perm (Fin (2+n))) q, E (q ∘ σ) = E q)
    (hE : ∀ᵐ z ∂reserveBaseMeasure n,
      (volume : Measure ℝ).map (fun y => E (c.hbar⁻¹ • occupationLogMassShell ϑ (z,y))) ≪
        (volume : Measure ℝ)) (v : x.H.E) (i : Spins (2+n)) :
    Tendsto (fun t : ℝ => ∫ z, ‖reserveRadialCoefficient (n := n) p
      (occupationFockRestLp c ϑ x.F n i (fieldSectorPhase x hm t v)) 0 z‖ ^ 2
        ∂reserveBaseMeasure n) (cocompact ℝ) (𝓝 0) := by
  let e (z : OccupationLogMassSpace n) := E (c.hbar⁻¹ • occupationLogMassShell ϑ z)
  have hme : Measurable e := hm.comp
    ((measurable_occupationLogMassShell ϑ n).const_smul c.hbar⁻¹)
  let f := occupationFockRestLp c ϑ x.F n i v
  have hneg : Tendsto (fun t : ℝ => -t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  have htime : Tendsto (fun t : ℝ => t / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
    simpa only [Function.comp_def, neg_neg] using hneg.comp (reserve_time_change c)
  refine ((fieldReserve_coefficient_tendsto p f hme hE).comp htime).congr fun t => ?_
  have h := Measure.ae_ae_of_ae_prod (fieldReserve_restLp_phase (ϑ := ϑ) x hm he i t v)
  apply integral_congr_ae
  filter_upwards [h] with z hz
  apply congrArg (fun w : ℂ => ‖w‖ ^ 2)
  rw [reserve_read_apply]
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  rw [hy]
  simp only [e, f, neg_mul]
  ac_rfl

/-- The exact reserve projection of the selected field phase vanishes in norm
as time leaves every compact set. -/
theorem fieldReserve_decay {g : ℕ} (x : Realized c) (p : Profile c M ϑ j)
    (shapes : Space3 → Set (Shell (2+n))) {E : Shell (2+n) → ℝ} (hm : Measurable E)
    (he : ∀ (σ : Equiv.Perm (Fin (2+n))) q, E (q ∘ σ) = E q)
    (hs : ∀ q, ∃ ρ : SignedPhasePartition (2+n), FieldBlocks g ρ ∧ E q = signedPhaseEnergy c ρ q)
    (hg : 2 ≤ g) (v : x.H.E) :
    let K := reserveRange x p shapes
    letI := (reserveRange_closed x p shapes).completeSpace_coe
    Tendsto (fun t => K.starProjection (fieldSectorPhase x hm t v)) (cocompact ℝ) (𝓝 0) := by
  intro K
  let : CompleteSpace K := (reserveRange_closed x p shapes).completeSpace_coe
  have hE := fieldReserveRadial_phase_ac c ϑ hm hs hg
  let C (t : ℝ) := ∑ i : Spins (2+n), Real.sqrt (∫ z,
    ‖reserveRadialCoefficient (n := n) p
      (occupationFockRestLp c ϑ x.F n i (fieldSectorPhase x hm t v)) 0 z‖ ^ 2
      ∂reserveBaseMeasure n)
  have hC : Tendsto C (cocompact ℝ) (𝓝 0) := by
    simpa only [C, Finset.sum_const_zero, Real.sqrt_zero] using
      tendsto_finsetSum (s := Finset.univ) (fun i _ =>
        (fieldReserve_read_tendsto x p hm he hE v i).sqrt)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hC
  let w := fieldSectorPhase x hm t v
  let u := K.starProjection w
  have hu : u ∈ K := K.starProjection_apply_mem w
  have h := reserve_pair_bound x p (show tensorRange x p shapes u from hu) w
  have hi : ⟪w,u⟫_ℂ = ⟪u,u⟫_ℂ := by
    have hz := K.starProjection_inner_eq_zero w u hu
    rwa [inner_sub_left, sub_eq_zero] at hz
  rw [hi, inner_self_eq_norm_sq_to_K] at h
  change ‖(‖u‖ : ℂ) ^ 2‖ ≤ C t * ‖u‖ at h
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
  change ‖u‖ ≤ C t
  by_cases hzero : ‖u‖ = 0
  · rw [hzero]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · rw [pow_two] at h
    exact (mul_le_mul_iff_left₀ ((norm_nonneg u).lt_of_ne (Ne.symm hzero))).mp h

end QG.Scalar.Scattering
