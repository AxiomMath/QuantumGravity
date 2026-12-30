import QG.Scalar.Scattering.Transport.FieldOppositePhase
import QG.Scalar.Scattering.Clustering.FieldSplitRest
import QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

/-! Read the whole opposite split wave with a physical reserve
profile. Each coefficient is fixed on the doubled mass space. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

open private reserve_L2_norm_sq reserve_read_bound reserve_read_apply from
  QG.Scalar.Scattering.Reserves.ReserveProjectionDecay
open private reserve_fibre_memLp reserve_profile_memLp from
  QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {n j : ℕ}

private def profileRead (p : Profile c M ϑ j) :
    Lp ℂ 2 (occupationLogMassProduct n) →ₗ[ℂ] Lp ℂ 2 (reserveBaseMeasure n) where
  toFun f := (reserve_read_bound (n := n) p f).1.toLp _
  map_add' f g := by
    let R (h : Lp ℂ 2 (occupationLogMassProduct n)) :=
      (reserve_read_bound (n := n) p h).1.toLp _
    have hr (h : Lp ℂ 2 (occupationLogMassProduct n)) :
        R h =ᵐ[reserveBaseMeasure n] reserveRadialCoefficient (n := n) p h 0 :=
      (reserve_read_bound p h).1.coeFn_toLp
    apply Lp.ext
    filter_upwards [hr (f+g), hr f, hr g, Lp.coeFn_add (R f) (R g), reserve_fibre_memLp f,
      reserve_fibre_memLp g, Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)] with z h h₁ h₂ ha hf hg hz
    change R (f+g) z = (R f + R g) z
    erw [h, ha, Pi.add_apply, h₁, h₂, reserve_read_apply, reserve_read_apply, reserve_read_apply,
      ← integral_add ((reserve_profile_memLp p z.1).1.integrable_mul hf)
        ((reserve_profile_memLp p z.1).1.integrable_mul hg)]
    exact integral_congr_ae (hz.mono fun y hy =>
      (congrArg ((p.value z.1 y : ℂ) * ·) hy).trans (mul_add _ _ _))
  map_smul' a f := by
    let R (h : Lp ℂ 2 (occupationLogMassProduct n)) :=
      (reserve_read_bound (n := n) p h).1.toLp _
    have hr (h : Lp ℂ 2 (occupationLogMassProduct n)) :
        R h =ᵐ[reserveBaseMeasure n] reserveRadialCoefficient (n := n) p h 0 :=
      (reserve_read_bound p h).1.coeFn_toLp
    apply Lp.ext
    filter_upwards [hr (a • f), hr f, Lp.coeFn_smul a (R f),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul a f)] with z h h₁ ha hz
    change R (a • f) z = (a • R f) z
    erw [h, ha, Pi.smul_apply, h₁, reserve_read_apply, reserve_read_apply, smul_eq_mul,
      ← integral_const_mul]
    exact integral_congr_ae (hz.mono fun y hy =>
      (congrArg ((p.value z.1 y : ℂ) * ·) hy).trans (mul_left_comm _ a _))

private theorem profileRead_norm_sq (p : Profile c M ϑ j) (f : Lp ℂ 2 (occupationLogMassProduct n)) :
    ‖profileRead p f‖^2 =
      ∫ z, ‖reserveRadialCoefficient (n := n) p f 0 z‖^2 ∂reserveBaseMeasure n := by
  rw [reserve_L2_norm_sq]
  exact integral_congr_ae ((reserve_read_bound (n := n) p f).1.coeFn_toLp.mono fun _ h =>
    congrArg (fun a : ℂ => ‖a‖^2) h)

private theorem phased_memLp (c : Constants) (ϑ : Cutoff) (b : SignedPhasePartition (2+n))
    (r s : ℝ) (f : Lp ℂ 2 (occupationLogMassProduct n)) :
    MemLp (fun z => cis (oppositePhase c ϑ b r s z) * f z) 2 (occupationLogMassProduct n) := by
  have hc : Continuous cis := by unfold cis; fun_prop
  refine (Lp.memLp f).congr_norm
    ((hc.measurable.comp (oppositePhase_measurable c ϑ b r s)).aestronglyMeasurable.mul
      (Lp.memLp f).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [norm_mul, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]

private def phased (c : Constants) (ϑ : Cutoff) (b : SignedPhasePartition (2+n))
    (r s : ℝ) (f : Lp ℂ 2 (occupationLogMassProduct n)) : Lp ℂ 2 (occupationLogMassProduct n) :=
  (phased_memLp c ϑ b r s f).toLp _

private theorem phased_ae (c : Constants) (ϑ : Cutoff) (b : SignedPhasePartition (2+n))
    (r s : ℝ) (f : Lp ℂ 2 (occupationLogMassProduct n)) :
    phased c ϑ b r s f =ᵐ[occupationLogMassProduct n]
      fun z => cis (oppositePhase c ϑ b r s z) * f z :=
  (phased_memLp c ϑ b r s f).coeFn_toLp

private theorem phased_zero (c : Constants) (ϑ : Cutoff) (b : SignedPhasePartition (2+n))
    (r s : ℝ) : phased c ϑ b r s 0 = 0 := by
  apply Lp.ext
  filter_upwards [phased_ae c ϑ b r s 0, Lp.coeFn_zero ℂ 2 (occupationLogMassProduct n)] with z hz h0
  rw [hz, h0, Pi.zero_apply, mul_zero]

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {r s : ι → ℝ}

private theorem profileRead_phased (p : Profile c M ϑ j) {b : SignedPhasePartition (2+n)}
    (hb : IsSignedPhasePartition b) (f : Lp ℂ 2 (occupationLogMassProduct n))
    (hr : Tendsto r l (cocompact ℝ)) (hrs : ∀ᶠ t in l, r t*s t ≤ 0) :
    Tendsto (fun t => profileRead p (phased c ϑ b (r t) (s t) f)) l (𝓝 0) := by
  have hsq : Tendsto (fun t => ‖profileRead p (phased c ϑ b (r t) (s t) f)‖^2) l (𝓝 0) := by
    refine (opposite_read_tendsto p hb f hr hrs).congr fun t => ?_
    rw [profileRead_norm_sq]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod (phased_ae c ϑ b (r t) (s t) f)] with z hz
    erw [reserve_read_apply]
    refine congrArg (fun a : ℂ => ‖a‖^2) (integral_congr_ae ?_)
    exact hz.mono fun y hy =>
      (mul_left_comm _ (p.value z.1 y : ℂ) _).trans (congrArg ((p.value z.1 y : ℂ) * ·) hy.symm)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private theorem rest_free_sum (x : Realized c) (ϑ : Cutoff) (i : Spins (2+n))
    (f : SignedPhasePartition (2+n) → Lp ℂ 2 (occupationLogMassProduct n))
    (u : x.H.E) (r s : ℝ)
    (h : ∀ᵐ z ∂occupationLogMassProduct n, occupationFockRestLp c ϑ x.F n i u z =
      ∑ b, cis (s * splitGap c b (c.hbar⁻¹ • occupationLogMassShell ϑ z)) * f b z) :
    occupationFockRestLp c ϑ x.F n i (x.F.free r u) =
      ∑ b, phased c ϑ b r s (f b) := by
  rw [occupationFockRestLp_free]
  apply Lp.ext
  filter_upwards [h, productRadialPhase_ae ϑ measurable_fst (r / c.hbar)
    (occupationFockRestLp c ϑ x.F n i u), Lp.coeFn_finsetSum Finset.univ
    (fun b => phased c ϑ b r s (f b)), ae_all_iff.mpr fun b => phased_ae c ϑ b r s (f b)]
      with z hz hfree hsum hphase
  erw [hfree, hsum, Finset.sum_apply, hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hphase b, ← mul_assoc]
  simp only [productRadialPhaseFactor, oppositePhase, cis, Complex.ofReal_add,
    mul_add, Complex.exp_add, neg_mul]

theorem SplitOutput.opposite_read {u : ℝ → x.H.E} (hu : SplitOutput x u)
    (p : Profile c M ϑ j) (i : Spins (2+n)) (hr : Tendsto r l (cocompact ℝ))
    (hrs : ∀ᶠ t in l, r t*s t ≤ 0) :
    Tendsto (fun t => Real.sqrt (∫ z, ‖reserveRadialCoefficient (n := n) p
      (occupationFockRestLp c ϑ x.F n i (x.F.free (r t) (u (s t)))) 0 z‖^2
        ∂reserveBaseMeasure n)) l (𝓝 0) := by
  obtain ⟨f,hsplit,hf⟩ := hu.rest ϑ n i
  have hl (b : SignedPhasePartition (2+n)) :
      Tendsto (fun t => profileRead p (phased c ϑ b (r t) (s t) (f b))) l (𝓝 0) := by
    by_cases hb : IsSplitPartition b
    · exact profileRead_phased p hb.1 _ hr hrs
    · simp only [hsplit b hb, phased_zero, map_zero]
      exact tendsto_const_nhds
  have hlim := tendsto_finsetSum Finset.univ (fun b _ => hl b)
  simp only [Finset.sum_const_zero] at hlim
  refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa only [norm_zero] using hlim.norm).congr ?_
  intro t
  erw [← profileRead_norm_sq, Real.sqrt_sq (norm_nonneg _),
    rest_free_sum x ϑ i f _ (r t) (s t) (hf _), map_sum]

end QG.Scalar.Scattering
