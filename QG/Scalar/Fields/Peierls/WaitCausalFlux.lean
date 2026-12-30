import QG.Scalar.Fields.Slices.WaitGreenLagrange
import QG.Scalar.Fields.Slices.SliceRestoredPairing
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! The time component of the Einstein–scalar Lagrange current on a
regular wait, integrated in space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius Interval

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry (compactParam_integrable compactParam_integral_hasFDerivAt)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)

private def timeInclusion : ℝ →L[ℝ] Four :=
  (ContinuousLinearMap.id ℝ ℝ).prod 0

private theorem current_timeDerivative {I : Set ℝ} (hI : IsOpen I)
    {f : Function4} (hf : ContDiffOn ℝ 1 f (Prod.fst ⁻¹' I))
    {t : ℝ} (ht : t ∈ I) {K : Set Space3} (hK : IsCompact K)
    (hc : ∀ s ∈ I, ∀ r ∉ K, f (s,r) = 0) :
    HasDerivAt (fun s => ∫ r, f (s,r)) (∫ r, d4 f 0 (t,r)) t := by
  obtain ⟨ρ, hρ, hρI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let U := Metric.closedBall t (ρ / 2)
  have hUI : U ⊆ I := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρI
  have hUt : t ∈ _root_.interior U :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (half_pos hρ))
  have hO := hI.preimage (continuous_fst : Continuous (Prod.fst : Four → ℝ))
  have hs {p : Four} (hp : p.1 ∈ U) : ContDiffAt ℝ 1 f p :=
    hf.contDiffAt (hO.mem_nhds (hUI hp))
  let D (p : Four) := (fderiv ℝ f p).comp timeInclusion
  have hC : ContinuousOn D (U ×ˢ K) := by
    intro p hp
    exact ((((hs hp.1).fderiv_right (m := 0) (by simp)).continuousAt).clm_comp
      continuousAt_const).continuousWithinAt
  have hD (r : Space3) (_ : r ∈ K) (s : ℝ) (h : s ∈ U) :
      HasFDerivAt (fun s => f (s,r)) (D (s,r)) s :=
    ((hs h).differentiableAt_one.hasFDerivAt).comp s
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const r s))
  have H := (compactParam_integral_hasFDerivAt (isCompact_closedBall _ _) hK hUt
    (fun p hp => (hs hp.1).continuousAt.continuousWithinAt) hC hD).hasDerivAt
  rw [ContinuousLinearMap.integral_apply (compactParam_integrable (F := fun t r => D (t,r)) hK hC (interior_subset hUt))] at H
  have he (r : Space3) : D (t,r) 1 = d4 f 0 (t,r) := rfl
  simp_rw [he] at H
  have hz (r : Space3) (hr : r ∉ K) : d4 f 0 (t,r) = 0 := by
    have hp : (t,r) ∈ (Prod.fst : Four → ℝ) ⁻¹' I := ht
    have hr' : (t,r) ∈ (Prod.snd : Four → Space3) ⁻¹' Kᶜ := hr
    have htime : ∀ᶠ p in 𝓝 (t,r), p.1 ∈ I := hO.mem_nhds hp
    have hspace : ∀ᶠ p in 𝓝 (t,r), p.2 ∉ K :=
      (hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hr'
    have he : f =ᶠ[𝓝 (t,r)] 0 :=
      (htime.and hspace).mono fun p hp => hc p.1 hp.1 p.2 hp.2
    rw [d4, he.fderiv_eq]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at H
  have htime : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds ht
  exact H.congr_of_eventuallyEq (htime.mono fun s hs =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hc s hs)).symm)

private theorem spatialDerivative {I : Set ℝ} (hI : IsOpen I) {f : Function4}
    (hf : ContDiffOn ℝ 1 f (Prod.fst ⁻¹' I)) {t : ℝ} (ht : t ∈ I) (a : Axis)
    (r : Space3) : fderiv ℝ (fun r => f (t,r)) r (axis a) = d4 f a.succ (t,r) := by
  have hp : (t,r) ∈ (Prod.fst : Four → ℝ) ⁻¹' I := ht
  have h := (hf.contDiffAt ((hI.preimage continuous_fst).mem_nhds hp)).differentiableAt_one
  change fderiv ℝ (f ∘ Prod.mk t) r (axis a) = _
  rw [((h.hasFDerivAt).comp r ((hasFDerivAt_const t r).prodMk
    (hasFDerivAt_id r))).fderiv]
  rfl

private theorem integral_spatialDerivative {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (a : Axis) : (∫ r, fderiv ℝ f r (axis a)) = 0 := by
  have hi : Continuous (fun r => fderiv ℝ f r (axis a)) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hfi : Integrable (fun r => fderiv ℝ f r (axis a)) := hi.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (axis a))
  simpa using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Space3)) (v := axis a) (f := fun _ : Space3 => (1 : ℝ)) (g := f)
      (by simp) (by simpa only [one_mul] using hfi)
      (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun p _ => hf.differentiable one_ne_zero p))

/-- On an open time strip a spatially compact smooth current has time flux
derivative equal to the spatial integral of its full divergence. -/
theorem wait_current_timeFlux {I : Set ℝ} (hI : IsOpen I) {j : Index → Function4}
    (hj : ∀ a, ContDiffOn ℝ 1 (j a) (Prod.fst ⁻¹' I))
    {K : Set Space3} (hK : IsCompact K)
    (hc : ∀ t ∈ I, ∀ r ∉ K, ∀ a, j a (t,r) = 0) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => ∫ r, j 0 (t,r)) (∫ r, ∑ a, d4 (j a) a (t,r)) t := by
  have hO := hI.preimage (continuous_fst : Continuous (Prod.fst : Four → ℝ))
  have hd (a : Index) : Integrable (fun r => d4 (j a) a (t,r)) := by
    have hcont : Continuous (fun r => d4 (j a) a (t,r)) := by
      apply continuous_iff_continuousAt.mpr
      intro r
      have hp : (t,r) ∈ (Prod.fst : Four → ℝ) ⁻¹' I := ht
      have hf : ContinuousAt (d4 (j a) a) (t,r) :=
        (((hj a).contDiffAt (hO.mem_nhds hp)).fderiv_right (m := 0) (by simp)
          |>.continuousAt).clm_apply continuousAt_const
      exact hf.comp (continuous_const.prodMk continuous_id).continuousAt
    apply hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK ?_)
    intro r hr
    have hp : (t,r) ∈ (Prod.fst : Four → ℝ) ⁻¹' I := ht
    have hr' : (t,r) ∈ (Prod.snd : Four → Space3) ⁻¹' Kᶜ := hr
    have htime : ∀ᶠ p in 𝓝 (t,r), p.1 ∈ I := hO.mem_nhds hp
    have hspace : ∀ᶠ p in 𝓝 (t,r), p.2 ∉ K :=
      (hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hr'
    have he : j a =ᶠ[𝓝 (t,r)] 0 :=
      (htime.and hspace).mono fun p hp => hc p.1 hp.1 p.2 hp.2 a
    rw [d4, he.fderiv_eq]
    simp
  have hspace (a : Axis) : (∫ r, d4 (j a.succ) a.succ (t,r)) = 0 := by
    have hf : ContDiff ℝ 1 (fun r => j a.succ (t,r)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro r
      have hp : (t,r) ∈ (Prod.fst : Four → ℝ) ⁻¹' I := ht
      exact ((hj a.succ).contDiffAt (hO.mem_nhds hp)).comp _ (by fun_prop)
    have hfc : HasCompactSupport (fun r => j a.succ (t,r)) :=
      HasCompactSupport.intro hK fun r hr => hc t ht r hr a.succ
    simpa only [spatialDerivative hI (hj a.succ) ht a] using integral_spatialDerivative hf hfc a
  have hrewrite : (∫ r, ∑ a, d4 (j a) a (t,r)) = ∫ r, d4 (j 0) 0 (t,r) := by
    rw [integral_finsetSum _ (fun a _ => hd a), Fin.sum_univ_succ]
    simp only [hspace, Finset.sum_const_zero, add_zero]
  rw [hrewrite]
  exact current_timeDerivative hI (hj 0) ht hK (fun s hs r hr => hc s hs r hr 0)

/-- The Einstein–scalar Lagrange flux crosses a homogeneous variation
against an actual forced Green variation. The sign is that of the
explicit covariant current, whose time component is the negative canonical
form for the convention (q_1 p_2-p_1 q_2). -/
theorem wait_GreenFlux_derivative {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J u v : Source} {forward : Bool}
    (hu : ∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
      ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i))
    (huEq : ∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c
        (Canonical.waitMetric e d i + s • u.1) (Canonical.waitScalar e d i + s • u.2) p) 0 0)
    (hv : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J v forward)
    (hcarry : ∀ {a b : ℝ}, Icc a b ⊆ interior d i → ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ → ZeroPerturbationGerm v p)
    {t : ℝ} (ht : t ∈ interior d i) :
    HasDerivAt (fun t => ∫ r, einsteinScalarLagrangeCurrent c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) u v 0 (t,r))
      (sourcePairAt (Canonical.waitMetric e d i) J u t) t := by
  let I := interior d i
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let D : Set Four := Prod.fst ⁻¹' I
  have hI : IsOpen I := isOpen_Ioo
  have hD : IsOpen D := hI.preimage continuous_fst
  have hg (a b : Index) : ContDiffOn ℝ ∞ (fun p => g p a b) D :=
    (waitWaveCoefficient_smooth e hd hi (.metric a b)).mono fun _ hp => ⟨hp, mem_univ _⟩
  have hreg := (actualWait_metric_regularity (e := e) hd hi).2.2
  have hφ : ContDiffOn ℝ ∞ φ D :=
    (waitWaveCoefficient_smooth e hd hi .scalar).mono fun _ hp => ⟨hp, mem_univ _⟩
  have hentries {m : Metric4} (hm : ContDiffOn ℝ ∞ m D) (a b : Index) :
      ContDiffOn ℝ ∞ (fun p => m p a b) D := fun p hp =>
    (contDiffAt_metric_iff.mp (hm.contDiffAt (hD.mem_nhds hp)) a b).contDiffWithinAt
  have hUm : ContDiffOn ℝ ∞ u.1 D := contDiffOn_infty.mpr fun n => (hu n).1
  have hUs : ContDiffOn ℝ ∞ u.2 D := contDiffOn_infty.mpr fun n => (hu n).2
  have hVm : ContDiffOn ℝ ∞ v.1 D := contDiffOn_infty.mpr fun n => (hv.1 n).1
  have hVs : ContDiffOn ℝ ∞ v.2 D := contDiffOn_infty.mpr fun n => (hv.1 n).2
  let j := einsteinScalarLagrangeCurrent c g φ u v
  have hLag (p : Four) (hp : p ∈ D) :
      reciprocityPairDensity g J u p = ∑ k, d4 (j k) k p := by
    have huM : (covariantEulerVariation c g φ u).1 p = 0 :=
      congrArg Prod.fst (huEq p hp).2.deriv
    have huS : (covariantEulerVariation c g φ u).2 p = 0 :=
      congrArg Prod.snd (huEq p hp).2.deriv
    have hvM : (covariantEulerVariation c g φ v).1 p = J.1 p :=
      congrArg Prod.fst (hv.2 p hp).2.1.deriv
    have hvS : (covariantEulerVariation c g φ v).2 p = J.2 p :=
      congrArg Prod.snd (hv.2 p hp).2.1.deriv
    have h := einsteinScalar_euler_lagrange_at_solution hD hg
      (fun p hp => (hreg p hp).1) (fun p hp => (hreg p hp).2) hφ
      (hentries hUm) hUs (fun p hp => (huEq p hp).1)
      (hentries hVm) hVs (fun p hp => (hv.2 p hp).1) hp (wait_fieldEq_interior e hd hi hp)
    simpa [j, reciprocityPairDensity, huM, huS, hvM, hvS, contract] using h
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let a := t - ε / 2
  let b := t + ε / 2
  have hab : Icc a b ⊆ I := by
    intro s hs
    apply hεI
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [a] at hs; linarith [hs.1], by dsimp [b] at hs; linarith [hs.2]⟩
  obtain ⟨R, hR⟩ := hcarry hab
  have hstrip := Ioo_subset_Icc_self.trans hab
  have hj (k : Index) : ContDiffOn ℝ 1 (j k) (Prod.fst ⁻¹' Ioo a b) :=
    ((einsteinScalarLagrangeCurrent_smooth hD hg (fun p hp => (hreg p hp).2) hφ
      (hentries hUm) hUs (hentries hVm) hVs k).of_le (by simp)).mono
      (preimage_mono hstrip)
  have hcomp (s : ℝ) (hs : s ∈ Ioo a b) (r : Space3)
      (hr : r ∉ Metric.closedBall 0 R) (k : Index) : j k (s,r) = 0 := by
    apply einsteinScalarLagrangeCurrent_zero_of_germ _ k
    exact Or.inr (hR (s,r) (Ioo_subset_Icc_self hs)
      (lt_of_not_ge fun h => hr (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)))
  have h := wait_current_timeFlux isOpen_Ioo hj (isCompact_closedBall _ _) hcomp
    (t := t) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  change HasDerivAt (fun t => ∫ r, j 0 (t,r)) (sourcePairAt g J u t) t
  convert h using 1
  exact integral_congr_ae (.of_forall fun r => hLag (t,r) ht)

/-- The retarded specialization of the Green current derivative. -/
theorem wait_retardedFlux_derivative {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J u v : Source}
    (hu : ∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
      ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i))
    (huEq : ∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c
        (Canonical.waitMetric e d i + s • u.1) (Canonical.waitScalar e d i + s • u.2) p) 0 0)
    (hv : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J v true)
    (hcarry : ∀ {a b : ℝ}, Icc a b ⊆ interior d i → ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ → ZeroPerturbationGerm v p)
    {t : ℝ} (ht : t ∈ interior d i) :
    HasDerivAt (fun t => ∫ r, einsteinScalarLagrangeCurrent c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) u v 0 (t,r))
      (sourcePairAt (Canonical.waitMetric e d i) J u t) t :=
  wait_GreenFlux_derivative e hd hi hu huEq hv hcarry ht

open private sourcePair_integrand_integrable from QG.Scalar.Fields.Slices.SourceWard

/-- On every interior slab strictly enclosing the complete source, the
retarded boundary flux at its final date equals the full spacetime pairing
against the homogeneous field. -/
theorem wait_retardedFlux_after {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J u v : Source} {a b : ℝ} (hab : a ≤ b) (hspan : Icc a b ⊆ interior d i)
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (Ioo a b) J)
    (hu : ∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
      ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i))
    (huEq : ∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c
        (Canonical.waitMetric e d i + s • u.1) (Canonical.waitScalar e d i + s • u.2) p) 0 0)
    (hv : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J v true)
    (hcarry : ∀ {s t : ℝ}, Icc s t ⊆ interior d i → ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc s t → R < ‖p.2‖ → ZeroPerturbationGerm v p) :
    sourcePair (Canonical.waitMetric e d i) J u =
      ∫ r, einsteinScalarLagrangeCurrent c (Canonical.waitMetric e d i)
        (Canonical.waitScalar e d i) u v 0 (b,r) := by
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let I := interior d i
  let B := fun t => ∫ r, einsteinScalarLagrangeCurrent c g φ u v 0 (t,r)
  let F := sourcePairAt g J u
  have hsub : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hspan
  have hg := (actualWait_metric_regularity (e := e) hd hi).1.continuousOn.mono (preimage_mono hsub)
  have hU := ((hu 1).1.continuousOn).mono (preimage_mono hsub)
  have hV := ((hu 1).2.continuousOn).mono (preimage_mono hsub)
  have hpair : sourcePair g J u = ∫ t in a..b, F t := by
    rw [← uIoo_of_le hab] at hJ hg hU hV
    simpa only [min_eq_left hab, max_eq_right hab, F] using sourcePair_eq_future_integral hJ hg hU hV
  have hInt : IntervalIntegrable F volume a b := by
    have h := sourcePair_integrand_integrable isOpen_Ioo hJ hg hU hV
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_left.intervalIntegrable
  have hB : ∀ t ∈ uIcc a b, HasDerivAt B (F t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact wait_retardedFlux_derivative e hd hi hu huEq hv hcarry (hspan ht)
  have hbefore : ∃ z > a, ∀ q ∈ locus J, z ≤ q.1 := by
    by_cases h : (locus J).Nonempty
    · obtain ⟨q, hq, hmin⟩ :=
        (completeSource_locus_compact hJ).exists_isMinOn h continuous_fst.continuousOn
      exact ⟨q.1, (hJ.2.2.2.1 (mem_image_of_mem Prod.fst hq)).1,
        fun _ hr => hmin hr⟩
    · exact ⟨a + 1, by linarith, fun q hq => (h ⟨q,hq⟩).elim⟩
  obtain ⟨z, hz, hfirst⟩ := hbefore
  have hstart : B a = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun r => ?_)
    have hneighborhood : {p : Four | p.1 ∈ I ∧ p.1 < z} ∈ 𝓝 (a,r) := by
      apply ((isOpen_Ioo.inter isOpen_Iio).preimage continuous_fst).mem_nhds
      exact ⟨hspan ⟨le_rfl,hab⟩, hz⟩
    have hvzero : ∀ᶠ p in 𝓝 (a,r), (v.1 p,v.2 p) = 0 := by
      filter_upwards [hneighborhood] with p hp
      by_contra hn
      obtain ⟨q, hq, hqp⟩ := (hv.2 p hp.1).2.2 hn
      exact (not_lt_of_ge ((hfirst q hq).trans (reaches_time_le hqp))) hp.2
    exact einsteinScalarLagrangeCurrent_zero_of_germ
      (Or.inr ⟨hvzero.mono fun _ h => congrArg Prod.fst h,
        hvzero.mono fun _ h => congrArg Prod.snd h⟩) 0
  rw [hpair, intervalIntegral.integral_eq_sub_of_hasDerivAt hB hInt, hstart, sub_zero]

open private reciprocity_matrixD_germ einsteinScalarBoundaryFlux_background_germ
  from QG.Scalar.Fields.Slices.WaitSourceReciprocity

private theorem boundaryFlux_congr_direction {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {p : Four}
    (hm : u.1 =ᶠ[𝓝 p] v.1) (hs : u.2 =ᶠ[𝓝 p] v.2) (a : Index) :
    einsteinScalarBoundaryFlux c g φ u a p = einsteinScalarBoundaryFlux c g φ v a p := by
  simp only [einsteinScalarBoundaryFlux, connectionVariation, connectionNumerator,
    reciprocity_matrixD_germ hm, hm.self_of_nhds, hs.self_of_nhds]

/-- With the first perturbation fixed, the second perturbation enters
the Lagrange current only through its spacetime germ. -/
theorem einsteinScalarLagrangeCurrent_congr_right {c : Constants} {g : Metric4}
    {φ : Function4} {u v w : Source} {p : Four}
    (hm : v.1 =ᶠ[𝓝 p] w.1) (hs : v.2 =ᶠ[𝓝 p] w.2) (a : Index) :
    einsteinScalarLagrangeCurrent c g φ u v a p =
      einsteinScalarLagrangeCurrent c g φ u w a p := by
  unfold einsteinScalarLagrangeCurrent
  congr 2
  · exact funext fun t => boundaryFlux_congr_direction hm hs a
  · exact funext fun t => einsteinScalarBoundaryFlux_background_germ
      (hm.mono fun q hq => by simp [affineMetric, hq])
      (hs.mono fun q hq => by simp [affineScalar, hq]) a

/-- At the final date of an interior interval containing the complete
source, the covariant flux sees the causal difference of the two Green
solutions. The advanced solution has zero germ there. -/
theorem wait_causalDifferenceFlux_after {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J u r a : Source} {s t : ℝ} (hst : s ≤ t) (hspan : Icc s t ⊆ interior d i)
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (Ioo s t) J)
    (hu : ∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
      ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i))
    (huEq : ∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
      HasDerivAt (fun z : ℝ => fieldEq c
        (Canonical.waitMetric e d i + z • u.1) (Canonical.waitScalar e d i + z • u.2) p) 0 0)
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hcarry : ∀ {v w : ℝ}, Icc v w ⊆ interior d i → ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc v w → R < ‖p.2‖ → ZeroPerturbationGerm r p) :
    sourcePair (Canonical.waitMetric e d i) J u =
      ∫ y, einsteinScalarLagrangeCurrent c (Canonical.waitMetric e d i)
        (Canonical.waitScalar e d i) u (r - a) 0 (t,y) := by
  rw [wait_retardedFlux_after e hd hi hst hspan hJ hu huEq hr hcarry]
  have hlast : ∃ z < t, ∀ q ∈ locus J, q.1 ≤ z := by
    by_cases h : (locus J).Nonempty
    · obtain ⟨q, hq, hmax⟩ :=
        (completeSource_locus_compact hJ).exists_isMaxOn h continuous_fst.continuousOn
      exact ⟨q.1, (hJ.2.2.2.1 (mem_image_of_mem Prod.fst hq)).2,
        fun _ hp => hmax hp⟩
    · exact ⟨t - 1, by linarith, fun q hq => (h ⟨q,hq⟩).elim⟩
  obtain ⟨z, hz, hbound⟩ := hlast
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  have hneighborhood : {p : Four | p.1 ∈ interior d i ∧ z < p.1} ∈ 𝓝 (t,y) := by
    apply ((isOpen_Ioo.inter isOpen_Ioi).preimage continuous_fst).mem_nhds
    exact ⟨hspan ⟨hst, le_rfl⟩, hz⟩
  have hzero : ∀ᶠ p in 𝓝 (t,y), (a.1 p,a.2 p) = 0 := by
    filter_upwards [hneighborhood] with p hp
    by_contra hn
    obtain ⟨q, hq, hpq⟩ := (ha.2 p hp.1).2.2 hn
    exact (not_lt_of_ge ((reaches_time_le hpq).trans (hbound q hq))) hp.2
  exact einsteinScalarLagrangeCurrent_congr_right
    (hzero.mono fun p hp => by
      change r.1 p = r.1 p - a.1 p
      rw [show a.1 p = 0 from congrArg Prod.fst hp, sub_zero])
    (hzero.mono fun p hp => by
      change r.2 p = r.2 p - a.2 p
      rw [show a.2 p = 0 from congrArg Prod.snd hp, sub_zero]) 0

end QG.Scalar.Fields
