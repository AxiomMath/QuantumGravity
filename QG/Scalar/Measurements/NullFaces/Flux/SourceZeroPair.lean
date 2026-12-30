import QG.Scalar.Measurements.Stations.Ward.WardRay
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyKernel
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
import QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
import QG.Scalar.Measurements.Survey.Apparatus.StationPriorGeometry
import QG.Scalar.Fields.Peierls.WaitEulerLagrange

/-! A compact Euler source pairs to zero with every homogeneous
variation on the original signed slab. This is the source-to-profile
kernel implication, for either affine clock. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Boson
open QG.Scalar.Laboratory Fields
open private integral_derivative_compact from QG.Scalar.Fields.Slices.SourceWard
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b : ℝ} {D : Canonical.Null.Diamond e b z} {J : Source}

theorem station_metric_det (D : Canonical.Null.Diamond e b z) (p : Four)
    (hp : p ∈ Prod.fst ⁻¹' D.slab) : (D.g p).det < 0 := by
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date (D := D) hp
  obtain ⟨hb,hs,_⟩ := (e.evolution _ d hy hsize hd).1.2 p.1 (abs_le.mp ht)
  obtain ⟨_,_,_,hdet⟩ := (e.constrained _ hb hs).1.margins p.2
  simpa only [Pi.zero_apply, add_zero, liftMetric, Canonical.Null.Diamond.g,
    Canonical.waitMetric, Canonical.segment, metricPath] using hdet

theorem station_scalar_smooth (D : Canonical.Null.Diamond e b z) :
    ContDiffOn ℝ ∞ D.field (Prod.fst ⁻¹' D.slab) := by
  intro p hp
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date (D := D) hp
  obtain ⟨I,hI,hc,hSmooth⟩ := (e.regularSlices _ d hy hsize hd).smooth
  exact (hSmooth.scalar.contDiffAt ((hI.prod isOpen_univ).mem_nhds
    ⟨hc (abs_le.mp ht),mem_univ _⟩)).contDiffWithinAt

private theorem station_metric_entries {g : Metric4} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ n : ℕ, ContDiffOn ℝ n g S) (i j : Index) :
    ContDiffOn ℝ ∞ (fun p => g p i j) S := by
  intro p hp
  exact (ADM.contDiffAt_metric_iff.mp
    ((contDiffOn_infty.mpr hg).contDiffAt (hS.mem_nhds hp)) i j).contDiffWithinAt

/-- The current already has compact support in the open diamond,
since the second variation has zero germ everywhere off its locus. -/
theorem station_sourceZero_pair (hJ : completeIn D J) (hzero : sourceZero D J)
    (u : Source) (hu : ∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' D.slab))
    (he : ∀ p : Four, p.1 ∈ D.slab → (u.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • u.1) (D.field + s • u.2) p) 0 0) :
    sourcePair D.g J u = 0 := by
  obtain ⟨v,hv,hc,hs,hsub,hvEq⟩ := hzero
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hopen : IsOpen O := D.regular.1.preimage continuous_fst
  have hDO : D.domain ⊆ O := fun p hp =>
    D.regular.2.1 (stationPrior_domain_dates D (subset_closure hp))
  have hcompact : IsCompact (locus v) := IsCompact.union hv.1 hc
  let j := einsteinScalarLagrangeCurrent c D.g D.field u v
  have hout (p : Four) (hp : p ∉ locus v) (k : Index) : j k =ᶠ[𝓝 p] 0 := by
    filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds hp] with q hq
    have hz : ZeroPerturbationGerm v q :=
      ⟨notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (Or.inl h)),
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (Or.inr h))⟩
    exact einsteinScalarLagrangeCurrent_zero_of_germ (Or.inr hz) k
  have hu₁ := station_metric_entries (g := u.1) hopen (fun n => (hu n).1)
  have hu₂ : ContDiffOn ℝ ∞ u.2 O := contDiffOn_infty.mpr fun n => (hu n).2
  have hv₁ := station_metric_entries (g := v.1) hopen (fun n => (hv.2.1 n).contDiffOn)
  have hv₂ : ContDiffOn ℝ ∞ v.2 O := contDiffOn_infty.mpr fun n => (hs n).contDiffOn
  have hreg (k : Index) : ContDiff ℝ 1 (j k) ∧ HasCompactSupport (j k) := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,
      HasCompactSupport.of_support_subset_isCompact hcompact fun p hp => ?_⟩
    · by_cases hp : p ∈ O
      · have h := einsteinScalarLagrangeCurrent_smooth (c := c) (u := u) (v := v) hopen
          (wardBackground_smooth D) (station_metric_det D) (station_scalar_smooth D)
          hu₁ hu₂ hv₁ hv₂ k
        exact (h.contDiffAt (hopen.mem_nhds hp)).of_le (by simp)
      · exact contDiffAt_const.congr_of_eventuallyEq (hout p (fun h => hp (hDO (hsub h))) k)
    · by_contra h
      exact hp (hout p h k).eq_of_nhds
  have hdiv (p : Four) : reciprocityPairDensity D.g J u p = ∑ k, d4 (j k) k p := by
    by_cases hp : p ∈ D.domain
    · have ht : p.1 ∈ D.slab := hDO hp
      have hlag := einsteinScalar_euler_lagrange_at_solution (c := c) (u := u) (v := v) hopen
        (wardBackground_smooth D) (fun q hq => original_symm (D := D) q hq)
        (station_metric_det D) (station_scalar_smooth D)
        hu₁ hu₂ (fun q hq => (he q hq).1) hv₁ hv₂ (fun q _ => hv.2.2 q)
        (hDO hp) (facePast_originalFieldEq (D := D) ht)
      have hU₁ : (covariantEulerVariation c D.g D.field u).1 p = 0 :=
        congrArg Prod.fst (he p ht).2.deriv
      have hU₂ : (covariantEulerVariation c D.g D.field u).2 p = 0 :=
        congrArg Prod.snd (he p ht).2.deriv
      have hV₁ : (covariantEulerVariation c D.g D.field v).1 p = J.1 p :=
        congrArg Prod.fst (hvEq p hp).deriv
      have hV₂ : (covariantEulerVariation c D.g D.field v).2 p = J.2 p :=
        congrArg Prod.snd (hvEq p hp).deriv
      simpa [j,reciprocityPairDensity,hU₁,hU₂,hV₁,hV₂,contract] using hlag
    · obtain ⟨h₁,h₂⟩ := source_off_locus (J := J) (p := p) (fun h => hp (hJ.2 h))
      have hz (k : Index) : d4 (j k) k p = 0 := by
        unfold d4
        rw [(hout p (fun h => hp (hsub h)) k).fderiv_eq]
        simp
      simp [reciprocityPairDensity,h₁,h₂,contract,hz]
  change (∫ p, reciprocityPairDensity D.g J u p) = 0
  simp_rw [hdiv]
  rw [integral_finsetSum]
  · simp only [integral_derivative_compact (hreg _).1 (hreg _).2, Finset.sum_const_zero]
  · intro k _
    exact ((((hreg k).1.fderiv_right (m := 0) (by simp)).clm_apply
      contDiff_const).continuous).integrable_of_hasCompactSupport ((hreg k).2.fderiv_apply ℝ (unit4 k))

/-- Label duality detects the zero amplitude for every compact
Euler image, without any gauge choice on a null chart. -/
theorem station_sourceZero_amplitude (hJ : completeIn D J) (hzero : sourceZero D J)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {τ δ : ℝ} (hSlab : D.slab = Ioo (-τ) τ) (hδ : δ ∈ Ioc 0 e.small)
    (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ)
    {f : Amp} (hf : Amplitude f) (hdual : initialDual D J f) :
    f =ᵐ[volume] 0 := by
  apply label_separates c hf zero_amplitude
  intro v
  obtain ⟨hu,he⟩ := wardVariation_homogeneous D B hLift hRadius hSlab hδ htime hsize v
  have hz := station_sourceZero_pair hJ hzero (faceWardVariation D v) hu he
  have heq : 2*c.hbar*(pairAmp (amplitude c.hbar v) f).im = 0 := (hdual v).symm.trans hz
  simpa [pairAmp] using (mul_eq_zero.mp heq).resolve_left (mul_ne_zero two_ne_zero c.quantum.ne')

/-- Reverse implication of the canonical kernel test on the energy
domain. Only the lower half-norm comparison is used. -/
theorem station_sourceZero_profile (hJ : completeIn D J) (hzero : sourceZero D J)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {τ δ : ℝ} (hSlab : D.slab = Ioo (-τ) τ) (hδ : δ ∈ Ioc 0 e.small)
    (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ)
    {f : Amp} (hf : Amplitude f) (hdual : initialDual D J f)
    {positive : Bool} {F : Profile} (hF : energyDomain positive D.B F)
    {C : ℝ} (hC : 0 < C) (hlower : halfNorm F / C ≤ normAmp f) :
    halfSq F = 0 ∧ F = 0 := by
  have h := station_sourceZero_amplitude hJ hzero B hLift hRadius hSlab hδ htime hsize hf hdual
  rw [← ampLp_norm hf, ampLp_congr hf zero_amplitude h, ampLp_zero, norm_zero] at hlower
  have hn : halfNorm F = 0 := le_antisymm
    (by simpa only [zero_mul] using (div_le_iff₀ hC).mp hlower) (Real.sqrt_nonneg _)
  have hs : halfSq F = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp ((Real.sqrt_eq_zero (by positivity)).mp hn)
      |>.resolve_right hF.1.2.1.ne
  exact ⟨hs,(faceHalfSq_zero_iff D.regular.2.2.2.2.2.2.1 hF).mp hs⟩

end QG.Scalar.Measurements.Stations
