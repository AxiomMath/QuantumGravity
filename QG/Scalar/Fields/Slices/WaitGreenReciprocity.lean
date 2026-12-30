import QG.Scalar.Fields.Slices.WaitGreenSolutions
import QG.Scalar.Fields.Peierls.WaitEinsteinPalatini

/-! Reciprocity for the compactly carried Green fields on the actual wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry (EinsteinFlow)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open private sourcePair_integrand_integrable from QG.Scalar.Fields.Slices.SourceWard

private theorem sourcePair_eq_zero_of_empty_wait {g : Metric4} {φ : Function4}
    {I : Set ℝ} {J v : Source} (hI : ¬ I.Nonempty) (hJ : CompleteSource g φ I J) :
    sourcePair g J v = 0 := by
  unfold sourcePair
  have h (p : Four) : p ∉ locus J := fun hp =>
    hI ⟨p.1, hJ.2.2.2.1 (mem_image_of_mem Prod.fst hp)⟩
  have hzero : (fun p : Four => (contract (J.1 p) (v.1 p) + J.2 p * v.2 p) *
      massElement (g p)) = 0 := by
    funext p
    simp [contract, (source_off_locus (h p)).1, (source_off_locus (h p)).2]
  rw [hzero]
  exact integral_zero _ _

/-- The retarded field for `K` and the advanced field for `J` obey crossed
reciprocity on the original open wait when their explicit current satisfies
the local Euler Lagrange identity. Only the retarded field needs a spatial
carrier on each closed interior slab. -/
theorem wait_green_crossed_of_eulerLagrange
    {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {J K u v : Source}
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hK : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K)
    (hu : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K u true)
    (hv : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J v false)
    (hcarry : ∀ {a b : ℝ}, Icc a b ⊆ interior d i → ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ → ZeroPerturbationGerm u p)
    (hLag : EulerPairLagrangeIdentity c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) u v
      (einsteinScalarLagrangeCurrent c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) u v)) :
    sourcePair (Canonical.waitMetric e d i) J u = sourcePair (Canonical.waitMetric e d i) K v := by
  let I := interior d i
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let S : Set Four := Prod.fst ⁻¹' I
  have hI : IsOpen I := isOpen_Ioo
  by_cases hIe : I.Nonempty
  swap
  · rw [sourcePair_eq_zero_of_empty_wait hIe hJ, sourcePair_eq_zero_of_empty_wait hIe hK]
  have hlocus : Prod.fst '' (locus J ∪ locus K) ⊆ I := by
    rw [image_union]
    exact union_subset hJ.2.2.2.1 hK.2.2.2.1
  obtain ⟨E⟩ := exists_waitSlabExhaustion hIe
    ((completeSource_locus_compact hJ).union (completeSource_locus_compact hK)) hlocus
  have hdates : Icc E.before E.after ⊆ I :=
    (Icc_subset_Icc (E.lo_before 0).le (E.after_hi 0).le).trans (E.inside 0)
  obtain ⟨R, hR⟩ := hcarry hdates
  have hU (p : Four) (hp : p.1 ∈ I) (ht : p.1 < E.before) : (u.1 p,u.2 p) = 0 := by
    by_contra hne
    obtain ⟨q, hq, hqp⟩ := (hu.2 p hp).2.2 hne
    exact (not_lt_of_ge (reaches_time_le hqp))
      (ht.trans (E.source_dates (mem_image_of_mem Prod.fst (Or.inr hq))).1)
  have hV (p : Four) (hp : p.1 ∈ I) (ht : E.after < p.1) : (v.1 p,v.2 p) = 0 := by
    by_contra hne
    obtain ⟨q, hq, hpq⟩ := (hv.2 p hp).2.2 hne
    exact (not_lt_of_ge (reaches_time_le hpq))
      ((E.source_dates (mem_image_of_mem Prod.fst (Or.inl hq))).2.trans ht)
  have hg : ContDiffOn ℝ ∞ g S := by
    intro p hp
    refine (contDiffAt_metric_iff.mpr fun a b => ?_).contDiffWithinAt
    exact (waitWaveCoefficient_smooth e hd hi (.metric a b)).contDiffAt
      ((hI.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hφ : ContDiffOn ℝ ∞ φ S :=
    (waitWaveCoefficient_smooth e hd hi .scalar).mono fun _ hp => ⟨hp, mem_univ _⟩
  have hdet (p : Four) (hp : p.1 ∈ I) : (g p).det < 0 :=
    ((actualWait_metric_regularity (e := e) hd hi).2.2 p hp).2
  refine green_sourcePair_opposite_of_einsteinScalarLagrangeIdentity hI hJ hK hg hdet hφ hu hv
    (isCompact_closedBall (0 : Space3) R) hdates hU hV ?_ hLag
  intro p hp hfar
  exact hR p hp (lt_of_not_ge fun h => hfar (by simpa only [Metric.mem_closedBall, dist_zero_right] using h))

private theorem sourcePair_sub_green {c : Constants} {g : Metric4} {φ : Function4}
    {I : Set ℝ} (hI : IsOpen I) (hg : ContinuousOn g (Prod.fst ⁻¹' I))
    {J K r a : Source} (hJ : CompleteSource g φ I J)
    (hr : Green c g φ I K r true) (ha : Green c g φ I K a false) :
    sourcePair g J (r - a) = sourcePair g J r - sourcePair g J a := by
  have hR := sourcePair_integrand_integrable hI hJ hg
    ((hr.1 1).1.continuousOn) ((hr.1 1).2.continuousOn)
  have hA := sourcePair_integrand_integrable hI hJ hg
    ((ha.1 1).1.continuousOn) ((ha.1 1).2.continuousOn)
  unfold sourcePair
  rw [← integral_sub hR hA]
  congr 1
  funext p
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, contract,
    Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- A common near-flat entrance radius provides one advanced and one retarded
solution per complete source. These choices satisfy both crossed identities,
antisymmetry of the causal propagator, and its spacelike support restriction. -/
theorem EinsteinFlow.wait_Green_reciprocity_of_eulerLagrange
    {c : Constants} (F : EinsteinFlow c) :
    ∃ ρ > (0 : ℝ), ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let I := interior d i
        (∀ {J K u v : Source}, Green c g φ I K u true → Green c g φ I J v false →
          EulerPairLagrangeIdentity c g φ I u v (einsteinScalarLagrangeCurrent c g φ u v)) →
        ∃ (ret adv : Source → Source),
          (∀ J, CompleteSource g φ I J → Green c g φ I J (ret J) true ∧ Green c g φ I J (adv J) false) ∧
          ∀ J K, CompleteSource g φ I J → CompleteSource g φ I K →
            sourcePair g J (ret K) = sourcePair g K (adv J) ∧
            sourcePair g J (adv K) = sourcePair g K (ret J) ∧
            sourcePair g J (ret K - adv K) = -sourcePair g K (ret J - adv J) ∧
            ((∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) →
              sourcePair g J (ret K - adv K) = 0) := by
  classical
  obtain ⟨ρ, hρ, hsize, hgeom⟩ := EinsteinFlow.waitMetric_nearFlatADM F
  refine ⟨ρ, hρ, hsize, ?_⟩
  intro x e hflow hlift hsmall htime d i hd hi g φ I hLag
  have hsol (J : Source) : ∃ r a : Source, CompleteSource g φ I J →
      (Green c g φ I J r true ∧ Green c g φ I J a false) ∧
      ∀ {s t : ℝ}, Icc s t ⊆ I → ∃ R : ℝ,
        ∀ p : Four, p.1 ∈ Icc s t → R < ‖p.2‖ → ZeroPerturbationGerm r p := by
    by_cases hJ : CompleteSource g φ I J
    · obtain ⟨r, hr, hcarry⟩ := wait_exists_compactlyCarriedGreen e hd hi
        (hgeom e hflow hlift hsmall htime hd hi) J hJ true
      obtain ⟨a, ha⟩ := wait_exists_Green e hd hi
        (hgeom e hflow hlift hsmall htime hd hi) J hJ false
      exact ⟨r, a, fun _ => ⟨⟨hr, ha⟩, hcarry⟩⟩
    · exact ⟨0, 0, fun h => (hJ h).elim⟩
  choose ret adv hsol using hsol
  have hgreen (J : Source) (hJ : CompleteSource g φ I J) :=
    (hsol J hJ).1
  have hcross (J K : Source) (hJ : CompleteSource g φ I J) (hK : CompleteSource g φ I K) :
      sourcePair g J (ret K) = sourcePair g K (adv J) :=
    wait_green_crossed_of_eulerLagrange e hd hi hJ hK (hgreen K hK).1 (hgreen J hJ).2
      (hsol K hK).2 (hLag (hgreen K hK).1 (hgreen J hJ).2)
  refine ⟨ret, adv, hgreen, fun J K hJ hK => ?_⟩
  have h₁ := hcross J K hJ hK
  have h₂ := hcross K J hK hJ
  refine ⟨h₁, h₂.symm, ?_, fun hsep =>
    green_sourcePair_sub_eq_zero hJ (hgreen K hK).1 (hgreen K hK).2 hsep⟩
  have hI : IsOpen I := isOpen_Ioo
  have hg := (actualWait_metric_regularity (e := e) hd hi).1.continuousOn
  rw [sourcePair_sub_green hI hg hJ (hgreen K hK).1 (hgreen K hK).2,
    sourcePair_sub_green hI hg hK (hgreen J hJ).1 (hgreen J hJ).2, h₁, ← h₂, neg_sub]

end QG.Scalar.Fields
