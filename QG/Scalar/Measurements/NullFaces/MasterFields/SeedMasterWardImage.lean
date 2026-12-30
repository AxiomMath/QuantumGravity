import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardImageAlgebra
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardImageRegularity
import QG.Scalar.Measurements.NullFaces.Flux.SourceZeroPair
import QG.Scalar.Fields.Slices.ReducedWaveSymmetricFields

/-! The affine Einstein–scalar Euler image is a complete source on the original diamond. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff traceAdjust scalarDyad)
open QG.Scalar.Geometry.Gauge (ricci_eq_scalarDyad_of_fieldEq)
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private traceAdjust_smul traceAdjust_traceAdjust from QG.Scalar.Geometry.Spacetime.HarmonicEinstein

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem lower_raise_at {g : Tensor} (hg : IsUnit g.det) (T : Tensor) :
    g * raise g T * g = T := by
  unfold raise
  calc
    _ = (g * g⁻¹) * T * (g⁻¹ * g) := by noncomm_ring
    _ = T := by rw [Matrix.mul_nonsing_inv _ hg, Matrix.nonsing_inv_mul _ hg,
      Matrix.one_mul, Matrix.mul_one]

/-- Every compact, smooth, symmetric variation supported in the open diamond
has a complete Euler source, with the literal derivative on the full original slab. -/
theorem seedMaster_fieldEq_complete_image {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label} (D : Diamond e b z)
    (v : Source) (hv : MetricSource v.1) (hvC : HasCompactSupport v.2)
    (hvS : ∀ n : ℕ, ContDiff ℝ n v.2) (hsub : locus v ⊆ D.domain) :
    ∃ J : Source, completeIn D J ∧ locus J ⊆ locus v ∧
      ∀ p : Four, p.1 ∈ D.slab →
        HasDerivAt (fun t : ℝ => fieldEq c (D.g + t • v.1) (D.field + t • v.2) p)
          (J.1 p,J.2 p) 0 := by
  let S : Set Four := Prod.fst ⁻¹' D.slab
  let J := covariantEulerVariation c D.g D.field v
  let T : Metric4 := fun q => Matrix.of (metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 q)
  let w (q : Four) := scalarWaveVariation D.g v.1 D.field v.2 q
  have hS : IsOpen S := D.regular.1.preimage continuous_fst
  have hdom : D.domain ⊆ S := fun p hp =>
    D.regular.2.1 (stationPrior_domain_dates D (subset_closure hp))
  have hK : locus J ⊆ locus v := seedMaster_eulerVariation_locus D.g D.field v
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => D.g q i j) S := wardBackground_smooth D i j
  have hm (i j : Index) : ContDiffOn ℝ ∞ (fun q => v.1 q i j) S :=
    contDiffOn_infty.mpr fun n p _ =>
      (contDiffAt_metric_iff.mp ((hv.2.1 n).contDiffAt) i j).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ D.field S := station_scalar_smooth D
  have hψ : ContDiffOn ℝ ∞ v.2 S := contDiffOn_infty.mpr fun n => (hvS n).contDiffOn
  have hJS (p : Four) (hp : p ∈ S) :
      ContDiffAt ℝ ∞ J.1 p ∧ ContDiffAt ℝ ∞ J.2 p :=
    seedMaster_eulerVariation_smoothAt hS hg hm hφ hψ hp
      (isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne)
  have hJzero (p : Four) (hp : p ∉ S) : J.1 =ᶠ[𝓝 p] 0 ∧ J.2 =ᶠ[𝓝 p] 0 :=
    ⟨notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hdom (hsub (hK (Or.inl h))))),
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hdom (hsub (hK (Or.inr h)))))⟩
  have hJC₁ : HasCompactSupport J.1 :=
    (hv.1.union hvC).of_isClosed_subset isClosed_closure (fun _ h => hK (Or.inl h))
  have hJC₂ : HasCompactSupport J.2 :=
    (hv.1.union hvC).of_isClosed_subset isClosed_closure (fun _ h => hK (Or.inr h))
  have hJdiff (n : ℕ) : ContDiff ℝ n J.1 ∧ ContDiff ℝ n J.2 := by
    constructor
    · refine contDiff_iff_contDiffAt.mpr fun p => ?_
      by_cases hp : p ∈ S
      · exact (hJS p hp).1.of_le (by simp)
      · exact contDiffAt_const.congr_of_eventuallyEq (hJzero p hp).1
    · refine contDiff_iff_contDiffAt.mpr fun p => ?_
      by_cases hp : p ∈ S
      · exact (hJS p hp).2.of_le (by simp)
      · exact contDiffAt_const.congr_of_eventuallyEq (hJzero p hp).2
  have hg₂ (p : Four) (hp : p ∈ S) (i j : Index) :
      ContDiffAt ℝ 2 (fun q => D.g q i j) p := ((hg i j).contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hm₂ (p : Four) (hp : p ∈ S) (i j : Index) :
      ContDiffAt ℝ 2 (fun q => v.1 q i j) p := ((hm i j).contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hφ₂ (p : Four) (hp : p ∈ S) : ContDiffAt ℝ 2 D.field p :=
    (hφ.contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hψ₂ (p : Four) (hp : p ∈ S) : ContDiffAt ℝ 2 v.2 p :=
    (hψ.contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hgs (p : Four) (hp : p ∈ S) : (D.g p).IsSymm := original_symm (D := D) p hp
  have hgu (p : Four) (hp : p ∈ S) : IsUnit (D.g p).det :=
    isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne
  have hsol (p : Four) (hp : p ∈ S) : fieldEq c D.g D.field p = 0 :=
    facePast_originalFieldEq (D := D) hp
  have hE (p : Four) (hp : p ∈ S) : HasDerivAt
      (fun t : ℝ => fieldEq c (D.g + t • v.1) (D.field + t • v.2) p)
      (raise (D.g p) ((-c.gamma⁻¹) • traceAdjust (D.g p) (T p)), w p) 0 :=
    hasDerivAt_fieldEq_at_solution (hg₂ p hp) (hm₂ p hp) (hφ₂ p hp) (hψ₂ p hp)
      (hgu p hp) (hgs p hp) (hsol p hp)
  have hEq (p : Four) (hp : p ∈ S) :
      (J.1 p, J.2 p) = (raise (D.g p) ((-c.gamma⁻¹) • traceAdjust (D.g p) (T p)), w p) :=
    (hE p hp).deriv
  have hEqM (p : Four) (hp : p ∈ S) :
      J.1 p = raise (D.g p) ((-c.gamma⁻¹) • traceAdjust (D.g p) (T p)) :=
    congrArg Prod.fst (hEq p hp)
  have hEqS (p : Four) (hp : p ∈ S) : J.2 p = w p :=
    congrArg Prod.snd (hEq p hp)
  have hSymm (p : Four) : (J.1 p).IsSymm := by
    by_cases hp : p ∈ S
    · have hgs' : ∀ᶠ q in 𝓝 p, (D.g q).IsSymm :=
        Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => hgs q hq
      have hT : (T p).IsSymm := by
        apply Matrix.IsSymm.ext
        intro i j
        exact metricScalarRicciVariation_symm (hg₂ p hp) (hm₂ p hp) hgs'
          (Eventually.of_forall hv.2.2) (hgu p hp) ((hφ₂ p hp).differentiableAt two_ne_zero)
          ((hψ₂ p hp).differentiableAt two_ne_zero) c.gamma j i
      have hb : ((D.g p)⁻¹).IsSymm := by
        change ((D.g p)⁻¹)ᵀ = (D.g p)⁻¹
        rw [Matrix.transpose_nonsing_inv, (hgs p hp).eq]
      have ht : ((-c.gamma⁻¹) • traceAdjust (D.g p) (T p)).IsSymm :=
        (hT.sub ((hgs p hp).smul _)).smul _
      rw [hEqM p hp]
      unfold raise
      change ((D.g p)⁻¹ * ((-c.gamma⁻¹) • traceAdjust (D.g p) (T p)) * (D.g p)⁻¹)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hb.eq, ht.eq, Matrix.mul_assoc]
    · rw [(hJzero p hp).1.eq_of_nhds]
      exact Matrix.isSymm_zero
  have hγ : c.gamma ≠ 0 := (show 0 < c.gamma from
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hRicci (p : Four) (hp : p ∈ S) :=
    ricci_eq_scalarDyad_of_fieldEq (hgu p hp) (hgs p hp) (hsol p hp)
  have hbase (p : Four) (hp : p ∈ S) : ricciScalarDefect c.gamma D.g D.field p = 0 := by
    ext i j
    have h := congrArg (fun M : Tensor => M i j) (hRicci p hp).1
    simpa only [ricciScalarDefect, Matrix.of_apply, Matrix.zero_apply, sub_eq_zero,
      scalarDyad, Matrix.smul_apply, smul_eq_mul] using h
  have hlow (p : Four) (hp : p ∈ S) :
      T p = (-c.gamma) • traceAdjust (D.g p) (loweredSourceTensor D.g J.1 p) := by
    have hl : loweredSourceTensor D.g J.1 p = (-c.gamma⁻¹) • traceAdjust (D.g p) (T p) := by
      unfold loweredSourceTensor
      rw [hEqM p hp, lower_raise_at (hgu p hp)]
    rw [hl, traceAdjust_smul, traceAdjust_traceAdjust _ _ (hgu p hp) (hgs p hp), smul_smul,
      show -c.gamma * -c.gamma⁻¹ = 1 by field_simp, one_smul]
  refine ⟨J, ⟨⟨⟨hJC₁, fun n => (hJdiff n).1, hSymm⟩, hJC₂, fun n => (hJdiff n).2,
    ?_, ?_⟩, hK.trans hsub⟩, hK, ?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact hdom (hsub (hK hq))
  · intro p hp a
    have hgs' : ∀ᶠ q in 𝓝 p, (D.g q).IsSymm :=
      Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => hgs q hq
    have hg₁ : ContDiffAt ℝ 1 D.g p := contDiffAt_metric_iff.mpr fun i j =>
      (hg₂ p hp i j).of_le (by norm_num)
    refine seedMaster_ward_of_bianchi hg₁ ((hJdiff 1).1.contDiffAt) hgs' (hgu p hp) hγ
      (Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => hlow q hq) (fun k => ?_) a
    rw [hEqS p hp]
    exact linearized_bianchi_of_open_metric hS hg hm hgs (fun q _ => hv.2.2 q) hgu
      hφ hψ hp c.gamma hbase (hRicci p hp).2 k
  · intro p hp
    exact (hEq p hp).symm ▸ hE p hp

end QG.Scalar.Measurements.Stations
