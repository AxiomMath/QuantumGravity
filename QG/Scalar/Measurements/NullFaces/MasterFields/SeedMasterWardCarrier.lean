import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCarrierBox
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCompact
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardImage
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardDifferenceLinear
import QG.Scalar.Fields.Reconstruction.SourcedInverseDensity

/-! Complete compact Euler images with a prescribed interior carrier. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Canonical.Null
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open private inv_time_det from QG.Scalar.Fields.Reconstruction.SourcedInverseDensity
open private compactGraph_cutoff from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCompact
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private box_congr from QG.Scalar.Geometry.Spacetime.IsometryConnection

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z}

private theorem wardCarrier_invTime_ne (p : Four) (hp : p.1 ∈ D.slab) :
    (D.g p)⁻¹ 0 0 ≠ 0 := by
  obtain ⟨d, hd, hy, hsize, ht⟩ := diamond_regular_date (D := D) hp
  obtain ⟨hb, hs, _⟩ := (e.evolution _ d hy hsize hd).1.2 p.1 (abs_le.mp ht)
  have hsp := ((e.constrained _ hb hs).1.margins p.2).1
  have hsp' : (spatialBlock (D.g p)).PosDef := by
    simpa only [Pi.zero_apply, add_zero, liftMetric, Diamond.g, Canonical.waitMetric,
      Canonical.segment, metricPath, Canonical.Energy.spatialBlock_assemble] using hsp
  rw [inv_time_det]
  exact div_ne_zero hsp'.det_pos.ne' (station_metric_det D p hp).ne

private theorem wardCarrier_scalarDerivative {ψ : Function4} (hψ : ContDiff ℝ ∞ ψ)
    {p : Four} (hp : p.1 ∈ D.slab) :
    HasDerivAt (fun s : ℝ => box D.g (D.field + s • ψ) p) (box D.g ψ p) 0 := by
  have hO : IsOpen ((Prod.fst : Four → ℝ) ⁻¹' D.slab) := D.regular.1.preimage continuous_fst
  have hNear := hO.mem_nhds (show p ∈ Prod.fst ⁻¹' D.slab from hp)
  have hg (i j : Index) : DifferentiableAt ℝ (fun q => D.g q i j) p :=
    ((wardBackground_smooth D i j).contDiffAt hNear).differentiableAt (by simp)
  have hφ : ContDiffAt ℝ 2 D.field p :=
    ((station_scalar_smooth D).contDiffAt hNear).of_le (by simp)
  have hψ₂ : ContDiffAt ℝ 2 ψ p := (hψ.of_le (by simp)).contDiffAt
  have hdet := isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne
  have h := hasDerivAt_box_affine (m := (0 : Metric4)) hg (fun _ _ => differentiableAt_const _)
    hdet hφ hψ₂
  have hMetric (s : ℝ) : affineMetric D.g 0 s = D.g := by
    funext q
    simp [affineMetric]
  have hAffine (s : ℝ) : affineScalar D.field ψ s = D.field + s • ψ := rfl
  have hConn (a i j : Index) : connectionVariation D.g 0 p a i j = 0 := by
    simp [connectionVariation, connectionNumerator, raise, d4]
  have hWave : scalarWaveVariation D.g 0 D.field ψ p = box D.g ψ p := by
    simp [scalarWaveVariation, contract, raise, contractedConnectionVariation, hConn]
  simpa only [hMetric, hAffine, hWave] using h

/-- A scalar compact variation has a complete Euler image with exactly the
same carrier, containing the prescribed compact set inside the open patch. -/
theorem seedMaster_wardCarrier {K O : Set Four} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hOD : O ⊆ D.domain) :
    ∃ ψ : Function4, ∃ S : Source,
      let B : Source := (0, ψ)
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ K ⊆ locus B ∧ locus B = locus S ∧ locus S ⊆ O ∧
        completeIn D S ∧ ∀ p : Four, p.1 ∈ D.slab →
          HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • B.1) (D.field + s • B.2) p)
            (S.1 p, S.2 p) 0 := by
  obtain ⟨β, hβ, hβC, hβO, hβOne⟩ := compactGraph_cutoff hO hK hKO
  have hDate (p : Four) (hp : p ∈ D.domain) : p.1 ∈ D.slab :=
    D.regular.2.1 (stationPrior_domain_dates D (subset_closure hp))
  obtain ⟨w, hBox⟩ := seedMaster_wardCarrier_box hβ (g := D.g) (fun p hp =>
    wardCarrier_invTime_ne p (hDate p (hOD (hβO (subset_tsupport β hp)))))
  let ψ (p : Four) := β p * Real.exp (w * p.1)
  let B : Source := (0, ψ)
  have hψ : ContDiff ℝ ∞ ψ := hβ.mul (by
    show ContDiff ℝ ∞ (fun p : Four => Real.exp (w * p.1))
    fun_prop)
  have hSupp : Function.support ψ = Function.support β := by
    ext p
    simp [ψ, Function.mem_support, (Real.exp_pos (w * p.1)).ne']
  have hT : tsupport ψ = tsupport β := congrArg closure hSupp
  have hψC : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [hT]
    exact hβC
  have hB : locus B = tsupport β := by simp [B, locus, hT]
  have hZero : MetricSource B.1 :=
    ⟨by
      change IsCompact (tsupport (0 : Metric4))
      simp, fun n => contDiff_const, fun p => Matrix.isSymm_zero⟩
  obtain ⟨S, hS, hSB, hEq⟩ := seedMaster_fieldEq_complete_image D B hZero hψC
    (fun _ => hψ.of_le (by simp)) (by rw [hB]; exact hβO.trans hOD)
  have hScalar (p : Four) (hp : p.1 ∈ D.slab) : S.2 p = box D.g ψ p := by
    have hDer := (hEq p hp).snd
    change HasDerivAt (fun s : ℝ => box (D.g + s • (0 : Metric4)) (D.field + s • ψ) p)
      (S.2 p) 0 at hDer
    exact (by simpa only [smul_zero, add_zero] using hDer :
      HasDerivAt (fun s : ℝ => box D.g (D.field + s • ψ) p) (S.2 p) 0).unique
        (wardCarrier_scalarDerivative hψ hp)
  have hSupport : Function.support (box D.g ψ) ⊆ Function.support S.2 := by
    intro p hp
    by_cases hd : p.1 ∈ D.slab
    · exact fun h => hp ((hScalar p hd).symm.trans h)
    · have hOut : p ∉ tsupport ψ := fun h => hd (hDate p (hOD (hβO (hT ▸ h))))
      have hGerm := notMem_tsupport_iff_eventuallyEq.mp hOut
      exact (hp (by
        rw [box_congr (EventuallyEq.rfl (f := D.g)) hGerm]
        have hD (i : Index) : d4 (0 : Function4) i = 0 := by
          funext q
          simp [d4, fderiv_zero]
        simp [box, hD])).elim
  have hBS : locus B ⊆ locus S := by
    rw [hB]
    exact hBox.trans ((closure_mono hSupport).trans subset_union_right)
  refine ⟨ψ, S, hψ, hψC, ?_, subset_antisymm hBS hSB, hSB.trans (by rw [hB]; exact hβO), hS, hEq⟩
  intro p hp
  rw [hB]
  apply subset_tsupport
  change β p ≠ 0
  rw [(hβOne p hp).eq_of_nhds]
  exact one_ne_zero

/-- A homogeneous variation supported in the causal past of the prescribed
compact set is the signed difference of two Green responses to one source. -/
theorem seedMaster_wardCarrier_green {K O : Set Four} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hOD : O ⊆ D.domain) (W : Source)
    (hW : ∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab))
    (hEq : ∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0)
    (hPast : ∀ p : Four, p.1 ∈ D.slab → (W.1 p, W.2 p) ≠ 0 →
      ∃ q ∈ K, Reaches D.g D.slab p q) :
    ∃ S R A, completeIn D S ∧ Green c D.g D.field D.slab S R true ∧
      Green c D.g D.field D.slab S A false ∧ A - R = W := by
  obtain ⟨ψ, S, hψ, _, hKB, hBS, _, hS, hB⟩ :=
    seedMaster_wardCarrier (D := D) hK hO hKO hOD
  let B : Source := (0, ψ)
  have hBLocus (p : Four) (hp : (B.1 p, B.2 p) ≠ 0) : p ∈ locus S := by
    rw [← hBS]
    by_contra hn
    obtain ⟨hm, hs⟩ := source_off_locus hn
    exact hp (Prod.ext hm hs)
  have hReg (n : ℕ) : ContDiffOn ℝ n B.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n B.2 (Prod.fst ⁻¹' D.slab) :=
    ⟨contDiffOn_const, (hψ.of_le (by simp)).contDiffOn⟩
  refine ⟨S, B, B + W, hS, ⟨hReg, ?_⟩, ⟨fun n =>
    ⟨(hReg n).1.add (hW n).1, (hReg n).2.add (hW n).2⟩, ?_⟩, by abel⟩
  · intro p hp
    exact ⟨Matrix.isSymm_zero, hB p hp, fun hn => ⟨p, hBLocus p hn, .refl⟩⟩
  · intro p hp
    have hOpen : IsOpen ((Prod.fst : Four → ℝ) ⁻¹' D.slab) := D.regular.1.preimage continuous_fst
    have hNear := hOpen.mem_nhds (show p ∈ Prod.fst ⁻¹' D.slab from hp)
    have hg (i j : Index) : ContDiffAt ℝ 2 (fun q => D.g q i j) p :=
      ((wardBackground_smooth D i j).contDiffAt hNear).of_le (by simp)
    have hφ : ContDiffAt ℝ 2 D.field p :=
      ((station_scalar_smooth D).contDiffAt hNear).of_le (by simp)
    have hdet := isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne
    have hEuler := seedMaster_hasDerivAt_fieldEq_add hg hφ hdet (original_symm (D := D) p hp)
      (facePast_originalFieldEq (D := D) hp)
      (fun i j => contDiffAt_metric_iff.mp ((hReg 2).1.contDiffAt hNear) i j)
      ((hReg 2).2.contDiffAt hNear)
      (fun i j => contDiffAt_metric_iff.mp ((hW 2).1.contDiffAt hNear) i j)
      ((hW 2).2.contDiffAt hNear) (hB p hp) (hEq p hp).2
    refine ⟨Matrix.isSymm_zero.add (hEq p hp).1, by simpa only [add_zero] using hEuler, ?_⟩
    intro hn
    by_cases hBn : (B.1 p, B.2 p) = 0
    · have hB₁ : B.1 p = 0 := congrArg Prod.fst hBn
      have hB₂ : B.2 p = 0 := congrArg Prod.snd hBn
      have hWn : (W.1 p, W.2 p) ≠ 0 := by
        intro h
        apply hn
        change (B.1 p + W.1 p, B.2 p + W.2 p) = 0
        simpa only [hB₁, hB₂, zero_add] using h
      obtain ⟨q, hq, hreach⟩ := hPast p hp hWn
      exact ⟨q, hBS ▸ hKB hq, hreach⟩
    · exact ⟨p, hBLocus p hBn, .refl⟩

end QG.Scalar.Measurements.Stations
