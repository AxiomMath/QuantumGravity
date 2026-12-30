import QG.Scalar.Measurements.NullFaces.Charts.FaceADMRawFlux
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
import QG.Scalar.Measurements.NullFaces.Flux.SourceZeroPair

/-! The original signed Green pair gives one smooth closed Lagrange current on the entire slab. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Fields
open QG.Canonical.Null (Diamond)
open QG.Scalar.Geometry.ADM
open QG.Scalar.Integration (admAssemble_of_signature)
open QG.Scalar.Measurements.Stations (station_metric_det station_scalar_smooth)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private admInverseTime from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

private theorem seedStokes_metric_entries {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (i k : Index) :
    ContDiffOn ℝ ∞ (fun p => g p i k) O :=
  fun _ hp => ((contDiffAt_metric_iff.mp (hg.contDiffAt (hO.mem_nhds hp))) i k).contDiffWithinAt

private theorem seedStokes_signedRegular (D : Diamond e b z) {J R A : Source}
    (hR : Green c D.g D.field D.slab J R true) (hA : Green c D.g D.field D.slab J A false) :
    let V := A-R
    let O := Prod.fst ⁻¹' D.slab
    ContDiffOn ℝ ∞ V.1 O ∧ ContDiffOn ℝ ∞ V.2 O ∧
    ∀ p ∈ O, (V.1 p).IsSymm := by
  dsimp only
  exact ⟨contDiffOn_infty.mpr fun m => (hA.1 m).1.sub (hR.1 m).1,
    contDiffOn_infty.mpr fun m => (hA.1 m).2.sub (hR.1 m).2,
    fun p hp => (hA.2 p hp).1.sub (hR.2 p hp).1⟩

private theorem seedStokes_signedEuler (D : Diamond e b z) {J R A : Source}
    (hR : Green c D.g D.field D.slab J R true) (hA : Green c D.g D.field D.slab J A false)
    {p : Four} (hp : p.1 ∈ D.slab) :
    HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • (A-R).1) (D.field + s • (A-R).2) p)
      0 0 := by
  have hO : IsOpen (Prod.fst ⁻¹' D.slab : Set Four) := D.regular.1.preimage continuous_fst
  have hA₁ := seedStokes_metric_entries hO (contDiffOn_infty.mpr fun m => (hA.1 m).1)
  have hR₁ := seedStokes_metric_entries hO (contDiffOn_infty.mpr fun m => (hR.1 m).1)
  have hA₂ := contDiffOn_infty.mpr fun m => (hA.1 m).2
  have hR₂ := contDiffOn_infty.mpr fun m => (hR.1 m).2
  simpa only [sub_self] using hasDerivAt_fieldEq_sub hO (wardBackground_smooth D)
    (station_scalar_smooth D) hA₁ hA₂ hR₁ hR₂ (show p ∈ Prod.fst ⁻¹' D.slab from hp)
    (station_metric_det D p hp).ne (hA.2 p hp).2.1 (hR.2 p hp).2.1

/-- Smoothness and vanishing divergence of the unmoved signed Green current everywhere on the
actual open time slab. Both arguments use advanced minus retarded. -/
theorem seedStokes_current_closed (D : Diamond e b z) {J₁ J₂ R₁ R₂ A₁ A₂ : Source}
    (hR₁ : Green c D.g D.field D.slab J₁ R₁ true) (hA₁ : Green c D.g D.field D.slab J₁ A₁ false)
    (hR₂ : Green c D.g D.field D.slab J₂ R₂ true) (hA₂ : Green c D.g D.field D.slab J₂ A₂ false) :
    let j := einsteinScalarLagrangeCurrent c D.g D.field (A₁-R₁) (A₂-R₂)
    let O := Prod.fst ⁻¹' D.slab
    (∀ i, ContDiffOn ℝ ∞ (j i) O) ∧ ∀ p ∈ O, (∑ i, d4 (j i) i p) = 0 := by
  intro j O
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  obtain ⟨hu,huφ,huSym⟩ := seedStokes_signedRegular D hR₁ hA₁
  obtain ⟨hw,hwφ,hwSym⟩ := seedStokes_signedRegular D hR₂ hA₂
  have hU := seedStokes_metric_entries hO hu
  have hW := seedStokes_metric_entries hO hw
  have hg := wardBackground_smooth D
  have hφ := station_scalar_smooth D
  have hD := station_metric_det D
  refine ⟨einsteinScalarLagrangeCurrent_smooth hO hg hD hφ hU huφ hW hwφ,?_⟩
  intro p hp
  have hz (U W : Source) (hLin : HasDerivAt (fun s : ℝ => fieldEq c
      (D.g + s • U.1) (D.field + s • U.2) p) 0 0) :
      reciprocityPairDensity D.g (covariantEulerVariation c D.g D.field U) W p = 0 := by
    have hM : (covariantEulerVariation c D.g D.field U).1 p = 0 := congrArg Prod.fst hLin.deriv
    have hΦ : (covariantEulerVariation c D.g D.field U).2 p = 0 := congrArg Prod.snd hLin.deriv
    simp [reciprocityPairDensity,contract,hM,hΦ]
  have h := einsteinScalar_euler_lagrange_at_solution hO hg (original_symm (D := D)) hD hφ
    hU huφ huSym hW hwφ hwSym hp (facePast_originalFieldEq (D := D) hp)
  rw [hz _ _ (seedStokes_signedEuler D hR₁ hA₁ hp),hz _ _ (seedStokes_signedEuler D hR₂ hA₂ hp),
    sub_self] at h
  exact h.symm

private theorem seedStokes_ADM (D : Diamond e b z) (p : Four) (hp : p.1 ∈ D.slab) :
    (spatialBlock (D.g p)).PosDef ∧ 0 < blockLapseSq (D.g p) := by
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date (D := D) hp
  obtain ⟨hb,hs,_⟩ := (e.evolution _ d hy hsize hd).1.2 p.1 (abs_le.mp ht)
  obtain ⟨hPos,_,_,_⟩ := (e.constrained _ hb hs).1.margins p.2
  have hP : (spatialBlock (D.g p)).PosDef := hPos
  have hDet := station_metric_det D p hp
  have hN : 0 < lapseOf (D.g p) := by
    have hEntry := div_neg_of_pos_of_neg hP.det_pos hDet
    rw [← admInverseTime (D.g p)] at hEntry
    exact Real.sqrt_pos.mpr (neg_pos.mpr (inv_lt_zero.mpr hEntry))
  have hSq := blockLapseSq_assemble (spatialBlock (D.g p)) (lapseOf (D.g p)) (shiftOf (D.g p)) hP
  rw [admAssemble_of_signature (original_symm (D := D) p hp) hP hDet] at hSq
  rw [hSq]
  exact ⟨hP,sq_pos_of_pos hN⟩

/-- The equator ADM pairing is minus the time component of that same current, with the
crossed shift divergence removed by the original compact slice support. -/
theorem seedStokes_equator_current (D : Diamond e b z) {J₁ J₂ R₁ R₂ A₁ A₂ : Source}
    (hR₁ : Green c D.g D.field D.slab J₁ R₁ true) (hA₁ : Green c D.g D.field D.slab J₁ A₁ false)
    (hR₂ : Green c D.g D.field D.slab J₂ R₂ true) (hA₂ : Green c D.g D.field D.slab J₂ A₂ false)
    {K : Set Space3} (hK : IsCompact K) (hZero : ∀ y ∉ K, ZeroPerturbationGerm (A₂-R₂) (0,y)) :
    fullCanonicalForm (fun y => boundaryLegendreDirection c D.g D.field (A₁-R₁) (0,y))
      (fun y => boundaryLegendreDirection c D.g D.field (A₂-R₂) (0,y)) =
      -(∫ y, einsteinScalarLagrangeCurrent c D.g D.field (A₁-R₁) (A₂-R₂) 0 (0,y)) := by
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  have h0 : (0 : ℝ) ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  obtain ⟨hu,huφ,huSym⟩ := seedStokes_signedRegular D hR₁ hA₁
  obtain ⟨hw,hwφ,hwSym⟩ := seedStokes_signedRegular D hR₂ hA₂
  have hg : ContDiffOn ℝ ∞ D.g O := fun p hp => (contDiffAt_metric_iff.mpr
    (fun i k => (wardBackground_smooth D i k).contDiffAt (hO.mem_nhds hp))).contDiffWithinAt
  obtain ⟨hPoint,hShift⟩ := einsteinScalarLagrangeCurrent_time_legendre (c := c)
    hO hg (station_scalar_smooth D) hu huφ hw hwφ
    (fun p hp => ⟨original_symm (D := D) p hp,huSym p hp,hwSym p hp⟩) (seedStokes_ADM D)
  have hCont := ((seedStokes_current_closed D hR₁ hA₁ hR₂ hA₂).1 0).continuousOn
  have hSlice := hCont.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun y : Space3 => ((0 : ℝ),y)) univ O from fun _ _ => h0)
  have h := integral_einsteinScalarLagrangeCurrent_time_legendre D.regular.1 h0 hK hZero
    (fun y => hPoint (0,y) h0) (fun i => (hShift i).of_le (by simp)) (continuousOn_univ.mp hSlice)
  rw [h,neg_neg]
  rfl

end QG.Scalar.Laboratory
