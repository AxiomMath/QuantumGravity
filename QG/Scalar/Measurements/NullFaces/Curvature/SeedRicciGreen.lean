import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
import QG.Scalar.Fields.Peierls.WaitCausalHomogeneous

/-! The signed Green difference in the same curved Bondi gauge. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap movePoints)
open QG.Canonical.Null (Diamond)
open QG.Scalar.Geometry.Gauge (jacobian pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff traceAdjust)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereo pole_coords areal_det_unit
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private lie_isSymm from QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private traceAdjust_traceAdjust from QG.Scalar.Geometry.Spacetime.HarmonicEinstein

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedRicciPhysicalPatch (D : Diamond e b z) : Set Four :=
  (fun p : Four => (p.1,‖p.2‖)) ⁻¹' (D.q '' D.patch)

private theorem SeedDiamondRawInputs.seedRicciPhysicalPatch_open
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    IsOpen (seedRicciPhysicalPatch (P.realize hχ hz)) := by
  let D := P.realize hχ hz
  have hImage : IsOpen (D.q '' D.patch) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨a,ha,rfl⟩
    have hSub : a ∈ P.U ×ˢ P.S :=
      ⟨(show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha).1,
        (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha).2.1⟩
    have hq := P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hSub)
    let E : QuotientPoint ≃L[ℝ] QuotientPoint :=
      (LinearEquiv.ofBijective (fderiv ℝ P.q a).toLinearMap
        (P.bondiChart_bijective_derivative hSub (D.chart.2.2.2 a ha).2.1)).toContinuousLinearEquiv
    have hD : HasFDerivAt P.q (E : QuotientPoint →L[ℝ] QuotientPoint) a :=
      (hq.differentiableAt (by simp)).hasFDerivAt
    let H := hq.toOpenPartialHomeomorph P.q hD (by simp)
    have hTar : P.q a ∈ H.target := hq.image_mem_toOpenPartialHomeomorph_target hD (by simp)
    have hInv : H.symm (P.q a) = a := hq.localInverse_apply_image hD (by simp)
    have hH : ContDiffAt ℝ ∞ H.symm (P.q a) := hq.to_localInverse hD (by simp)
    filter_upwards [hH.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds (hInv.symm ▸ ha)),
      H.open_target.mem_nhds hTar] with p hp hpH
    exact ⟨H.symm p,hp,H.right_inv hpH⟩
  exact hImage.preimage (continuous_fst.prodMk continuous_snd.norm)

theorem SeedDiamondRawInputs.seedRicciPhysicalPatch_geometry
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ p : Four, p ∈ seedRicciPhysicalPatch D ↔
      ∃ a ∈ D.patch, ∃ n : Space3, ‖n‖ = 1 ∧ radialMap D.q a n = p := by
  intro D p
  have hPos (a : QuotientPoint) (ha : a ∈ D.patch) : 0 < (D.q a).2 := by
    have h := (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha)
    exact (P.fields.orientation a ⟨h.1,h.2.1⟩ h.2.2).1
  constructor
  · rintro ⟨a,ha,hq⟩
    change D.q a = (p.1,‖p.2‖) at hq
    have hRadius : (D.q a).2 = ‖p.2‖ := congrArg Prod.snd hq
    have hr : 0 < ‖p.2‖ := hRadius ▸ hPos a ha
    refine ⟨a,ha,‖p.2‖⁻¹ • p.2,?_,?_⟩
    · simp [norm_smul,hr.ne']
    · simp [radialMap,hq,smul_smul,hr.ne']
  · rintro ⟨a,ha,n,hn,rfl⟩
    exact ⟨a,ha,by simp [radialMap,norm_smul,abs_of_pos (hPos a ha),hn]⟩

private theorem SeedDiamondRawInputs.seedRicci_metric_det
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {a : QuotientPoint}, a ∈ D.patch → ∀ {n : Space3}, ‖n‖ = 1 →
      IsUnit (D.g (radialMap D.q a n)).det := by
  intro D a ha n hn
  obtain ⟨B,hB⟩ := basis_at_direction n hn
  let E := EuclideanSpace.basisFun Axis ℝ
  let O := E.equiv B (Equiv.refl Axis)
  have hO : O (axis 0) = n := by
    have hE : E 0 = axis 0 := by simp [E,axis]
    rw [← hE,show O (E 0) = B 0 from OrthonormalBasis.equiv_apply_basis ..,hB]
  let w := facePastArealPole a.1 a.2
  let Y := flatRicci_chart D.q O
  have hBase : base w = a := (pole_coords a.1 a.2).1
  have hW : Y w = radialMap D.q a n := by
    rw [show Y w = flatRicci_chart D.q O w from rfl,flatRicci_chart_point,hBase,
      show stereo w = axis 0 from flatRicci_stereo_pole _ _,hO]
  have hChart := P.seedRicci_chart_metric hχ hz O (hBase.symm ▸ ha)
  change pullMetric Y D.g w = seedRicciArealMetric D w at hChart
  have hk : -(D.k (base w)) ≠ 0 := neg_ne_zero.mpr ((D.chart.2.2.2 _ (hBase.symm ▸ ha)).1.ne')
  have hr : radius w ≠ 0 := ((pole_coords a.1 a.2).2.1.trans_ne
    ((D.chart.2.2.2 a ha).2.1.ne'))
  have hDet : IsUnit (seedRicciArealMetric D w).det :=
    areal_det_unit (K := fun a => -D.k a) (E := fun a => D.k a * (D.V a / a.2)) hk hr
  rw [← hChart] at hDet
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact hDet.ne_zero (by simp [pullMetric,Matrix.det_mul,Matrix.det_transpose,hW,h])

/-- The moved Green difference solves the homogeneous Euler equation
throughout the open physical patch of the original curved diamond. -/
theorem SeedDiamondRawInputs.signedGreen_bondiEuler
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      QG.Canonical.Null.polarGauge D.q D.patch ξ v →
      let S := seedRicciPhysicalPatch D
      (∀ i j, ContDiffOn ℝ ∞ (fun q => D.g q i j) S) ∧
      ContDiffOn ℝ ∞ D.field S ∧
      (∀ q ∈ S, (D.g q).IsSymm) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) ∧
      ContDiffOn ℝ ∞ v.2 S ∧
      (∀ q ∈ S, (v.1 q).IsSymm) ∧
      ∀ p ∈ S, HasDerivAt (fun s : ℝ => fieldEq c (D.g+s • v.1) (D.field+s • v.2) p) 0 0 ∧
        (∀ i j, metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 p i j = 0) ∧
        scalarWaveVariation D.g v.1 D.field v.2 p = 0 := by
  intro D J R A hR hA ξ v hGauge S
  have hS : IsOpen S := P.seedRicciPhysicalPatch_open hχ hz
  have hGeometry := P.seedRicciPhysicalPatch_geometry hχ hz
  have hDate {p : Four} (hp : p ∈ S) : p.1 ∈ D.slab := by
    obtain ⟨a,ha,n,hn,rfl⟩ := (hGeometry p).mp hp
    have h := (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha)
    exact P.date a ⟨h.1,h.2.1⟩
  have hξ : ContDiffOn ℝ ∞ ξ S := by
    apply contDiffOn_infty.mpr
    intro m p hp
    obtain ⟨a,ha,n,hn,rfl⟩ := (hGeometry p).mp hp
    exact (hGauge.1 a ha n hn m).contDiffWithinAt
  have hDet (p : Four) (hp : p ∈ S) : IsUnit (D.g p).det := by
    obtain ⟨a,ha,n,hn,rfl⟩ := (hGeometry p).mp hp
    exact P.seedRicci_metric_det hχ hz ha hn
  obtain ⟨_,_,_,_,hg,hφ,_,_,_,hFields⟩ :=
    seedRaw_regularFields (e := e) hχ hz (J := Ioo (-τ) τ) P.regular
  have hMaps : S ⊆ Ioo (-τ) τ ×ˢ (univ : Set Space3) := fun p hp =>
    ⟨hDate hp,mem_univ _⟩
  have hgS (i j : Index) : ContDiffOn ℝ ∞ (fun q => D.g q i j) S := (hg i j).mono hMaps
  have hφS : ContDiffOn ℝ ∞ D.field S := hφ.mono hMaps
  have hSym (p : Four) (hp : p ∈ S) : (D.g p).IsSymm := (hFields p (hMaps hp)).1
  have hZero (p : Four) (hp : p ∈ S) : fieldEq c D.g D.field p = 0 :=
    (hFields p (hMaps hp)).2
  have hM (W : Source) (hW : ∀ m : ℕ, ContDiffOn ℝ m W.1 (Prod.fst ⁻¹' D.slab)) (i j : Index) :
      ContDiffOn ℝ ∞ (fun p => W.1 p i j) S := by
    have hW' : ContDiffOn ℝ ∞ W.1 S := contDiffOn_infty.mpr fun m =>
      (hW m).mono fun _ hp => hDate hp
    exact fun q hq => (contDiffAt_metric_iff.mp (hW'.contDiffAt (hS.mem_nhds hq)) i j).contDiffWithinAt
  have hA₁ := hM A fun m => (hA.1 m).1
  have hR₁ := hM R fun m => (hR.1 m).1
  have hA₂ : ContDiffOn ℝ ∞ A.2 S := contDiffOn_infty.mpr fun m =>
    (hA.1 m).2.mono fun _ hp => hDate hp
  have hR₂ : ContDiffOn ℝ ∞ R.2 S := contDiffOn_infty.mpr fun m =>
    (hR.1 m).2.mono fun _ hp => hDate hp
  have hN (q : Four) (hq : q ∈ S) : ((A-R).1 q).IsSymm :=
    ((hA.2 q (hDate hq)).1.sub (hR.2 q (hDate hq)).1)
  have hv₁ (i j : Index) : ContDiffOn ℝ ∞ (fun q => v.1 q i j) S :=
    ((hA₁ i j).sub (hR₁ i j)).add (lie_entry_smooth hS hgS hξ i j)
  have hv₂ : ContDiffOn ℝ ∞ v.2 S :=
    (hA₂.sub hR₂).add ((hφS.fderiv_of_isOpen hS (by simp)).clm_apply hξ)
  refine ⟨hgS,hφS,hSym,hv₁,hv₂,?_,?_⟩
  · intro q hq
    have hNear : ∀ᶠ p in 𝓝 q, p ∈ S := hS.mem_nhds hq
    exact (hN q hq).add (lie_isSymm (hNear.mono fun p hp => hSym p hp))
  · intro p hp
    have hDiff := hasDerivAt_fieldEq_sub hS hgS hφS hA₁ hA₂ hR₁ hR₂ hp (hDet p hp).ne_zero
      (hA.2 p (hDate hp)).2.1 (hR.2 p (hDate hp)).2.1
    rw [sub_self] at hDiff
    have hEuler := openMetric_movePoints_Euler hS hgS hφS
      (V := A-R) (fun i j => (hA₁ i j).sub (hR₁ i j)) (hA₂.sub hR₂) hξ
      hSym hN hDet hZero hp hDiff
    have hAt (f : Four → ℝ) (hf : ContDiffOn ℝ ∞ f S) : ContDiffAt ℝ 2 f p :=
      (hf.of_le (by simp)).contDiffAt (hS.mem_nhds hp)
    have hRate := hasDerivAt_fieldEq_at_solution (m := v.1) (ψ := v.2)
      (fun i j => hAt _ (hgS i j)) (fun i j => hAt _ (hv₁ i j))
      (hAt _ hφS) (hAt _ hv₂) (hDet p hp) (hSym p hp) (hZero p hp)
    refine ⟨hEuler,?_,congrArg Prod.snd (hRate.unique hEuler)⟩
    let G := D.g p
    let M : Tensor := Matrix.of (metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 p)
    let T := (-c.gamma⁻¹) • traceAdjust G M
    have hRaised : raise G T = 0 := congrArg Prod.fst (hRate.unique hEuler)
    have hUnit : IsUnit G.det := hDet p hp
    have hT : T = 0 := calc
      T = (G * G⁻¹) * T * (G⁻¹ * G) := by
        rw [Matrix.mul_nonsing_inv _ hUnit, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mul, Matrix.mul_one]
      _ = G * raise G T * G := by simp only [raise,Matrix.mul_assoc]
      _ = 0 := by rw [hRaised, Matrix.mul_zero, Matrix.zero_mul]
    have hγ : -c.gamma⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (QG.Geometry.gamma_pos c).ne')
    have hTrace : traceAdjust G M = 0 := (smul_eq_zero.mp hT).resolve_left hγ
    have hM₀ := congrArg (traceAdjust G) hTrace
    rw [traceAdjust_traceAdjust _ _ hUnit (hSym p hp)] at hM₀
    have hM₀' : M = 0 := by
      simpa only [traceAdjust,contract,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,
        zero_div,zero_smul,sub_zero] using hM₀
    exact fun i j => congrArg (fun N : Tensor => N i j) hM₀'

end QG.Scalar.Laboratory
