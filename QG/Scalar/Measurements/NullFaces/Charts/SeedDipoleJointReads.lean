import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointTube
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointScalar
import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

noncomputable section
open Set Filter QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory
open QG.Scalar.Geometry PilotGrazingNewtonMargin
open private rimSignedSeedLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}

theorem seedIncoming_signedScalar_zero (χ : Test) (s t r : ℝ) :
    seedIncoming_signedScalar e χ ((0,s),t,r) = 0 := by
  have hLabel : rimSignedSeedLabel χ (0,s) = 0 := by simp [rimSignedSeedLabel]
  rw [seedIncoming_signedScalar,hLabel,(seedVacuum_waitFields (e := e)).2]
  rfl

theorem seedJointScalarReads_vacuum (χ : Test) (α : Param × ℝ × ℝ → ℝ)
    (q : (Param × ℝ) × ℝ → ℝ × ℝ) (s t r : ℝ)
    (hq : DifferentiableAt ℝ (jointScalarPullback (seedIncoming_signedScalar e χ) q) (((0,s),t),r)) :
    seedJointScalarRadial (seedIncoming_signedScalar e χ) q (((0,s),t),r) = 0 ∧
    seedJointScalarTransverse α (seedIncoming_signedScalar e χ) q (((0,s),t),r) = 0 := by
  let p : Param := (0,s)
  let Φ := jointScalarPullback (seedIncoming_signedScalar e χ) q
  have hR : (fun a : ℝ => Φ ((p,t),a)) = 0 := by
    funext a
    exact seedIncoming_signedScalar_zero χ s _ _
  have hU : (fun a : ℝ => Φ ((p,a),r)) = 0 := by
    funext a
    exact seedIncoming_signedScalar_zero χ s _ _
  have hDR := hq.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r (p,t)).prodMk (hasDerivAt_id' r))
  have hDU := hq.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_const t p).prodMk (hasDerivAt_id' t)).prodMk (hasDerivAt_const t r))
  have hRad : fderiv ℝ Φ ((p,t),r) ((0,0),1) = 0 := by
    change HasDerivAt (fun a => Φ ((p,t),a)) (fderiv ℝ Φ ((p,t),r) ((0,0),1)) r at hDR
    rw [hR] at hDR
    exact hDR.unique (hasDerivAt_const r (0 : ℝ))
  have hTrans : fderiv ℝ Φ ((p,t),r) ((0,1),0) = 0 := by
    change HasDerivAt (fun a => Φ ((p,a),r)) (fderiv ℝ Φ ((p,t),r) ((0,1),0)) t at hDU
    rw [hU] at hDU
    exact hDU.unique (hasDerivAt_const t (0 : ℝ))
  exact ⟨hRad,by
    change -(α (p,t,0))⁻¹ * fderiv ℝ Φ ((p,t),r) ((0,1),0) = 0
    rw [hTrans,mul_zero]⟩

theorem seedJointAffineCoefficient_smooth {ψ α β : Param × ℝ × ℝ → ℝ}
    {O : Set (Param × ℝ × ℝ)}
    {P : Set (Param × ℝ)} {p₀ : Param} (C : SeedPolarJointChart O P p₀)
    (hψ : ContDiffOn ℝ ∞ ψ O) (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O)
    (hψ₀ : ∀ p ∈ O, ψ p ≠ 0) (hα₀ : ∀ p ∈ O, α p ≠ 0) :
    ContDiffOn ℝ ∞ (seedJointAffineCoefficient ψ α β C.chart) C.domain := by
  have hP := contDiffOn_fst.fst.prodMk C.chart_smooth
  have hΨ := hψ.comp hP C.states
  have hN := hα.comp hP C.states
  have hV := hβ.comp hP C.states
  have hAxis := hα.comp (contDiffOn_fst.fst.prodMk
    (contDiffOn_fst.snd.prodMk contDiffOn_const)) C.axis_states
  have hD := C.chart_smooth.fderiv_of_isOpen C.open_domain (m := ∞) (by simp)
  have ht : ContDiffOn ℝ ∞ (fun a => fderiv ℝ C.chart a ((0,1),0)) C.domain :=
    hD.clm_apply contDiffOn_const
  have hr : ContDiffOn ℝ ∞ (fun a => fderiv ℝ C.chart a ((0,0),1)) C.domain :=
    hD.clm_apply contDiffOn_const
  have hv := (hN.div (hΨ.pow 2) (fun a ha => pow_ne_zero 2 (hψ₀ _ (C.states ha)))).add hV
  exact ((hN.mul (hΨ.pow 2)).mul hr.fst).mul
    ((hAxis.inv (fun a ha => hα₀ _ (C.axis_states ha))).neg.mul (ht.snd.add (hv.mul ht.fst)))

/-- The common physical profiles and their signed joint incoming chart. -/
structure SeedDipoleJointContext (e : QG.Canonical.Background x) (χ : Test) (shape : ℝ) where
  args : Set (Param × ℝ)
  open_args : IsOpen args
  args_reference : ((0,shape),0) ∈ args
  states : Set (Param × ℝ × ℝ)
  chart : SeedPolarJointChart states args (0,shape)
  psi_smooth : ContDiffOn ℝ ∞ (seedIncoming_signedPsi e χ) states
  lapse_smooth : ContDiffOn ℝ ∞ (seedIncoming_signedLapse e χ) states
  shift_smooth : ContDiffOn ℝ ∞ (seedIncoming_signedShift e χ) states
  scalar_smooth : ContDiffOn ℝ ∞ (seedIncoming_signedScalar e χ) states
  psi_pos : ∀ a ∈ states, 0 < seedIncoming_signedPsi e χ a
  lapse_pos : ∀ a ∈ states, 0 < seedIncoming_signedLapse e χ a

def SeedDipoleJointContext.mixed {χ : Test} {shape : ℝ} (C : SeedDipoleJointContext e χ shape) :=
  seedJointAffineCoefficient (seedIncoming_signedPsi e χ) (seedIncoming_signedLapse e χ)
    (seedIncoming_signedShift e χ) C.chart.chart

def SeedDipoleJointContext.radial {χ : Test} {shape : ℝ} (C : SeedDipoleJointContext e χ shape) :=
  seedJointScalarRadial (seedIncoming_signedScalar e χ) C.chart.chart

def SeedDipoleJointContext.transverse {χ : Test} {shape : ℝ} (C : SeedDipoleJointContext e χ shape) :=
  seedJointScalarTransverse (seedIncoming_signedLapse e χ) (seedIncoming_signedScalar e χ) C.chart.chart

theorem SeedDipoleJointContext.smooth {χ : Test} {shape : ℝ} (C : SeedDipoleJointContext e χ shape) :
    ContDiffOn ℝ ∞ C.mixed C.chart.domain ∧ ContDiffOn ℝ ∞ C.radial C.chart.domain ∧
      ContDiffOn ℝ ∞ C.transverse C.chart.domain := by
  refine ⟨seedJointAffineCoefficient_smooth C.chart C.psi_smooth C.lapse_smooth C.shift_smooth
    (fun a ha => (C.psi_pos a ha).ne') (fun a ha => (C.lapse_pos a ha).ne'),?_⟩
  exact seedJointScalarReads_smooth C.chart.open_domain C.chart.chart_smooth C.lapse_smooth
    C.scalar_smooth (fun a ha => (C.lapse_pos a ha).ne') C.chart.states C.chart.axis_states

theorem SeedDipoleJointContext.vacuum {χ : Test} {shape : ℝ} (C : SeedDipoleJointContext e χ shape)
    {s t r : ℝ} (ha : (((0,s),t),r) ∈ C.chart.domain) :
    C.radial (((0,s),t),r) = 0 ∧ C.transverse (((0,s),t),r) = 0 :=
  seedJointScalarReads_vacuum χ (seedIncoming_signedLapse e χ) C.chart.chart s t r
    (((jointScalarPullback_smooth C.chart.chart_smooth C.scalar_smooth C.chart.states).contDiffAt
      (C.chart.open_domain.mem_nhds ha)).differentiableAt (by simp))

end QG.Scalar.Laboratory
