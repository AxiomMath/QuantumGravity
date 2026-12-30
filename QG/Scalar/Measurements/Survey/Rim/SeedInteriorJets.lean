import QG.Scalar.Measurements.Survey.Rim.ParameterJets
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
import QG.Scalar.Measurements.Survey.Apparatus.StationPriorGeometry
import QG.Scalar.Fields.Peierls.WaitChartFamily
import QG.Scalar.Geometry.Dirichlet.Buffers

/-! Parameter jet regularity of the literal signed singleton fields. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Canonical.TangentBuffer
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Fields
open QG.Scalar.Laboratory (stationPrior_domain_dates)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin (rimSignedSeed_smoothFamily)
open private rimSignedSeedLabel rimStrengthToAmplitude rimSignedSeedLabel_eq
  from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {H : Harmonics}
  {b : ℝ} {χ : Test} {P : Prior e χ b H}

private theorem seed_energy_smoothFamily {V : Set Param}
    (hPositive : ∀ θ ∈ V, 0 < θ.1) (hLabel : ∀ θ ∈ V, P.z θ = seedLabel c χ θ) :
    SmoothFamily (fun θ => energyData c (P.z θ)) V := by
  have hRep : ContDiffOn ℝ ∞ (rimStrengthToAmplitude c) V := by
    unfold rimStrengthToAmplitude
    have hQuot : ContDiffOn ℝ ∞ (fun θ : Param => θ.1 / (Real.pi * c.G)) V :=
      contDiffOn_fst.div_const _
    exact (hQuot.sqrt (fun θ hθ => (div_pos (hPositive θ hθ)
      (mul_pos Real.pi_pos c.gravity)).ne')).prodMk contDiffOn_snd
  have hEq (θ : Param) (hθ : θ ∈ V) :
      P.z θ = rimSignedSeedLabel χ (rimStrengthToAmplitude c θ) :=
    (hLabel θ hθ).trans (rimSignedSeedLabel_eq c χ θ).symm
  have hFam := rimSignedSeed_smoothFamily c χ
  refine ⟨fun θ hθ => ?_, fun m => ?_⟩
  · change SmoothEnergy (energyData c (P.z θ))
    rw [hEq θ hθ]
    exact hFam.1 _ (mem_univ _)
  · apply ((hFam.2 m).comp hRep (fun _ _ => mem_univ _)).congr
    intro θ hθ
    simp only [Function.comp_apply, hEq θ hθ]

private theorem seed_segment (θ : Param) :
    Canonical.segment e [(P.z θ, 0)] 0 = e.flow (energyData c (P.z θ)) := by
  simp [Canonical.segment, Canonical.restart, Canonical.follow]

private def parameterSpacetime (q : Param × Four) : (Param × ℝ) × Space3 :=
  ((q.1, q.2.1), q.2.2)

private theorem parameterSpacetime_smooth : ContDiff ℝ ∞ parameterSpacetime :=
  (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)

/-- On every date of the actual diamond slab, the canonical fields are
jointly smooth in parameter and spacetime on an ambient neighbourhood.
The diamond's regularity and the evolution buffer supply the size and
time bounds locally at each observation. -/
theorem seed_fields_contDiffAt_joint (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {V : Set Param} (hV : IsOpen V) (hPositive : ∀ θ ∈ V, 0 < θ.1)
    (hLabel : ∀ θ ∈ V, P.z θ = seedLabel c χ θ)
    {θ : Param} (hθ : θ ∈ V) {p : Four} (hp : p.1 ∈ (P.D θ).slab) :
    (ContDiffAt ℝ ∞ (fun q : Param × Four => (P.D q.1).field q.2) (θ, p)) ∧
    ∀ i k : Index, ContDiffAt ℝ ∞ (fun q : Param × Four => (P.D q.1).g q.2 i k) (θ, p) := by
  obtain ⟨δ, hδ, _, hSize, hTime⟩ := diamond_regular_date (D := P.D θ) hp
  have hStart : Canonical.restart e [(P.z θ, 0)] 0 = energyData c (P.z θ) := by
    simp [Canonical.restart, Canonical.follow]
  obtain ⟨N⟩ := familyBuffer e hV hθ (seed_energy_smoothFamily hPositive hLabel)
    (hStart ▸ hSize) hδ
  let U := N.domain ×ˢ Ioo (-N.horizon) N.horizon
  let f (q : Param × ℝ) := e.flow (energyData c (P.z q.1)) q.2
  have hF (q : Param × ℝ) (hq : q ∈ U) : inBall B.radius (f q) ∧ SmoothEnergy (f q) := by
    obtain ⟨hBall, hSmooth, _⟩ :=
      (N.equation q.1 hq.1).2.2.1.2 q.2 (Ioo_subset_Icc_self hq.2)
    exact ⟨⟨hBall.1, hBall.2.trans_le hRadius⟩, hSmooth⟩
  obtain ⟨hMetric, hScalar⟩ :=
    stationarySlice_family_contDiffOn B hF (fun m => N.planes m)
  have hOpen : IsOpen (U ×ˢ (univ : Set Space3)) :=
    (N.openDomain.prod isOpen_Ioo).prod isOpen_univ
  have hNear : U ×ˢ (univ : Set Space3) ∈ 𝓝 (parameterSpacetime (θ, p)) :=
    hOpen.mem_nhds ⟨⟨N.centre, N.publicTime hTime⟩, mem_univ _⟩
  refine ⟨?_, fun i k => ?_⟩
  · simpa only [Function.comp_def, parameterSpacetime, f, Canonical.Null.Diamond.field,
      Canonical.waitScalar, seed_segment, scalarPath] using
      (hScalar.contDiffAt hNear).comp (θ, p) parameterSpacetime_smooth.contDiffAt
  · simpa only [Function.comp_def, parameterSpacetime, f, Canonical.Null.Diamond.g,
      Canonical.waitMetric, seed_segment, metricPath, hLift] using
      ((hMetric i k).contDiffAt hNear).comp (θ, p) parameterSpacetime_smooth.contDiffAt

/-- Every compact interior observation has its date in the common signed
slab, using the causal date bounds of one diamond in the prior. -/
theorem interiorCompact_dates_of_signedSlab {K : Set Four} {τ : ℝ}
    (hK : interiorCompact P K) (hSlab : ∀ θ ∈ P.box, (P.D θ).slab = Ioo (-τ) τ) :
    ∀ p ∈ K, p.1 ∈ Ioo (-τ) τ := by
  obtain ⟨_, η, hη, hDomain⟩ := hK
  let θ : P.box := ⟨P.center, Metric.mem_closedBall_self P.positive.1.le⟩
  intro p hp
  have hIn := hDomain θ (Metric.self_subset_thickening hη K hp)
  have hDates := stationPrior_domain_dates (P.D θ.val) (subset_closure hIn)
  exact hSlab θ.val θ.property ▸ (P.D θ.val).regular.2.1 hDates

/-- The canonical fields are smooth in spacetime on the signed observation
strip and their literal ordered jets have continuous parameter derivatives
on the closed prior times any observation set in that strip. -/
theorem seed_interior_jet_inputs (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {V : Set Param} (hV : IsOpen V) (hBox : P.box ⊆ V)
    (hPositive : ∀ θ ∈ V, 0 < θ.1) (hLabel : ∀ θ ∈ V, P.z θ = seedLabel c χ θ)
    {K : Set Four} {τ : ℝ}
    (hSlab : ∀ θ ∈ P.box, (P.D θ).slab = Ioo (-τ) τ)
    (hDates : ∀ p ∈ K, p.1 ∈ Ioo (-τ) τ) :
    let U : Set Four := Ioo (-τ) τ ×ˢ univ
    (∀ θ : P.box, ContDiffOn ℝ ∞ (P.D θ.val).field U) ∧
    (∀ (θ : P.box) (i k : Index), ContDiffOn ℝ ∞ (fun p => (P.D θ.val).g p i k) U) ∧
    (∀ js : List Index, ParameterDerivativeOn P.box K (fun θ => jet4 (P.D θ).field js)) ∧
    ∀ (js : List Index) (i k : Index),
      ParameterDerivativeOn P.box K (fun θ => jet4 (fun p => (P.D θ).g p i k) js) := by
  have hJoint (θ : Param) (hθ : θ ∈ P.box) (p : Four) (hp : p.1 ∈ Ioo (-τ) τ) :=
    seed_fields_contDiffAt_joint B hLift hRadius hV hPositive hLabel (hBox hθ)
      ((hSlab θ hθ).symm ▸ hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ p hp
    exact (((hJoint θ.val θ.property p hp.1).1).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro θ i k p hp
    exact (((hJoint θ.val θ.property p hp.1).2 i k).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro js
    exact parameterDerivativeOn_jet4_of_contDiffAt
      (fun q hq => (hJoint q.1 hq.1 q.2 (hDates _ hq.2)).1) js
  · intro js i k
    exact parameterDerivativeOn_jet4_of_contDiffAt
      (fun q hq => (hJoint q.1 hq.1 q.2 (hDates _ hq.2)).2 i k) js

end QG.Scalar.Measurements.Stations
