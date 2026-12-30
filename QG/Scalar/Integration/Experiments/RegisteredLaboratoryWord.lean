import QG.Scalar.Integration.Experiments.RegisteredLaboratoryHead
import QG.Scalar.Integration.Experiments.RegisteredLaboratoryOrders
import QG.Scalar.Integration.Experiments.RegisteredLaboratoryReadings
import QG.Scalar.Integration.Experiments.RegisteredLaboratoryTail
import QG.Scalar.Laboratory.NewtonBindingBounds
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordFrame
import QG.Scalar.Measurements.Laboratory.BindingFixed
import QG.Scalar.Measurements.Laboratory.BindingJointGrowth
import QG.Scalar.Measurements.Laboratory.FittedPlan
import QG.Scalar.Measurements.Laboratory.MotionNewton

/-! Common continuation of the Newton word through the measured
laboratory of Volume III. Keep the collision, binding table, upper
fit and laboratory exchange available for the scattering comparison. -/

noncomputable section

open Filter Set
open scoped NNReal

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering QG.Scalar.Measurements.Laboratory
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- The field with the laboratory exchange and the private binding,
before mounting the three clock factors. The upper frame includes
both nontrivial maps along with the extra requested tests. -/
def BindingLaboratory {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily n}
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
    (Q : FactorMap (elementaryBoundary c))
    {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    {N : ℕ} (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (massFloor Khead e : ℝ) : Prop :=
  ∃ (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
    (bins : ∀ j, lab.start ≤ j → Bins S.mesh j),
  ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (extra i)) →
  ∃ U : Canonical.UpperClock.Data S.design
    (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
  ∃ (hU : U.fit = S.fit) (F : FactorFamily (elementaryBoundary c)),
    F.particle = cal.particle ∧ F.radial = RadialRegistration.factor S.core (S.bounds U hU) ∧
    F.regular = Z.regular Q ∧ F.binding = QG.Scalar.Binding.PrivateBinding.bind T ∧
    F.placement.map = (lab.factor bins).map ∧
    F.clockRotation.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
    F.occupied.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
    F.emission.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
    FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U massFloor ∧ U.fit.flat = trial.trial.joint ∧
    RegisteredProductOrders F ∧
    RadialRegistration.FieldTail Q F.placement F.binding F.clockRotation F.occupied F.emission ∧
    (∀ X ∈ [F.emission.map, F.occupied.map, F.clockRotation.map.symm, F.binding.map,
      F.placement.map, Q.map], ∀ v, boundedEnergy (base c) e v → X v = v) ∧
  ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := operating S F ps G
    waveConclusion S F p q ps G ∧
    (D.final F p (o .final)).Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
    RegisteredCutOrders (D.stopped F q (o .stopped)) ∧
    LaboratoryBinding T Khead (QG.Scalar.Measurements.Laboratory.registered D F p (o .final)) ∧
    MeasuredLaboratory (QG.Scalar.Measurements.Laboratory.registered D F p (o .final)) lab

set_option backward.isDefEq.respectTransparency false in
/-- Choose the exchanged laboratory and its registered frame on the
physical word before choosing the Newton experiment. -/
theorem eventually_exchanged_laboratory {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    {layer : ℕ} (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high)
    (frozen : UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment))
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a) :
    ∃ e > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
      {K Khead : ℝ} {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 1 ≤ Khead → TableBounds T K Khead →
    ∀ {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (word : PhysicalWord S Y motion s first d d' shell),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    ∃ (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j) (I : FactorMap (elementaryBoundary c)),
      I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
      let V := I.trans (lab.factor bins)
      let bind := QG.Scalar.Binding.PrivateBinding.bind T
      V.map = (lab.factor bins).map ∧
      RadialRegistration.FieldTail Q V bind I I I ∧
      (∀ X ∈ [I.map, I.map, I.map.symm, bind.map, V.map, Q.map],
        ∀ v, boundedEnergy (base c) e v → X v = v) ∧
      NewtonPlacementBounds c ((((I.map.trans I.map).trans I.map.symm).trans bind.map).trans V.map)
        (Barriers.threshold c (D.e.bound * D.e.small)) ∧
    ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ))
      (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
      (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (extra i)) →
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend bind I I I
    FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U massFloor ∧ RegisteredProductOrders F ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let o := operating S F ps G .final
      let r := QG.Scalar.Measurements.Laboratory.registered D F p o
      LaboratoryBinding T Khead r ∧ lab.Installed r := by
  let J₀ := Barriers.threshold c (D.e.bound * D.e.small)
  have hJ : 0 < J₀ := Barriers.threshold_pos c _
  obtain ⟨e, he, tails⟩ := eventually_laboratory_tail c hJ
    (half_pos (half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))))
  refine ⟨e, he, ?_⟩
  filter_upwards [tails, newton_binding_bounds c hJ.le, eventually_binding_fixed c, Z.outer_strips]
    with N applyTail bounds fixed regular
  intro τ sched K Khead T hKhead table motion s first d d' shell word Q
  obtain ⟨I, hI, tail⟩ := newton_binding_tail word T
  have joint : JointOrders (base c).F I.map := by
    have cancel : Q.map.trans Q.map.symm = I.map := Q.map.self_trans_symm.trans hI.symm
    rw [← cancel]
    exact word.joint.compose word.joint.inverse
  obtain ⟨P₁, P₂, lab, bins, square, plan⟩ := fitted_plan collision S hm hh hl hStart frozen
    Z Q I word.joint joint (Real.sqrt (J₀/2)) (Real.sqrt_nonneg _)
  let V := I.trans (lab.factor bins)
  let bind := QG.Scalar.Binding.PrivateBinding.bind T
  have late : ((I.map.trans I.map).trans I.map.symm).trans bind.map = bind.map := by
    rw [hI]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have old : (((I.map.trans I.map).trans I.map.symm).trans bind.map).trans I.map = bind.map := by
    rw [late, hI]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have before : NewtonPlacementBounds c bind.map J₀ := bounds T
  rw [← old] at before
  have placement := lab.motion_newton bins hJ.le before square
  obtain ⟨transport, fixes⟩ := applyTail T Q I hI tail
    (fun v hv => (word.bands.low v hv).1) lab bins
  have placed : V.map = (lab.factor bins).map :=
    LinearIsometryEquiv.ext fun v => congrArg (lab.factor bins).map (DFunLike.congr_fun hI v)
  refine ⟨P₁, P₂, lab, bins, I, hI, placed, transport, fixes, placement, ?_⟩
  intro σ ℓ hℓ cal budget extra pieces stockSize length compact
  obtain ⟨U, hU, _, _, _, _, _, _, frame⟩ := newton_word_frame S cal (Z.regular Q) V bind I I I
    budget extra pieces stockSize length compact hm hh layer hl hStart
  let W := RadialRegistration.factor S.core (S.bounds U hU)
  let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend bind I I I
  have product := laboratory_product_orders T F rfl hI hI hI cal.powers
    (S.bounds U hU).graphs.2.2 (Z.numberGraphs Q word.joint)
    (joint.compose (lab.motion_swap bins).growth.2.2)
  refine ⟨U, hU, frame, product, ?_⟩
  intro m k ps G p o r
  have orders := (newton_placement_orders D S word (S.bounds U hU) F rfl rfl placement p o).1
  have growth := binding_joint_growth T
  rw [← show finalLateMap F = (QG.Scalar.Binding.PrivateBinding.bind T).map from late] at growth
  have leave : ∀ᶠ j in atTop, ∀ v, I.map (lab.cut j v) = lab.cut j v :=
    .of_forall fun j v => DFunLike.congr_fun hI (lab.cut j v)
  have installed : lab.Installed r :=
    ⟨orders, plan U hU lab r (lab.motion bins) (lab.motion_swap bins) rfl rfl
      growth.1 growth.2,
      lab.motion_fit bins r I.map ((Z.regular Q).map.trans W.map) rfl rfl leave
        (selected_cells S (S.bounds U hU) Z Q word.bands),
      fixed T lab r rfl hI hI hI⟩
  have hV : RegisteredHead.OnStrips (base c) N V.map := by
    rw [placed]
    exact lab.motion_strips bins N
  have hBind := laboratory_binding T D hKhead table S cal (S.bounds U hU) F rfl rfl rfl
    (fun v => by
      have fix : I.map (T.fixed.fixed v) = T.fixed.fixed v := DFunLike.congr_fun hI _
      exact ⟨fix, fix, fix⟩)
    hV (regular Q word.bands) m k ps G
  exact ⟨hBind, installed⟩

set_option backward.isDefEq.respectTransparency false in
/-- The local laboratory before the occupied clock is mounted.
Choose the interval and the marked floor before the physical word.
All upper frame tests see the actual laboratory and the binding. -/
theorem eventually_binding_laboratory {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    (h₀ : A.adjust = 0)
    (prices : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    {layer : ℕ} (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high)
    (frozen : UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment))
    (action : FittedFieldAction S.fit)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a) :
    ∃ e > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
      {K Khead : ℝ} {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 1 ≤ Khead → TableBounds T K Khead →
    ∀ {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (word : PhysicalWord S Y motion s first d d' shell),
      NewtonReadingsOnWord D trial word → ∀ {a : ℝ}, a ≤ e →
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    BindingLaboratory D S trial Z Q T massFloor Khead a := by
  obtain ⟨e, he, exchange⟩ :=
    eventually_exchanged_laboratory D collision S hm hh hl hStart frozen Y
  refine ⟨e, he, exchange.mono ?_⟩
  intro N applyExchange τ sched K Khead T hKhead table motion s first d d' shell word paid a ha Q
  obtain ⟨P₁, P₂, lab, bins, I, hI, placed, transport, fixes, placement, frame⟩ :=
    applyExchange hKhead table word
  let V := I.trans (lab.factor bins)
  let bind := QG.Scalar.Binding.PrivateBinding.bind T
  refine ⟨P₁, P₂, lab, bins, ?_⟩
  intro σ ℓ hℓ cal budget extra pieces stockSize length compact
  obtain ⟨U, hU, tests, product, every⟩ := frame cal budget extra pieces stockSize length compact
  let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend bind I I I
  have flat : U.fit.flat = trial.trial.joint := by rw [hU, trial.resolution]
  refine ⟨U, hU, F, rfl, rfl, rfl, rfl, placed, hI, hI, hI, tests, flat, product,
    transport, fun X hX v hv => fixes X hX v (boundedEnergy_mono ha hv), ?_⟩
  intro m k ps G p q o
  obtain ⟨waves, chart, newton⟩ := newton_register_word D trial word paid cal hU F rfl rfl rfl
    transport.low placement p q ps G
  obtain ⟨hBind, installed⟩ := every m k ps G
  exact ⟨waves, chart, laboratory_stopped_orders D F hI hI p q (o .final) (o .stopped)
    newton.orders, hBind, laboratory_readings D collision S h₀ prices cal hU action Z Q V
    bind I I I m k ps G lab transport he fixes newton installed⟩

end QG.Scalar.Integration.Marked
