import QG.Scalar.Integration.Shapes.RegisteredShapeRaw
import QG.Scalar.Integration.Emission.RegisteredParityData
import QG.Scalar.Integration.ClockLines.RegisteredLineActive

/-! The raw grid and the signed stationary table use the same numerical
schedule and the same shape family on the installed live keys. -/

noncomputable section

open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (FixedStageEarlyContacts SignedTail StageDesign)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

universe u

variable {c : Constants} {x y : Realized c} {w : Field y} {f : Factors y}
    {J : ℝ} {H : Barrier} {B : Canonical.BH.System w f J H} {N : ℕ}
    {σ : Schedule} {P : LineFlights x σ} (R : Family P.active 1 N)
    (hN : N = σ.floor) (same : σ = B.clock.s) (price : P.stopped = Canonical.BH.IdleLaw.stopped B)
    (design : ℕ → StageDesign) (stage : ℕ → ℕ) (count : ℕ → ℝ)
    (L : ∀ t : P.Live, QG.Scalar.Microscopic.LivePartnerLayout σ t.val) (τ C₀ : ℝ)

private theorem mesh_transport {t : ScalarModel.BH.IdleLaw.Setting}
    (same : σ = B.clock.s) (d : QG.Scalar.Microscopic.LivePartnerLayout σ t) (first : ℕ)
    (stage : ℕ → ℕ) (D₀ : StageDesign) (D : ℕ → StageDesign) :
    contactMesh first stage D₀ D d = contactMesh first stage D₀ D
      (same ▸ d : QG.Scalar.Microscopic.LivePartnerLayout B.clock.s t) := by
  subst σ
  rfl

local notation "rawFloor" => fun t => hN.le.trans (P.floor t)
local notation "rawMesh" => fun t => contactMesh N stage (design 0) design (L t)
local notation "rawWidth" => contactWidth N stage (design 0) design count

/-- Match the original raw bank to the selected mesh, prices and opening
at every live key. The chart, packed bins and full shapes use copy zero
of the same preselected grid on both sides. -/
theorem raw_keys
    (cost : ∀ t : P.Live, rawWidth t.val.1 ≤ r t.val.1 ^ (1/10 : ℝ))
    (small : τ ≤ 1/2048)
    (entry : ∀ t : P.Live, mass t.val (initialIndex (rawMesh t) P.stopped) ≤ 2 * t.val.2.1)
    {A q : ℝ} {gap δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
    (S : SignedTail.{u} B A q gap δ hmesh ready)
    (hDesign : S.design = design) (hFloor : S.tail.floor = N) (hStage : S.tail.stage = stage)
    (W : ∀ k, StageFilling B QG.Scalar.Binding.radiusCalibration τ k) (hCount : ∀ k, (W k).count = count k)
    (contacts : FixedStageEarlyContacts S 0 (design 0)) :
    let D := R.raw 0 rawFloor rawMesh τ rawWidth cost C₀ small entry
    let eq := P.active_eq same price
    let e (t : P.Live) : Canonical.BH.IdleLaw.Live B :=
      ⟨t.val, (congrFun eq t.val) ▸ t.property⟩
    let charts := R.onSystem eq
    let hf : charts.floor ≤ B.clock.s.floor := hN.le.trans_eq (congrArg Schedule.floor same)
    let T := (S.family contacts.defaults charts 0 hf).table
    (∀ t, D.mesh t = contactMesh S.tail.floor S.tail.stage (design 0) S.design (L t)) ∧
    (∀ t, D.initial t = initialIndex (D.mesh t) P.stopped) ∧
    (∀ t, D.τ t = τ) ∧
    (∀ t, D.C t = contactWidth S.tail.floor S.tail.stage (design 0) S.design
      (fun k => (W k).count) (D.s t).1) ∧
    (∀ t, HEq (D.chart t) (T.atKey (e t)).polygonChart) ∧
    (∀ t, HEq (D.packed t) (T.atKey (e t)).packed) ∧
    (∀ t, HEq (D.shapes t) (T.atKey (e t)).polygonShapes) ∧
    (∀ t, D.mesh t = (T.atKey (e t)).d) ∧
    (∀ t, D.initial t = (T.atKey (e t)).initial) := by
  intro D eq e charts hf T
  have mesh_eq (t : P.Live) :
      D.mesh t = contactMesh S.tail.floor S.tail.stage (design 0) S.design (L t) := by
    rw [hFloor, hStage, hDesign]
    rfl
  have width_eq (t : P.Live) :
      D.C t = contactWidth S.tail.floor S.tail.stage (design 0) S.design
        (fun k => (W k).count) (D.s t).1 := by
    rw [hFloor, hStage, hDesign, funext hCount]
    rfl
  have opening_mesh (t : P.Live) : D.mesh t = (T.atKey (e t)).d :=
    (mesh_eq t).trans ((mesh_transport same (L t) _ _ _ _).trans
      (contactMesh_eq charts 0 hf contacts (e t) (same ▸ L t)))
  have opening_shapes (t : P.Live) :
      HEq (D.chart t) (T.atKey (e t)).polygonChart ∧
      HEq (D.packed t) (T.atKey (e t)).packed ∧
      HEq (D.shapes t) (T.atKey (e t)).polygonShapes := by
    let key := late charts hf (e t)
    change HEq (R.chart 0 rawFloor t) (charts.chart frameHaar_uniform 0 key) ∧
      HEq (R.packed 0 rawFloor t) (charts.packed 0 key) ∧
      HEq (R.shapes 0 rawFloor t) (charts.shapes frameHaar_uniform 0 key)
    exact R.installed_key (sys := B) 0 rawFloor t eq key rfl
  refine ⟨mesh_eq, fun _ => rfl, fun _ => rfl, width_eq, fun t => (opening_shapes t).1,
    fun t => (opening_shapes t).2.1, fun t => (opening_shapes t).2.2, opening_mesh, ?_⟩
  intro t
  change initialIndex (D.mesh t) P.stopped = (T.atKey (e t)).initial
  rw [opening_mesh t, price]
  exact (T.atKey (e t)).starting.symm

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family
