import QG.Scalar.Measurements.Stations.Recovery.StationTerminalLab
import QG.Scalar.Fields.Flight.Instruments.FlightDataRun

/-! Passage from the physical laboratories to the common interaction picture. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs split_commute)
open QG.Scalar.Fields (flightDataRun)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {w : Field x} {Y : Hilbert}

/-- Restore both waits after the lifted data evolution. -/
theorem stationTerminalData (w : Field x) (z : Label) (lab : Apparatus x)
    {I V : Hilbert} (J : Split lab.H I Y) (R : Split x.H V Y)
    (hField : ∀ X, R.left.pull X = J.left.pull (lab.split.left.pull X))
    (L a t : ℝ) (U : ℝ → Unitary lab.H lab.H) :
    let E := fun s => stationPrefixIdleLift R ((entrance w z L).trans (x.wait (L*s)))
    let B := J.left.pull (unitaryOp (stationCopyBattery lab L a t))
    let A := flightDataRun w z lab J L a U t
    ∀ v, J.left.pull (unitaryOp (U (L*t))) (unitaryOp (E a) v) =
      unitaryOp (E t) (B (unitaryOp A v)) := by
  intro E B A v
  let G (s : ℝ) := stationPrefixIdleLift lab.split ((entrance w z L).trans (x.wait (L*s)))
  let F := stationCopyBattery lab L a t
  let H := ((G a).trans (U (L*t))).trans (F.trans (G t)).symm
  have hE (s) : unitaryOp (E s) = J.left.pull (unitaryOp (G s)) := by
    rw [stationPrefixIdleLift_op, stationPrefixIdleLift_op, hField]
  have hA : unitaryOp A = J.left.pull (unitaryOp H) := stationPrefixIdleLift_op J H
  have hLab : unitaryOp (U (L*t)) * unitaryOp (G a) =
      unitaryOp (G t) * (unitaryOp F * unitaryOp H) := by
    apply ContinuousLinearMap.ext
    intro u
    exact ((F.trans (G t)).apply_symm_apply (U (L*t) (G a u))).symm
  change (J.left.pull (unitaryOp (U (L*t))) * unitaryOp (E a)) v =
    (unitaryOp (E t) * (J.left.pull (unitaryOp F) * unitaryOp A)) v
  rw [hA, hE, hE, stationLeft_mul, stationLeft_mul, stationLeft_mul, hLab]

private theorem terminal_commute {A B : Op Y} (h : Commute A B) (v : Y.E) :
    A (B v) = B (A v) := DFunLike.congr_fun h.eq v

private theorem terminal_erase (U : Unitary Y Y) {B : Op Y}
    (h : Commute B (unitaryOp U)) (v z : Y.E) :
    ⟪unitaryOp U v, B (unitaryOp U z)⟫_ℂ = ⟪v, B z⟫_ℂ := by
  rw [terminal_commute h]
  exact U.inner_map_map _ _

private theorem terminal_battery (lab : Apparatus x) (L a t : ℝ) (B : Op lab.equipment) :
    lab.split.right.pull (pullOp (Oscillator.waitUnitary c.hbar lab.A (L*(t-a))) B) =
      pullOp (stationCopyBattery lab L a t) (lab.split.right.pull B) := by
  let F := Oscillator.waitUnitary c.hbar lab.A (L*(t-a))
  let G := stationCopyBattery lab L a t
  have hG : unitaryOp G = lab.split.right.pull (unitaryOp F) := stationCopyBattery_op ..
  have hInv : unitaryOp G.symm = lab.split.right.pull (unitaryOp F.symm) := by
    rw [← show (unitaryOp G).adjoint = unitaryOp G.symm from G.adjoint_eq_symm,
      ← show (unitaryOp F).adjoint = unitaryOp F.symm from F.adjoint_eq_symm, hG, pullAdjoint]
  change lab.split.right.pull (unitaryOp F.symm * B * unitaryOp F) =
    unitaryOp G.symm * lab.split.right.pull B * unitaryOp G
  rw [hInv, hG]
  exact ((congrArg (fun X => X * lab.split.right.pull (unitaryOp F))
    (stationLeft_mul (swapLegs lab.split) _ _)).trans
    (stationLeft_mul (swapLegs lab.split) _ _)).symm

variable {S : History → Tangent} {e : Canonical.Background x} {b : ℝ} {χ : Test}
  {H : Harmonics} {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {θ : P.box} {T : PilotPlan w P N L C}

/-- The same three-stage word as in the uniform physical column estimate. -/
def stationTerminalBranch (D : Reader w S A T) (W : Writer w S P A E θ L C)
    {V I₀ I₁ : Hilbert} (R : Split x.H V Y)
    (J₀ : Split W.lab.H I₀ Y) (J₁ : Split D.lab.H I₁ Y) (M : Mask) (r : ↥T.records) : Op Y :=
  let z := P.z θ.val
  let F := fun s => stationPrefixIdleLift R ((entrance w z L).trans (x.wait (L*s)))
  let write := flightDataRun w z W.lab J₀ L 0 W.U (3*W.σ)
  let read := flightDataRun w z D.lab J₁ L T.finish (D.U M r.val) P.time
  unitaryOp read * unitaryOp (F T.finish).symm * R.left.pull (T.outcome r.val) *
    unitaryOp (F T.ready) * unitaryOp write

/-- Only the reader's terminal equipment wait survives the field and
writer traces. Every message uses the same chronology and recorded outcome. -/
theorem stationTerminalFlight (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (hStart : W.start = isometry W.encoded ∘ (partialExpectation (swapLegs W.lab.split) W.field).pull)
    (u : D.lab.equipment.E) (hu : ‖u‖ = 1) (hStock : ∀ X, D.stock.read X = ev u X)
    {K I V I₀ I₁ : Hilbert} (X : Split W.lab.equipment D.lab.equipment K)
    (U : Split K I V) (R : Split x.H V Y)
    (J₀ : Split W.lab.H I₀ Y) (J₁ : Split D.lab.H I₁ Y)
    (hField₀ : ∀ B, R.left.pull B = J₀.left.pull (W.lab.split.left.pull B))
    (hField₁ : ∀ B, R.left.pull B = J₁.left.pull (D.lab.split.left.pull B))
    (hEquip₀ : ∀ B, R.right.pull (U.left.pull (X.left.pull B)) =
      J₀.left.pull (W.lab.split.right.pull B))
    (hEquip₁ : ∀ B, R.right.pull (U.left.pull (X.right.pull B)) =
      J₁.left.pull (D.lab.split.right.pull B))
    (y : I.E) (hy : ‖y‖ = 1) (M : Mask) :
    let enter := fun a => R.pair x.o (U.pair (X.pair (W.encoded a) u) y)
    let column := fun r a => stationTerminalBranch D W R J₀ J₁ M r (enter a)
    let wait := Oscillator.waitUnitary c.hbar D.lab.A (L*(P.time-T.finish))
    ∀ B a b, ⟪a,Canonical.Stations.received D W M B b⟫_ℂ =
      ∑ r, ⟪column r a, R.right.pull (U.left.pull (X.right.pull
        (pullOp wait (D.blockRead B r)))) (column r b)⟫_ℂ := by
  intro enter column wait B a b
  rw [stationTerminalLab D W hStart u hu hStock X U R J₀ J₁ hField₀ hField₁ hEquip₀ hEquip₁ y hy M]
  apply Finset.sum_congr rfl
  intro r _
  let z := P.z θ.val
  let F := fun s => stationPrefixIdleLift R ((entrance w z L).trans (x.wait (L*s)))
  let s := 3*W.σ
  let write := J₀.left.pull (unitaryOp (W.U (3*L*W.σ)))
  let read := J₁.left.pull (unitaryOp (D.U M r.val (L*P.time)))
  let flight := R.left.pull (unitaryOp (x.wait (L*(T.ready-s))))
  let pulse := R.left.pull (T.outcome r.val)
  let start := fun v => R.pair (entrance w z L x.o) (U.pair (X.pair (W.encoded v) u) y)
  let reached := fun v => read (pulse (flight (write (start v))))
  let W₀ := flightDataRun w z W.lab J₀ L 0 W.U s
  let D₀ := flightDataRun w z D.lab J₁ L T.finish (D.U M r.val) P.time
  let A₀ := stationPrefixIdleLift J₀ (stationCopyBattery W.lab L 0 s)
  let A₁ := J₁.left.pull (unitaryOp (stationCopyBattery D.lab L T.finish P.time))
  let stock := fun Z => R.right.pull (U.left.pull (X.right.pull Z))
  have hA₀ : unitaryOp A₀ = R.right.pull (U.left.pull (X.left.pull
      (unitaryOp (Oscillator.waitUnitary c.hbar W.lab.A (L*(s-0)))))) := by
    rw [stationPrefixIdleLift_op, stationCopyBattery_op, hEquip₀]
  have hField (Z : Op x.H) : Commute (R.left.pull Z) (unitaryOp A₀) := by
    rw [hA₀]
    exact split_commute R _ _
  have hStock₀ (Z : Op D.lab.equipment) : Commute (unitaryOp A₀) (stock Z) := by
    rw [hA₀]
    exact stationPrefixIdle_commute (swapLegs R)
      (stationPrefixIdle_commute U (split_commute X _ Z))
  have hRead : Commute read (unitaryOp A₀) := by
    apply stationTerminalLab_commute x.o (Cutoffs.vacuumNorm x.D) D.lab.split J₁
    · intro Z
      rw [← hField₁]
      exact (hField Z).symm
    · intro Z
      rw [← hEquip₁]
      exact hStock₀ Z
  have hStart₀ (v) : start v = unitaryOp (F 0) (enter v) := by
    dsimp only [start,enter]
    rw [stationPrefixIdleLift_op, R.first]
    have hZero (v : x.H.E) : x.wait 0 v = v := by
      rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
    change _ = R.pair (x.wait (L*0) (entrance w z L x.o)) _
    rw [mul_zero, hZero]
  have hWritten (v) : write (start v) = unitaryOp A₀ (unitaryOp (F s) (unitaryOp W₀ (enter v))) := by
    have hComm : Commute (unitaryOp (F s)) (unitaryOp A₀) := by
      rw [stationPrefixIdleLift_op R]
      exact hField _
    unfold write
    rw [hStart₀, show 3*L*W.σ = L*s by dsimp only [s]; ring,
      stationTerminalData w z W.lab J₀ R hField₀ L 0 s W.U, ← stationPrefixIdleLift_op J₀]
    exact terminal_commute hComm _
  have hFlight : flight * unitaryOp (F s) = unitaryOp (F T.ready) := by
    dsimp only [flight,F]
    rw [stationPrefixIdleLift_op, stationPrefixIdleLift_op, stationLeft_mul]
    apply congrArg R.left.pull
    apply ContinuousLinearMap.ext
    intro v
    change x.D.S.act (.wait (L*(T.ready-s))) (x.D.S.act (.wait (L*s)) (entrance w z L v)) =
      x.D.S.act (.wait (L*T.ready)) (entrance w z L v)
    rw [x.D.S.wait_add, mul_sub, sub_add_cancel]
  have hRead₀ (v) : read v = unitaryOp (F P.time) (A₁ (unitaryOp D₀ ((F T.finish).symm v))) := by
    have h := stationTerminalData w z D.lab J₁ R hField₁ L T.finish P.time (D.U M r.val)
      ((F T.finish).symm v)
    change read (F T.finish ((F T.finish).symm v)) = _ at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  have hReached (v) :
      reached v = unitaryOp A₀ (unitaryOp (F P.time) (A₁ (column r v))) := by
    unfold reached
    rw [hWritten, terminal_commute (show Commute flight (unitaryOp A₀) from hField _),
      terminal_commute (show Commute pulse (unitaryOp A₀) from hField _), terminal_commute hRead]
    have hFlight' (u) : flight (unitaryOp (F s) u) = unitaryOp (F T.ready) u :=
      DFunLike.congr_fun hFlight u
    rw [hFlight', hRead₀]
    rfl
  let Z := D.blockRead B r
  have hFinal : Commute (stock Z) (unitaryOp (F P.time)) := by
    rw [stationPrefixIdleLift_op]
    exact (split_commute R _ _).symm
  change ⟪reached a,stock Z (reached b)⟫_ℂ = ⟪column r a,stock (pullOp wait Z) (column r b)⟫_ℂ
  rw [hReached, hReached, terminal_erase A₀ (hStock₀ Z).symm, terminal_erase _ hFinal]
  dsimp only [stock, wait]
  rw [hEquip₁, hEquip₁, terminal_battery, stationTerminalLab_rotationEntry]

end QG.Scalar.Measurements.Stations
