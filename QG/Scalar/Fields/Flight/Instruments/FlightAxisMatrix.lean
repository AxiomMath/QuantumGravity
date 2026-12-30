import QG.Scalar.Fields.Flight.Instruments.FlightLabLift
import QG.Scalar.Fields.Flight.Instruments.FlightPilotLines
import QG.Scalar.Fields.Flight.Instruments.FlightUniformIdle
import QG.Scalar.Fields.Flight.Instruments.FlightUniformMatrix

/-! Uniform matrix transfer for the literal physical and returned tensor axes. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Witness Recognition Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private structure AxisMatrixSetting {c : Constants} {x : Realized c}
    (w : Field x) (S : History → Tangent) (z : Param → Label) (marks : Set Param)
    (τ : ℝ) (K : Set Amp) (n : ℕ) (l : ℝ) where
  mark : marks
  date : Icc (-τ) τ
  axis : AxisIndex (Fin n) → Amp
  valid : ∀ j, axis j ∈ K ∧ TensorOnly (axis j)
  shift : Shift (fun j => (S [(z mark.val,date.val)]).inverse (axis (j,false)))
    (fun j => (S [(z mark.val,date.val)]).inverse (axis (j,true)))
  returnUnitary : Unitary x.H x.H
  intertwines : ∀ j (t : ℝ) v,
    w.W (t • dilate l (axis j)) (returnUnitary v) =
      returnUnitary (x.F.D (t • (S [(z mark.val,date.val)]).inverse (axis j)) v)

theorem flight_axis_matrix {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}
    (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    {I Y : Hilbert} (Q : Split x.H I Y) (n : ℕ)
    {V W : Set Y.E} (hV : IsCompact V) (hW : IsCompact W) (M : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ θ ∈ Metric.closedBall p B.r, ∀ s ∈ Icc (-τ) τ,
      ∀ f : AxisIndex (Fin n) → Amp, (∀ j, f j ∈ K ∧ TensorOnly (f j)) →
      let g := fun j => (S [(B.z θ,s)]).inverse (f j)
      Shift (fun j => g (j,false)) (fun j => g (j,true)) →
      ∀ R : Unitary x.H x.H, (∀ j (t : ℝ) v, w.W (t • dilate l (f j)) (R v) =
        R (x.F.D (t • g j) v)) →
      ∀ A : Op x.H, StationMatrixOn Q g (Q.left.pull (pullOp R A)) → ‖A‖ ≤ M → ∀ v ∈ V,
        let U := (entrance w (B.z θ) l).trans (x.wait (l*s))
        let X := Q.left.pull (pullOp R A)
        X v ∈ W → ‖Q.left.pull (pullOp U A) v - X v‖ ≤ ε := by
  let α := AxisMatrixSetting w S B.z (Metric.closedBall p B.r) τ K n
  let g (l : ℝ) (i : α l) (j : AxisIndex (Fin n)) :=
    (S [(B.z i.mark.val,i.date.val)]).inverse (i.axis j)
  let U (l : ℝ) (i : α l) := (entrance w (B.z i.mark.val) l).trans (x.wait (l*i.date.val))
  let Z (l : ℝ) (i : α l) := (U l i).trans i.returnUnitary.symm
  let Vlift (l : ℝ) (i : α l) := stationPrefixIdleLift Q (Z l i)
  let dates := ↥(Metric.closedBall p B.r) × ↥(Icc (-τ) τ)
  let D : Set Amp := {a | ∃ (d : dates) (f : Amp), f ∈ K ∧ a = (S [(B.z d.1.val,d.2.val)]).inverse f}
  have hD : IsCompact (ampLp '' D) := h.1
  have hValid : ∀ f ∈ D, Amplitude f := by
    rintro _ ⟨d,f,hf,rfl⟩
    exact mapValid (S [(B.z d.1.val,d.2.val)]).continuous.2 (hv f hf)
  have hMem (l : ℝ) (i : α l) (j : AxisIndex (Fin n)) : g l i j ∈ D :=
    ⟨(i.mark,i.date),i.axis j,(i.valid j).1,rfl⟩
  have hIdle (l : ℝ) (i : α l) (X : Op I) :
      Commute (unitaryOp (Vlift l i)) (Q.right.pull X) := by
    rw [show unitaryOp (Vlift l i) = _ from stationPrefixIdleLift_op Q (Z l i)]
    exact Records.split_commute Q _ X
  have hPull (l : ℝ) (i : α l) (A : Op x.H) :
      pullOp (Vlift l i) (Q.left.pull (pullOp i.returnUnitary A)) =
        Q.left.pull (pullOp (U l i) A) := by
    rw [flight_idle_pull]
    apply congrArg Q.left.pull
    calc
      _ = pullOp (U l i) (pullOp i.returnUnitary.symm (pullOp i.returnUnitary A)) :=
        ContinuousLinearMap.ext fun _ => rfl
      _ = _ := by
        rw [show pullOp i.returnUnitary.symm (pullOp i.returnUnitary A) = A from
          by simpa only [LinearIsometryEquiv.symm_symm] using cancelPull i.returnUnitary.symm A]
  have hAxis (l : ℝ) (i : α l) (j : AxisIndex (Fin n)) (t : ℝ) :
      pullOp i.returnUnitary (unitaryOp (w.W (t • dilate l (i.axis j)))) =
        unitaryOp (x.F.D (t • g l i j)) := by
    apply ContinuousLinearMap.ext
    intro v
    change i.returnUnitary.symm (w.W (t • dilate l (i.axis j)) (i.returnUnitary v)) =
      x.F.D (t • g l i j) v
    rw [i.intertwines, LinearIsometryEquiv.symm_apply_apply]
  have hLine (j : AxisIndex (Fin n)) (t : ℝ) (v : Y.E) : ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
      let A := Q.left.pull (unitaryOp (x.F.D (t • g l i j)))
      ‖pullOp (Vlift l i) A v - A v‖ ≤ ε := by
    let F (l : ℝ) (i : α l) := pullOp (U l i) (unitaryOp (w.W (t • dilate l (i.axis j))))
    let G (l : ℝ) (i : α l) := unitaryOp (x.F.D (t • g l i j))
    have hBound (l : ℝ) (i : α l) : ‖F l i - G l i‖ ≤ 2 := by
      have hF : ‖F l i‖ ≤ 1 := (stationPullNorm _ _).trans (stationUnitaryNorm _)
      have hG : ‖G l i‖ ≤ 1 := stationUnitaryNorm _
      exact (norm_sub_le _ _).trans ((add_le_add hF hG).trans (by norm_num))
    have hStrong (u : x.H.E) : ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ‖F l i u - G l i u‖ ≤ ε := by
      intro ε hε
      filter_upwards [h.tensor hv t (isCompact_singleton (x := u)) ε hε] with l hl i
      have hResult := (hl i.mark.val i.mark.property i.date.val i.date.property
        (i.axis j) (i.valid j).1 (i.valid j).2 u (mem_singleton u)).1
      change ‖(rotation (U l i)).pull (unitaryOp (w.W (t • dilate l (i.axis j)))) u -
        G l i u‖ ≤ ε at hResult
      rw [rotationPull] at hResult
      exact hResult
    intro ε hε
    filter_upwards [flight_uniform_idle Q F G hBound hStrong v ε hε] with l hl i
    have hChange : pullOp (Vlift l i) (Q.left.pull (G l i)) = Q.left.pull (F l i) := by
      rw [show G l i = _ from (hAxis l i j t).symm, hPull]
    change ‖pullOp (Vlift l i) (Q.left.pull (G l i)) v - Q.left.pull (G l i) v‖ ≤ ε
    rw [hChange]
    exact hl i
  intro ε hε
  have hUniform := flight_uniform_matrix Q g (fun _ i => i.shift) hD hValid hMem Vlift
    hIdle hLine hV hW M ε hε
  filter_upwards [hUniform] with l hl θ hθ s hs f hf g₀ hShift R hR A hA hNorm v hv'
  intro U₀ X hImage
  let i : α l := ⟨⟨θ,hθ⟩,⟨s,hs⟩,f,hf,hShift,R,hR⟩
  have hNormX : ‖X‖ ≤ M := (pullNorm Q.left.toOperation _).trans
    ((stationPullNorm _ _).trans hNorm)
  have hEstimate := hl i X hA hNormX v hv' hImage
  rwa [show pullOp (Vlift l i) X = Q.left.pull (pullOp (U l i) A) from hPull l i A] at hEstimate

end QG.Scalar.Fields
