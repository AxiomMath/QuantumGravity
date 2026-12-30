import QG.Scalar.Fields.Flight.Instruments.FlightUniformMatrix
import QG.Scalar.Fields.Flight.Instruments.FlightUniformIdle
import QG.Scalar.Fields.Flight.Instruments.FlightLabLift

/-! Uniform transfer of physical insertions on the common field,
equipment and idle of the station construction. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null Witness Recognition Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Uniform first-return tests imply the bounded insertion test of `sp:III:drives`, on any
compact input and ordinary image. The laboratories and unused equipment may vary on the
common split. -/
theorem flight_physical_matrix {c : Constants} {x : Realized c} (w : Field x)
    {K Y : Hilbert} (Q : Split x.H K Y)
    {α : ℝ → Type*} (lab : ∀ l, α l → Apparatus x)
    {ι : Type} [Fintype ι] (T : ∀ l, α l → OscFrame w ι) (I : Finset ι)
    (G : ∀ l, α l → ℝ → AxisIndex ↥I → Amp)
    (R : ∀ l i, Return (lab l i) (T l i) I (G l i))
    (z : ∀ l, α l → Label) (s : ∀ l, α l → ℝ)
    {H : ∀ l, α l → Hilbert} (P : ∀ l i, Split (lab l i).H (H l i) Y)
    (hQ : ∀ l i X, Q.left.pull X = (P l i).left.pull ((lab l i).split.left.pull X))
    (hr : ∀ l i, ∃ u : (lab l i).equipment.E, ‖u‖ = 1)
    (hg : ∀ l i, Shift (fun j => G l i 0 (j,false)) (fun j => G l i 0 (j,true)))
    {D : Set Amp} (hD : IsCompact (ampLp '' D))
    (hd : ∀ f ∈ D, Amplitude f) (hmem : ∀ l i j, G l i 0 j ∈ D)
    (hw : ∀ j : AxisIndex ↥I, ∀ (t : ℝ) v, ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
      let f := axis (T l i) (j.1.val,j.2)
      ‖(QG.Scalar.Laboratory.faceFlight w (z l i) l (s l i)).pull (unitaryOp (w.W (t • f))) v -
        x.F.D (t • G l i 0 j) v‖ ≤ ε)
    {V W : Set Y.E} (hV : IsCompact V) (hW : IsCompact W) (B : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ A : Op (lab l i).H,
      StationMatrixOn (lab l i).split (G l i 0) (pullOp (R l i).identify A) →
      ‖A‖ ≤ B → ∀ v ∈ V,
        let X := (P l i).left.pull (pullOp (R l i).identify A)
        let U := stationPrefixIdleLift (lab l i).split
          ((entrance w (z l i) l).trans (x.wait (l*s l i)))
        X v ∈ W → ‖(P l i).left.pull (pullOp U A) v - X v‖ ≤ ε := by
  choose u hu using hr
  let F := fun l i => stationPrefixIdleLift (lab l i).split
    ((entrance w (z l i) l).trans (x.wait (l*s l i)))
  let U := fun l i => stationPrefixIdleLift (P l i) ((F l i).trans (R l i).identify.symm)
  have h (l : ℝ) (i : α l) := flight_lab_lift (R l i) (z l i) l (s l i)
    (P l i) Q (hQ l i) (u l i) (hu l i)
  have hLines (j : AxisIndex ↥I) (t : ℝ) (v : Y.E) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ l in atTop, ∀ i : α l,
        let X := Q.left.pull (unitaryOp (x.F.D (t • G l i 0 j)))
        ‖pullOp (U l i) X v - X v‖ ≤ ε := by
    let A := fun l i => (QG.Scalar.Laboratory.faceFlight w (z l i) l (s l i)).pull
      (unitaryOp (w.W (t • axis (T l i) (j.1.val,j.2))))
    let X := fun l i => unitaryOp (x.F.D (t • G l i 0 j))
    have hb (l : ℝ) (i : α l) : ‖A l i - X l i‖ ≤ 2 := by
      have hA : ‖A l i‖ ≤ 1 :=
        (pullNorm (QG.Scalar.Laboratory.faceFlight w (z l i) l (s l i)).toOperation _).trans (stationUnitaryNorm _)
      exact (norm_sub_le _ _).trans ((add_le_add hA (stationUnitaryNorm _)).trans (by norm_num))
    filter_upwards [flight_uniform_idle Q A X hb (hw j t) v ε hε] with l hl i
    dsimp only
    rw [(h l i).2.1 j t]
    exact hl i
  intro ε hε
  have hAll := flight_uniform_matrix Q (fun l i => G l i 0) hg hD hd hmem U
    (fun l i => (h l i).1) hLines hV hW B ε hε
  filter_upwards [hAll] with l hl i A ha hb v hv
  intro X V' hw'
  have hX : ‖X‖ ≤ B := (pullNorm (P l i).left.toOperation _).trans
    ((stationPullNorm _ _).trans hb)
  have ht := hl i X (ha.idle _ Q (hQ l i)) hX v hv hw'
  rwa [show pullOp (U l i) X = (P l i).left.pull (pullOp V' A) from (h l i).2.2 A] at ht

end QG.Scalar.Fields
