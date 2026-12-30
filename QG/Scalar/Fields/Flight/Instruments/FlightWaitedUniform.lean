import QG.Scalar.Fields.Flight.Instruments.FlightWaitedMatrix

/-! Uniform comparison on the actual waited cuts of a switch window. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null Witness Recognition Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Both insertions use the full physical clock. The same threshold
serves every contraction, offset date, setting, and permitted column. -/
theorem flight_waited_uniform {c : Constants} {x : Realized c} (w : Field x)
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
    {V W : Set Y.E} (hV : IsCompact V) (hW : IsCompact W) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ A : Op (lab l i).H,
      StationMatrixOn (lab l i).split (G l i 0) (pullOp (R l i).identify A) →
      ‖A‖ ≤ 1 → ∀ a : ℝ, ∀ v ∈ V,
        let X := stationWaitedCut (P l i) (R l i) A l a (s l i)
        let U := stationPrefixIdleLift (lab l i).split
          ((entrance w (z l i) l).trans (x.wait (l*s l i)))
        let Y₀ := (P l i).left.pull
          (pullOp (stationCopyBattery (lab l i) l a (s l i)) (pullOp U A))
        (X v ∈ W → ‖Y₀ v - X v‖ ≤ ε) ∧
        ((X^2) v ∈ W → ‖(Y₀^2) v - (X^2) v‖ ≤ ε) := by
  intro ε hε
  filter_upwards [flight_physical_matrix w Q lab T I G R z s P hQ hr hg hD hd hmem hw hV hW
    1 ε hε] with l hl i A ha hn a v hv
  obtain ⟨h₁,h₂⟩ := flight_waited_matrix (P l i) (R l i) A ha hn (z l i) l a (s l i)
  have hu := hl i _ h₁.1 h₁.2.1 v hv
  have hs := hl i _ h₂.1 h₂.2.1 v hv
  dsimp only at hu hs
  rw [h₁.2.2.1,h₁.2.2.2] at hu
  rw [h₂.2.2.1,h₂.2.2.2] at hs
  exact ⟨hu,hs⟩

end QG.Scalar.Fields
