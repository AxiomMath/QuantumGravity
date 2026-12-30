import QG.Scalar.Fields.Flight.Instruments.FlightLines
import QG.Scalar.Fields.Flight.Instruments.FlightReturnedLine
import QG.Scalar.Fields.Flight.Instruments.FlightWaitedUniform
import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

/-! Physical bounded insertions from compact comoving axes on the true prior. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Witness Boson Recognition
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- True time and programmed time are separate. Only the undilated
source labels are constrained to the compact test family. -/
theorem flight_applied_cut {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {D : Set Amp}
    (lines : FlightLines w S B D) (hd : ∀ f ∈ D, Amplitude f)
    {K Y : Hilbert} (Q : Split x.H K Y)
    {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l)
    (θ : ∀ l, α l → ↥(Metric.closedBall p B.r))
    (s u : ∀ l, α l → ℝ) (hs : ∀ l i, s l i ∈ Icc (-τ) τ)
    (lab : ∀ l, α l → Apparatus x)
    {ι : Type} [Fintype ι] (T : ∀ l, α l → OscFrame w ι) (I : Finset ι)
    {H : ∀ l, α l → Hilbert} (P : ∀ l i, Split (lab l i).H (H l i) Y)
    (hQ : ∀ l i X, Q.left.pull X = (P l i).left.pull ((lab l i).split.left.pull X))
    (hr : ∀ l i, ∃ v : (lab l i).equipment.E, ‖v‖ = 1)
    (hLabels : ∀ l i (j : AxisIndex ↥I),
      let f := dilate l⁻¹ (axis (T l i) (j.1.val,j.2))
      f ∈ D ∧ FlightZeroMean f) :
    let z := fun l i => B.z (θ l i).val
    let g := fun l i => returnedGroup w S (z l i) l (u l i) (T l i) I (s l i - u l i)
    ∀ R : ∀ l i, Return (lab l i) (T l i) I (fun _ => g l i),
      ∀ V Z : Set Y.E, IsCompact V → IsCompact Z →
      ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ A : Op (lab l i).H,
        StationMatrixOn (lab l i).split (g l i) (pullOp (R l i).identify A) →
        ‖A‖ ≤ 1 → ∀ a : ℝ, ∀ v ∈ V,
          let X := stationWaitedCut (P l i) (R l i) A l a (s l i)
          let U := stationPrefixIdleLift (lab l i).split
            ((entrance w (z l i) l).trans (x.wait (l*s l i)))
          let Y₀ := (P l i).left.pull
            (pullOp (stationCopyBattery (lab l i) l a (s l i)) (pullOp U A))
          (X v ∈ Z → ‖Y₀ v - X v‖ ≤ ε) ∧
          ((X^2) v ∈ Z → ‖(Y₀^2) v - (X^2) v‖ ≤ ε) := by
  intro z g R V Z hV hZ
  let idx (l : ℝ) (i : α l) := (θ l i,(⟨s l i,hs l i⟩ : ↥(Icc (-τ) τ)))
  have hg (l : ℝ) (i : α l) :
      Shift (fun j => g l i (j,false)) (fun j => g l i (j,true)) := by
    simpa only [g,returnedGroup,add_zero,add_sub_cancel] using
      stationReturnedGroup_shift S (z l i) (hl l i) (s l i) (T l i) I
  refine flight_waited_uniform w Q lab T I (fun l i _ => g l i) R z s P hQ hr hg
    lines.1 ?_ ?_ ?_ hV hZ
  · rintro _ ⟨q,f,hf,rfl⟩
    exact mapValid (S _).continuous.2 (hd f hf)
  · intro l i j
    refine ⟨idx l i,_,(hLabels l i j).1,?_⟩
    simp only [idx,z,g,returnedGroup,add_sub_cancel]
  · intro j t v ε hε
    filter_upwards [lines.2 t {v} isCompact_singleton ε hε] with l h i
    obtain ⟨hm,hZero⟩ := hLabels l i j
    obtain ⟨_,hw,hx⟩ := flight_returned_line S (z l i) (hl l i) (s l i) (u l i) (T l i) I j t
      (w := w)
    have hLine := (h (idx l i) _ hm hZero v (mem_singleton _)).1
    dsimp only [idx] at hLine
    unfold z at hx
    rw [hw,hx] at hLine
    exact hLine

end QG.Scalar.Fields
