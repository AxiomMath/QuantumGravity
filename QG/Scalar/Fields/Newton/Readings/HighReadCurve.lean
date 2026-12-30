import QG.Scalar.Fields.Newton.Readings.HighReadFamily
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry

/-! Joint-core columns for finitely many physical readings along one centre curve. -/

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable (c : Constants)

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- A common realization of the coordinate readings on the joint core.
The wave statement uses the laboratory readings and the actual comoving
columns in the form required by the ordered Taylor remainder. -/
structure HighReadCurve {d : ℕ} (L r : ℝ) (w : Fin d → Space3 → ℝ)
    (hw' : ∀ j, Measurable (newtonPulledWeight L r (w j)))
    (I : Set ℝ) (f : ℝ → Amp) (K : ℝ) (A : Fin d → EndJ) (B : Fin d → ℝ → EndJ) : Prop where
  centre : ContinuousOn (fun s j => newtonReading (f s) L r (w j)) I
  graph : ∀ j v, Graph
    (Spectrum.operator ((sharpAdditiveObservable (newtonPulledWeight L r (w j)) (hw' j)).spectral
      completedSectors)) v.val (A j v).val
  additiveBound : ∀ j m, movingCoreBound (A j) m (m+1) K
  additiveSymmetric : ∀ j, LinearMap.IsSymmetric (A j)
  additiveForm : ∀ j (G : Spectrum completedHilbert), G = Jc ∨ G = Ec →
    ∀ p, BroadImaginary Jc G p (A j) 0
  regular : ∀ j, BroadRegular Jc I 1 (B j)
  line : ∀ j s, s ∈ I →
    BroadLine c (Complex.I • weightAmp (newtonPulledWeight L r (w j)) (f s)) (B j s)
  wave : ∀ s ∈ I,
    let V := (completedSectors.displacement (L • f s)).trans (completedSectors.scaling L)
    let ε : ℂ := ((L⁻¹ : ℝ) : ℂ)
    ∀ j (v : movingEnergyCore Jc) n, ∀ᵐ k ∂volume,
      completedSectors.wave n (V (((ε • B j s + ε^2 • A j) v).val)) k =
        ((newtonReadings r w k j - newtonReading (f s) L r (w j) : ℝ) : ℂ) •
          completedSectors.wave n (V v.val) k

/-- The coordinatewise construction preserves the exact additive graphs,
their common bound, and the centred action on each time slice. -/
theorem high_read_curve {d : ℕ} {L r κ K : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hκ : 0 ≤ κ) (hK : L/r*κ ≤ K)
    (w : Fin d → Space3 → ℝ) (hw : ∀ j, Measurable (w j))
    (hW : ∀ j k, |w j k| ≤ κ * (c.hbar * ‖k‖))
    {I : Set ℝ} (hI : IsCompact I) {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hc : ContinuousOn (fun s => ampLp (f s)) I)
    (hcW : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (f s))) I) :
    let hw' (j : Fin d) := (newton_pulled_weight (c := c) hL hr (hw j) (hW j)).1
    ∃ A B, HighReadCurve c L r w hw' I f K A B := by
  intro hw'
  choose A B hGraph hBound hForm hRegular hDate using fun j =>
    high_read_family c hL hr hκ hK (hw j) (hW j) hI hf hfW hcW
  refine ⟨A, B, ⟨?_, hGraph, hBound, fun j => broad_graph_symmetric (hGraph j),
    hForm, hRegular, fun j s hs => (hDate j s hs).1, ?_⟩⟩
  · exact continuousOn_pi.mpr fun j =>
      high_read_centre_continuous c hL hr hκ (hw j) (hW j) hf (fun s => hfW s 1) hc (hcW 1)
  · intro s hs V ε j v n
    exact (hDate j s hs).2 v n

end QG.Scalar.Fields
