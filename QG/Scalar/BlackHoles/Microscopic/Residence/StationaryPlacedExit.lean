import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryPlacedResidence
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceBudget
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitComparison

/-! A single passing logical residence test controls the assembled
terminal tails and both original strong exits on the placed basis span. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace StationaryFirstZeroSelection
open private U Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private canonical_terminal_retention terminal_arrival_budget from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D} {initial : ℕ}
  (root : UpperLevel (d := d) initial)
  (G G' : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))
  (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

/-- The logarithmic terminal delay gives both actual exit comparisons
and both later residuals on the original logical placement, using the
same kinetic prefix estimate as the full augmentation. -/
theorem finished_of_placedLogicalMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {L : Hilbert} {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℂ L.E) (place : Iso L (Body (x := x) (d := d) (D := D)))
    (coeff : ι → D.Index → Fin (dimension d root.val) → ℂ)
    (hcoeff : ∀ i, placedInitial (x := x) root (coeff i) = place (e i))
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t R B ε : ℝ}
    (hpass : logicalMenuError x H A root (F := F) G E J hJ (placedResidenceDirections root coeff) z ≤ t)
    (hprice : (Fintype.card ι : ℝ) * t ≤ stationaryResidenceThreshold R / ((root.val + 1 : ℕ) : ℝ))
    (hspan : ∀ u, place u ∈ PartnerComparison.initial (data G' A K E hmargin decay) root.val)
    (hR : 2 ≤ R) (hlog : 1 ≤ Real.log R) (hll : 1 ≤ Real.log (Real.log R))
    (hB : 1 + d.A * d.C ^ 2 / 2 ≤ B) (hB₀ : 0 ≤ B)
    (ht : 1 ≤ Real.log s.2.1) (hcompare : Real.log R / 2 ≤ Real.log s.2.1)
    (hlarge : ((25 : ℝ) * B ^ 3) ^ 2 ≤ Real.log R)
    (u : L.E) (hu : ‖u‖ ≤ 1)
    (hprefix : let W := data G' A K E hmargin decay
      let n := root.val + 1 + terminalExtraSlots R
      ‖W.Uphys^[n] (place u) - W.U^[n] (place u)‖ ≤ ε) :
    PartnerComparison.Finished (data G' A K E hmargin decay) (root.val + 1 + terminalExtraSlots R)
      (2 * (ε + R ^ (-Real.log (Real.log R)))) (place u) := by
  let ρ := (Real.log R) ^ (-1/4 : ℝ)
  let δ := R ^ (-Real.log (Real.log R)) / 2
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hret m (hm : boundary d m) j : terminalRetention G' F hm j ≤ ρ :=
    canonical_terminal_retention G' F hB hB₀ ht hcompare hlog hlarge hm j
  have htail : ρ ^ terminalExtraSlots R ≤ δ := by
    simpa only [Real.rpow_zero, mul_one] using
      (terminal_arrival_budget hR hlog (by simpa only [zero_add] using hll : (0 : ℝ) + 1 ≤ _)
        hρ le_rfl (k := terminalExtraSlots R) le_rfl)
  have hres := residual_of_logicalMenuError root G G' A K E hmargin decay J hJ hsep hroot
    e place coeff hcoeff z hmix hpass hρ hδ hret hprice hspan (terminalExtraSlots R) u hu
  refine finished_of_prefix G' A K E hmargin decay root.val _ (by omega) (place u) (hspan u) hprefix ?_
  have htotal : δ + ρ ^ terminalExtraSlots R ≤ 2 * δ := by
    linarith only [htail]
  exact hres.trans (htotal.trans_eq (by unfold δ; ring))

end QG.Scalar.Microscopic.StationaryExterior
