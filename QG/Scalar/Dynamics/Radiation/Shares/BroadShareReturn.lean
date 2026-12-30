import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareHistory
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareFitted

/-! The two contributions on a closed history, before either charge comparison. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Recognition hiding duration
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {u : Amp} {v : ℕ → Amp} {B : Shear c}
    {X : Realized c} {f : Factors X} {S : Sectors X.H} {s : History}
    {P : (ℕ → Amp) → Prop}


/-- No comparison with a prescribed path is needed. The elementary steps
construct a history and its endpoint for the given classical return. -/
theorem broad_share_return {e : Canonical.Background (base c)}
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b)
    (hK : ∀ {p z}, P p → BroadEntry c L b p → Annular (amplitude c.hbar z) → P (broadKick B L b z p))
    (hTurn : BroadShareTurns C w δ a f S L b P) (hWait : BroadShareWaits C w W δ a f S L b P)
    (hZero : P 0) (hc : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hclose : closing c s) {r₀ : Amp} (hr : Canonical.ReturnWave e s r₀) :
    ∃ y v, P y ∧ BroadShareExpansion c W δ a L b y 0 v ∧
      BroadHistory f S B L b s 0 (broadFrameLabel c L y) ∧
      FittedReturn e s b (fun n => toEnergy c (y n)) := by
  obtain ⟨y,z,v,hP,hy,hPath,he,hC⟩ := broad_share_history hw hW hδ ha hs hK
    hTurn hWait hclose.1 hZero (BroadShareExpansion.zero c W δ a L b)
  have hFit := hC.fitted hy he hs hc hclose hr
  have hz := broad_free_linear_zero hclose hy.linear he
  rw [hz] at hy
  rw [broad_frame_zero] at hPath
  exact ⟨y,v,hP,hy,hPath,hFit⟩

/-- On a closing word the insertion test only has to be made at a
centre with zero linear part and smooth size O(b²). -/
theorem BroadShareObservation.path {e : Canonical.Background X}
    (h : BroadShareObservation e W δ a f S L b P)
    (hclose : closing c s) (hP : P y) (hy : BroadShareExpansion c W δ a L b y 0 v)
    (hPath : BroadHistory f S B L b s 0 (broadFrameLabel c L y))
    (hFit : FittedReturn e s b (fun n => toEnergy c (y n))) :
    BroadFittedPath e f S B s L b := by
  obtain ⟨g,F,hD,hG,hTime⟩ := h hclose hP hy hFit
  exact ⟨_,g,F,hFit,hD,hG,hPath,hTime⟩

end QG.Scalar.Dynamics.Radiation
