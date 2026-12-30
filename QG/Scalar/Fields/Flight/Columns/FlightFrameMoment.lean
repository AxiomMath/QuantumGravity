import QG.Scalar.Fields.Flight.Columns.FlightFrameOffset
import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! The L² price used between successive inverse corrections. The
same offset applies to the raw row and to an arbitrary left operator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

def FlightFrameMoment (l : ℝ) (p : Space3) (m : ℕ) (u : FourierLp) (B : ℝ) : Prop :=
  let v := fun k => (flightFrameOffset l p k)^m • u k
  MemLp v 2 volume ∧ lpNorm v 2 volume ≤ B

variable {l : ℝ} {p : Space3} {m : ℕ} {u : FourierLp} {B C : ℝ}

theorem FlightFrameMoment.nonneg (h : FlightFrameMoment l p m u B) : 0 ≤ B :=
  lpNorm_nonneg.trans h.2

theorem FlightFrameMoment.mono (h : FlightFrameMoment l p m u B) (hle : B ≤ C) :
    FlightFrameMoment l p m u C :=
  ⟨h.1,h.2.trans hle⟩

theorem FlightFrameMoment.coe_iff {g : Space3 → ℂ} (he : ⇑u =ᵐ[volume] g) :
    FlightFrameMoment l p m u B ↔
      let v := fun k => (flightFrameOffset l p k)^m • g k
      MemLp v 2 volume ∧ lpNorm v 2 volume ≤ B := by
  have hv : (fun k => (flightFrameOffset l p k)^m • u k) =ᵐ[volume]
      fun k => (flightFrameOffset l p k)^m • g k :=
    he.mono fun k hk => congrArg (fun z => (flightFrameOffset l p k)^m • z) hk
  dsimp only [FlightFrameMoment]
  rw [memLp_congr_ae hv,← toReal_eLpNorm,eLpNorm_congr_ae hv,toReal_eLpNorm]

end QG.Scalar.Fields
