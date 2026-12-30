import QG.Scalar.Integration.Shapes.RegisteredShapeRawResponse

/-! The coherent sums before the field. The old input at a fixed recoil
point is an arbitrary vector of old sections. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

/-- The two travelling legs at one carried label, prior to placement. -/
def rawJoined (g : Mat3) (a : Signs) (z : Slot) (l : Option D.Index)
    (t : ℝ) (v : Fin n → x.H.E) : x.H.E :=
  ∑ j, (J).mix (t - opens s) ((J).joint.pair (x.F.free (c.length * t) (v j))
    (rawNew A T exit z a l j g t))

variable
    (C : ℝ) (axis : ∀ m, Fin (dimension d m) → x.H.E)
    (partner : ∀ m, Fin (dimension d m) → D.Index → x.H.E)

local notation "put" => rawPlace x d C axis partner

/-- The four signed fields restore the centre only after summing
over all valid body components. -/
def rawContinued (g : Mat3) (a : Signs) (z : Slot) (q : Four) (v : Fin n → x.H.E) : x.H.E :=
  restore x 0 q.2 (∑ l, put z l (rawJoined A T exit g a z l q.1 v))

theorem responseKernel_sum (g : Mat3) (a : Signs) (z : Slot) (q : Four) (v : Fin n → x.H.E) :
    (∑ j, responseKernel A T exit C axis partner z a j (g,q) (v j)) =
      rawContinued A T exit C axis partner g a z q v := by
  simp only [responseKernel, sum_apply]
  rw [Finset.sum_comm, rawContinued, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rawJoined, map_sum, map_sum]
  rfl

theorem rawResponse_sum (hexit : ∀ i, Body.project (exit i))
    (a : Signs) (z : Slot) (v : Fin n → RecoilSpace x.H) :
    ∀ᵐ q ∂ν, (∑ j, rawResponse A T exit hexit C axis partner z a j (v j) q) =
      rawContinued A T exit C axis partner q.1 a z q.2 (fun j => v j q.2) := by
  filter_upwards [ae_all_iff.mpr fun j =>
    rawResponse_ae A T exit hexit C axis partner z a j (v j)] with q h
  exact (Finset.sum_congr rfl fun j _ => h j).trans (responseKernel_sum A T exit C axis partner _ _ _ _ _)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
