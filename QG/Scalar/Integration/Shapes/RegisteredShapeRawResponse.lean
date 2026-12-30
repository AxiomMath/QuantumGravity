import QG.Scalar.Integration.Shapes.RegisteredShapeRawKernel
import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlace

/-! Sum over the stored labels, keeping each old orientation separate.
Both the resident and the departed response are fixed before the
coefficient of any incoming state is read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

/-- A separate linear response to each old recoil component. -/
abbrev SlotResponse (K : Hilbert) (μ : Measure Mat3) (n : ℕ) :=
  Slot → Signs → Fin n → RecoilSpace K →L[ℂ] Lp K.E 2 (μ.prod (volume : Measure Four))

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H) (hexit : ∀ i, Body.project (exit i))
    (C : ℝ) (axis : ∀ m, Fin (dimension d m) → x.H.E)
    (partner : ∀ m, Fin (dimension d m) → D.Index → x.H.E)

local notation "put" => rawPlace x d C axis partner
local notation "ν" => L.μ.prod (volume : Measure Four)

/-- Each label goes through its own placement and the common restoration.
The sum includes the vacant branch. -/
def rawResponse : SlotResponse x.H L.μ n :=
  fun z e j => ∑ l, rawTerm A T exit (put z l) z e l j hexit

/-- The coherent action at a single frame and recoil point. -/
def responseKernel (z : Slot) (e : Signs) (j : Fin n) (q : Mat3 × Four) : Op x.H :=
  ∑ l, rawKernel A T exit (put z l) z e l j q

theorem rawResponse_ae (z : Slot) (e : Signs) (j : Fin n) (v : RecoilSpace x.H) :
    ⇑(rawResponse A T exit hexit C axis partner z e j v) =ᵐ[ν] fun q =>
      responseKernel A T exit C axis partner z e j q (v q.2) := by
  unfold rawResponse responseKernel
  rw [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun l => rawTerm A T exit (put z l) z e l j hexit v),
    ae_all_iff.mpr (fun l => rawTerm_ae A T exit (put z l) z e l j hexit v)]
    with q hsum hl
  simp only [hsum, Finset.sum_apply, sum_apply, hl]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
