import QG.Scalar.Integration.Shapes.RegisteredShapeRawCoherent
import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlaceGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram

/-! Contract the carried sum on the actual physical body axes. -/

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

open private norm_eq_one from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalBodyPacking
open private norm_sum_sq_of_orthogonal from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram
open private op_le_apply restore_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
    {axis : ∀ j, Fin (dimension d j) → x.H.E}
    {large : ∀ j, 0 < j → threshold s < mass s j →
      BodyPlacement.Large x p s d.partner (mass s j) τ C (axis j)}
    (W : PartnerBody.Data x p d D τ C axis large)
    (unit : ∀ j, 0 < j → ∀ k, ‖axis j k‖ ≤ 1)

include unit in
/-- At every slot, all carried labels together cost at most the sum
of the individual incoming squares, including the vacant branch. -/
theorem rawPlace_sum_le (z : Slot) (y : Space3) (f : Option D.Index → x.H.E) :
    ‖restore x 0 y (∑ l, rawPlace x d C axis W.axis z l (f l))‖ ^ 2 ≤ ∑ l, ‖f l‖ ^ 2 := by
  let V (l : Option D.Index) := rawPlace x d C axis W.axis z l (f l)
  have partner (j : ℕ) (hj : 0 < j) (hh : threshold s < mass s j) (k : Fin (dimension d j))
      (l : D.Index) : ‖W.axis j k l‖ ≤ 1 :=
    (norm_eq_one (by simpa using W.basis j hj hh j hj hh k k l l)).le
  calc
    _ ≤ ‖∑ l, V l‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (restore_le _ _) 2
    _ = ∑ l, ‖V l‖ ^ 2 := norm_sum_sq_of_orthogonal V fun i j h =>
      rawPlace_apart_of_partnerBody x W z h _ _
    _ ≤ _ := Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _)
      (op_le_apply _ (rawPlace_norm_le x d C axis W.axis unit partner z l) _) 2

variable (hexit : ∀ i, Body.project (exit i))
    (apart : Pairwise fun i j => exit i * exit j = 0)
    (high : threshold s < mass s m)
    (joint : ∀ (t : ℝ) (v : T.K.E), (∑ i : Fin 2, ‖T.ongoing openingTurn t i v‖ ^ 2) +
      (∑ i : Fin 3, ‖T.lastSector openingTurn t i v‖ ^ 2) = ‖v‖ ^ 2)

include hexit apart high joint unit in
/-- The restored original signal has a uniform budget for every
finite set of resident and departed slots. -/
theorem rawContinued_budget {g : Mat3} (hg : spinFrame g) (a : Signs) (q : Four)
    (U : Finset Slot) (v : Fin n → x.H.E) :
    (∑ z ∈ U, ‖rawContinued A T exit C axis W.axis g a z q v‖ ^ 2) ≤
      (1 / 4 : ℝ) * ∑ j, ‖v j‖ ^ 2 :=
  (Finset.sum_le_sum (fun z _ => rawPlace_sum_le W unit z q.2
    (fun l => rawJoined A T exit g a z l q.1 v))).trans
      (rawJoined_budget A T exit hexit apart high joint hg a q.1 U v)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
