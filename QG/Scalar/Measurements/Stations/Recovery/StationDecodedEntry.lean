import QG.Scalar.Measurements.Stations.Recovery.StationBandDecoder
import QG.Scalar.Measurements.Stations.Readout.StationSharpLogical

/-! Aligned matrix entries on the actual calibrated record blocks. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

/-- The veto checks the earlier selected commands as well as the current
one. Every radius of a retained disk is active on an accepted record. -/
theorem stationEnabledRows_of_pass (D : Reader w S A T) (M : Mask) (r : Record)
    (hr : r ∈ T.records) (h : ¬D.vetoed M r) (i : Row) :
    i ∈ stationEnabledRows D M r hr ↔ i.2.1 ∈ M := by
  have allow (j : Row) (hj : j.2.1 ∈ M) : D.allow r j = true := by
    cases he : D.allow r j with
    | false => exact (h (Or.inr ⟨j,hj,he⟩)).elim
    | true => rfl
  rw [(stationEnabledRows_spec D M r hr).2.1 i]
  exact ⟨fun he => he.2.1,fun hi =>
    ⟨fun hT => h (Or.inl hT),hi,allow i hi,fun j _ => allow j⟩⟩

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx

/-- An accepted triple has the exact logical entries on the aligned
unitary, with the entire idle factor and this decoder's public-record block. -/
theorem decoded_entry {M Q : Mask} (hQ : Q.card = 3) (hM : Q ⊆ M)
    (r : ↥T.records) (h : ¬D.vetoed M r.val)
    (V : Unitary Y Y) (hV : B.Transfers M r.val r.property V)
    {d : ReadDecoder Installed E M Q} (R : StationBandDecoder d)
    (X : Op (StationRows.Logical k)) (i j : k.Data) (y z : B.idle.E) :
    let O := (Installed).blockRead (oneKraus ((Installed).record.right.pull (unitaryOp d.undo))
      (d.checked.inner.pull X)) r
    ⟪V (B.R.pair x.o (B.encoded (ket i) y)), B.R.right.pull (B.U.left.pull
      (B.X.right.pull O)) (V (B.R.pair x.o (B.encoded (ket j) z)))⟫_ℂ =
      ⟪StationRows.corrupted E 0 i,X (StationRows.corrupted E 0 j)⟫_ℂ * ⟪y,z⟫_ℂ := by
  dsimp only
  rw [R.logical]
  exact B.logical_entry M r.val r.property V hV Q hQ d.undo d.passive R.factor.equipment
    (fun _ hi _ => (stationEnabledRows_of_pass D M r.val r.property h _).mpr (hM hi))
    _ X (R.read.entry X) i j y z

end StationSharpRows

end QG.Scalar.Measurements.Stations
