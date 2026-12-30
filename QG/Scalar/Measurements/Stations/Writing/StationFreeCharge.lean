import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
import QG.Canonical.ReaderAdmission
import QG.Canonical.WriterAdmission

/-! The free charge on each actual station apparatus, with both marginal laws. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness QG.Spectral QG.Scalar.Binding.ReceiptFreeCharge

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem apparatusDiagonalPrice_nonneg (lab : Apparatus x)
    {ι : Type} (basis : HilbertBasis ι ℂ lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal lab.A basis price) (i : ι) : 0 ≤ price i := by
  by_contra! h
  have hCut := diagonal (Iio 0) measurableSet_Iio i
  rw [ite_eq_left (show price i ∈ Iio (0 : ℝ) from h), lab.nonnegative, zero_apply] at hCut
  exact (basis.orthonormal.ne_zero i) hCut.symm

private theorem apparatusTotalEnergy_free (lab : Apparatus x)
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal lab.A basis price) (t : ℝ) :
    (totalEnergy lab.split basis x.D.energy price).bounded (forward c.hbar t) =
      unitaryOp (lab.free t) := by
  apply onTotal (pairTotal lab.split)
  rintro ⟨v, w⟩
  rw [totalEnergy_wait_pair lab.split basis x.D.energy _ diagonal]
  change _ = lab.free t (lab.split.pair v w)
  rw [lab.action, Realized.wait, x.D.wait]

variable {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- A diagonal equipment price supplies the full free charge of the installed writer. -/
def writerFreeCharge_of_diagonal (W : Writer w S P A E β L C)
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ W.lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal W.lab.A basis price) : WriterAdmission.FreeCharge W where
  total := totalEnergy W.lab.split basis x.D.energy price
  free := apparatusTotalEnergy_free W.lab basis diagonal
  mean := totalEnergy_mean W.lab.split basis x.D.energy price diagonal x.D.positive
    (apparatusDiagonalPrice_nonneg W.lab basis diagonal)

theorem writerFreeCharge_of_diagonal_nonnegative (W : Writer w S P A E β L C)
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ W.lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal W.lab.A basis price) :
    (writerFreeCharge_of_diagonal W basis diagonal).total.nonnegative :=
  totalEnergy_nonnegative W.lab.split basis x.D.energy price x.D.positive
    (apparatusDiagonalPrice_nonneg W.lab basis diagonal)

/-- A diagonal equipment price supplies the full free charge of the installed reader. -/
def readerFreeCharge_of_diagonal (D : Reader w S A T)
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ D.lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal D.lab.A basis price) : ReaderAdmission.FreeCharge D where
  total := totalEnergy D.lab.split basis x.D.energy price
  free := apparatusTotalEnergy_free D.lab basis diagonal
  mean := totalEnergy_mean D.lab.split basis x.D.energy price diagonal x.D.positive
    (apparatusDiagonalPrice_nonneg D.lab basis diagonal)

theorem readerFreeCharge_of_diagonal_nonnegative (D : Reader w S A T)
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ D.lab.equipment.E) {price : ι → ℝ}
    (diagonal : Diagonal D.lab.A basis price) :
    (readerFreeCharge_of_diagonal D basis diagonal).total.nonnegative :=
  totalEnergy_nonnegative D.lab.split basis x.D.energy price x.D.positive
    (apparatusDiagonalPrice_nonneg D.lab basis diagonal)

/-- A fresh input has the original field and equipment marginals. -/
theorem freshApparatus_marginals {J K M : Hilbert} (split : Split J K M)
    {pull : Pull J M} {stock : State K} (fresh : Fresh split stock pull)
    {input : State J} {joint : State M} (hJoint : Reduced pull input joint) :
    Reduced split.left.pull joint input ∧ Reduced split.right.pull joint stock := by
  constructor
  · intro B
    have hRead := fresh.2 B (1 : Op K)
    rw [split.right.total, mul_one, readOne, one_smul] at hRead
    rw [hJoint, hRead]
  · intro B
    have hRead := fresh.2 (1 : Op J) B
    rw [split.left.total, one_mul] at hRead
    rw [hJoint, hRead, readScale, readOne, mul_one]

end QG.Scalar.Measurements.Stations
