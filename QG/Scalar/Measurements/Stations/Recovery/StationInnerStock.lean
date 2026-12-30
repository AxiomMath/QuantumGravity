import QG.Scalar.Measurements.Stations.Recovery.StationInnerIso
import QG.Scalar.Measurements.Stations.Recovery.StationDecodedEntry

/-! The inner-code input on the physical writer stock and its logical read. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Records (ket_total op_ext_ket swapLegs)

open private stationLevel_pos survivorLetter from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber
open private logicalLetters logicalSurvivorLetter from QG.Scalar.Measurements.Stations.Readout.StationSharpLogical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

local notation "ReaderVacuum" =>
  stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
    ((0,fun _ => true),B.reader.nominal)

local notation "WriterWord" => stationLetterWord (Key := Key k) B.writer.nominal k.level

/-- The physical writer isometry on the logical register before outer encoding. -/
def innerStock : Iso (StationRows.Logical k) B.writeLab.equipment :=
  (stationLetterEncode (ι := k.Ports) (Key := Key k) B.writer.nominal
    (show 0 < k.level by have h := k.large; omega)).comp (stationInnerIso k C₅)

def innerInput (y : B.idle.E) : Between (StationRows.Logical k) B.rest :=
  (pairWith B.U y).comp ((pairWith B.X
    (stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
      ((0,fun _ => true),B.reader.nominal))).comp B.innerStock.toContinuousLinearMap)

theorem innerInput_outer (v : k.Message.E) (y : B.idle.E) :
    B.innerInput y (tensorRegisterIso E.outer v) = B.encoded v y := by
  let stock := stationLetterEncode (ι := k.Ports) (Key := Key k) B.writer.nominal (stationLevel_pos k)
  change B.U.pair (B.X.pair (stock (stationInnerIso k C₅ (tensorRegisterIso E.outer v))) ReaderVacuum) y =
    B.U.pair (B.X.pair (stock (E.encode v)) ReaderVacuum) y
  rw [show stationInnerIso k C₅ (tensorRegisterIso E.outer v) = E.encode v from
    DFunLike.congr_fun (stationInnerIso_outer E) v]

private theorem innerInput_words (v : (StationRows.Logical k).E) (y : B.idle.E) :
    B.innerInput y v = ∑ b : k.Codewords, ⟪ket b, stationInnerIso k C₅ v⟫_ℂ •
      B.U.pair (B.X.pair (WriterWord b) ReaderVacuum) y := by
  let lift := (pairWith B.U y).comp (pairWith B.X ReaderVacuum)
  have hStock : B.innerStock v = ∑ b : k.Codewords, ⟪ket b, stationInnerIso k C₅ v⟫_ℂ • WriterWord b :=
    stationLetterEncode_apply (ι := k.Ports) (Key := Key k) B.writer.nominal (stationLevel_pos k)
      (stationInnerIso k C₅ v)
  change lift (B.innerStock v) = _
  simp only [hStock, map_sum, map_smul]
  rfl

theorem innerInput_unit (y : B.idle.E) (hy : ‖y‖ = 1)
    (v : (StationRows.Logical k).E) (hv : ‖v‖ = 1) :
    ‖B.innerInput y v‖ = 1 ∧ B.R.pair x.o (B.innerInput y v) ∈ B.inputs := by
  have hVacuum : ‖ReaderVacuum‖ = 1 :=
    (stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)).orthonormal.norm_eq_one _
  have hNorm : ‖B.innerInput y v‖ = 1 := by
    change ‖B.U.pair (B.X.pair (B.innerStock v) ReaderVacuum) y‖ = 1
    rw [pairNorm, pairNorm, B.innerStock.norm_map, hv, hVacuum, hy, mul_one, mul_one]
  let idle (b : k.Codewords) := ⟪ket b, stationInnerIso k C₅ v⟫_ℂ • y
  refine ⟨hNorm, ?_⟩
  simp only [inputs, stationBareInput, Set.mem_ofPred_eq]
  refine ⟨?_, idle, ?_⟩
  · rw [pairNorm, Cutoffs.vacuumNorm x.D, hNorm, one_mul]
  · let ground := pairWith (swapLegs B.R) x.o
    calc
      _ = ∑ b : k.Codewords, ground (B.U.pair (B.X.pair (WriterWord b) ReaderVacuum) (idle b)) := by
        change ground (B.innerInput y v) = _
        rw [B.innerInput_words, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        let lift := pairWith (swapLegs B.U) (B.X.pair (WriterWord b) ReaderVacuum)
        change ground (⟪ket b, stationInnerIso k C₅ v⟫_ℂ • lift y) = ground (lift (idle b))
        rw [show idle b = ⟪ket b, stationInnerIso k C₅ v⟫_ℂ • y from rfl, map_smul lift]
      _ = _ := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext b
        simp

private theorem innerInput_number (V : Unitary Y Y) (v : (StationRows.Logical k).E) (y : B.idle.E) :
    V (B.R.pair x.o (B.innerInput y v)) =
      ∑ b : k.Codewords, ⟪ket b, stationInnerIso k C₅ v⟫_ℂ •
        ∑ r : StationLetterIndex k.Ports, stationLetterWeight k.level b r •
          V (B.number (stationLetterNumber k.level r) y) := by
  let lift := V.toLinearIsometry.toContinuousLinearMap.comp (pairWith (swapLegs B.R) x.o)
  change lift (B.innerInput y v) = _
  rw [B.innerInput_words]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ =>
    congrArg (fun w : Y.E => ⟪ket b, stationInnerIso k C₅ v⟫_ℂ • w) ?_
  let enter := lift.comp ((pairWith B.U y).comp (pairWith B.X ReaderVacuum))
  have hLetter (r : StationLetterIndex k.Ports) :
      enter (stationLetterKet (Key := Key k) B.writer.nominal k.level r) =
        V (B.number (stationLetterNumber k.level r) y) := rfl
  change enter (WriterWord b) = _
  simp only [stationLetterWord, map_sum, map_smul, hLetter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext r
  simp

variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx

/-- Every accepted triple reads all logical vectors, with the original idle inner product. -/
theorem innerInput_entry {M Q : Mask} (hQ : Q.card = 3) (hM : Q ⊆ M)
    (r : ↥T.records) (h : ¬D.vetoed M r.val)
    (V : Unitary Y Y) (hV : B.Transfers M r.val r.property V)
    {d : ReadDecoder Installed E M Q} (R : StationBandDecoder d)
    (X : Op (StationRows.Logical k)) (u v : (StationRows.Logical k).E) (y z : B.idle.E) :
    ⟪V (B.R.pair x.o (B.innerInput y u)), B.R.right.pull (B.U.left.pull
      (B.X.right.pull (R.test X))) (V (B.R.pair x.o (B.innerInput z v)))⟫_ℂ =
      ⟪u,X v⟫_ℂ * ⟪y,z⟫_ℂ := by
  let receive := B.R.right.pull (B.U.left.pull (B.X.right.pull (R.test X)))
  let enter (η : B.idle.E) : Between (StationRows.Logical k) Y :=
    V.toLinearIsometry.toContinuousLinearMap.comp ((pairWith (swapLegs B.R) x.o).comp (B.innerInput η))
  have hKet (i j : k.Places → Shares.String k.s) :
      ⟪enter y (ket i), receive (enter z (ket j))⟫_ℂ = ⟪ket i, X (ket j)⟫_ℂ * ⟪y,z⟫_ℂ := by
    change ⟪V (B.R.pair x.o (B.innerInput y (ket i))),
      receive (V (B.R.pair x.o (B.innerInput z (ket j))))⟫_ℂ = _
    rw [B.innerInput_number, B.innerInput_number]
    let push (η : B.idle.E) (n : k.Ports → ℕ) := V (B.number n η)
    let word (η : B.idle.E) (b : k.Codewords) :=
      ∑ r : StationLetterIndex k.Ports, stationLetterWeight k.level b r • push η (stationLetterNumber k.level r)
    let O := R.read.split.left.pull X
    refine stationInnerLogical Q hQ X O (R.read.entry X) (word y) (word z) receive ⟪y,z⟫_ℂ ?_ i j
    intro b b'
    let e₀ : SurvivorPorts k Q ↪ k.Ports := ⟨Subtype.val, Subtype.val_injective⟩
    have hWord (η : B.idle.E) (b : k.Codewords) : word η b = logicalLetters k.level (push η) b := by
      unfold word logicalLetters
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r
      simp
    rw [hWord, hWord]
    have hNum := stationLetterRestrict e₀ (stationLevel_pos k) (push y) (push z) receive O ⟪y,z⟫_ℂ (by
      intro p q
      have he := B.number_entry M r.val r.property V hV Q d.undo d.passive R.factor.equipment
        (fun _ hi _ => (stationEnabledRows_of_pass D M r.val r.property h _).mpr (hM hi))
        O p q y z
      change ⟪push y p, receive (push z q)⟫_ℂ =
        (if (stationNumberRestrict e₀ p).2 = (stationNumberRestrict e₀ q).2 then
          ⟪stationCountBasis _ (stationNumberRestrict e₀ p).1,
            O (stationCountBasis _ (stationNumberRestrict e₀ q).1)⟫_ℂ * ⟪y,z⟫_ℂ else 0) at he
      by_cases hpq : (stationNumberRestrict e₀ p).2 = (stationNumberRestrict e₀ q).2
      · simpa only [ite_eq_left hpq] using he
      · simpa only [ite_eq_right hpq] using he) b b'
    refine hNum.trans ?_
    by_cases he : ∀ t : k.Ports, t ∉ Set.range e₀ → b t = b' t
    · have he' : ∀ t : k.Ports, t ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b t = b' t := he
      rw [ite_eq_left he, ite_eq_left he']
      apply congrArg (fun c : ℂ => c * ⟪y,z⟫_ℂ)
      refine congrArg₂ (fun x y : (SurvivorNumber k Q).E => ⟪x,O y⟫_ℂ) ?_ ?_
      · exact logicalSurvivorLetter _ _ k.level (b ∘ e₀)
      · exact logicalSurvivorLetter _ _ k.level (b' ∘ e₀)
    · have he' : ¬∀ t : k.Ports, t ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b t = b' t := he
      rw [ite_eq_right he, ite_eq_right he']
  let test : Op (StationRows.Logical k) := (enter y).adjoint.comp (receive.comp (enter z))
  have hTest : test = ⟪y,z⟫_ℂ • X := by
    apply op_ext_ket (ι := k.Places → Shares.String k.s)
    intro i j
    change ⟪ket i, (enter y).adjoint (receive (enter z (ket j)))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, hKet, smul_apply, inner_smul_right, mul_comm]
  change ⟪enter y u, receive (enter z v)⟫_ℂ = _
  calc
    _ = ⟪u, test v⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right (enter y) u _).symm
    _ = _ := by rw [hTest, smul_apply, inner_smul_right, mul_comm]

end StationSharpRows

end QG.Scalar.Measurements.Stations
