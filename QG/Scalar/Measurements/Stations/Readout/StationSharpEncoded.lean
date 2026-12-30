import QG.Scalar.Measurements.Stations.Readout.StationSharpEntry
import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock

/-! Encoded inputs and their number expansion on the physical stock. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open QG.Scalar.Records (ket_inner swapLegs)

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

def encoded (v : k.Message.E) (y : B.idle.E) : B.rest.E :=
  B.U.pair (B.X.pair (stationEncodedIsometry B.writer E v)
    (stationEquipmentBasis A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
      ((0,fun _ => true),B.reader.nominal))) y

theorem encoded_inner (u v : k.Message.E) (y z : B.idle.E) :
    ⟪B.encoded u y,B.encoded v z⟫_ℂ = ⟪u,v⟫_ℂ * ⟪y,z⟫_ℂ := by
  simp only [encoded, B.U.inner, B.X.inner, (stationEncodedIsometry B.writer E).inner_map_map]
  rw [stationBasis_inner, ite_eq_left rfl, mul_one]

private theorem encoded_words (v : k.Message.E) (y : B.idle.E) :
    B.encoded v y = ∑ b : k.Codewords, ⟪ket b,E.encode v⟫_ℂ •
      B.U.pair (B.X.pair (WriterWord b) ReaderVacuum) y := by
  let lift := (pairWith B.U y).comp (pairWith B.X ReaderVacuum)
  have hWord (b : k.Codewords) :
      lift (WriterWord b) = B.U.pair (B.X.pair (WriterWord b) ReaderVacuum) y := rfl
  change lift (stationEncodedIsometry B.writer E v) = _
  rw [stationEncodedIsometry_apply]
  simp only [map_sum, map_smul, hWord]

theorem encoded_number (V : Unitary Y Y) (v : k.Message.E) (y : B.idle.E) :
    V (B.R.pair x.o (B.encoded v y)) =
      ∑ b : k.Codewords, ⟪ket b,E.encode v⟫_ℂ •
        ∑ r : StationLetterIndex k.Ports, stationLetterWeight k.level b r •
          V (B.number (stationLetterNumber k.level r) y) := by
  let lift := V.toLinearIsometry.toContinuousLinearMap.comp (pairWith (swapLegs B.R) x.o)
  change lift (B.encoded v y) = _
  rw [B.encoded_words v y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ => congrArg (fun z : Y.E => ⟪ket b,E.encode v⟫_ℂ • z) ?_
  let enter := lift.comp ((pairWith B.U y).comp (pairWith B.X ReaderVacuum))
  have hLetter (r : StationLetterIndex k.Ports) :
      enter (stationLetterKet (Key := Key k) B.writer.nominal k.level r) =
        V (B.number (stationLetterNumber k.level r) y) := rfl
  change enter (WriterWord b) = _
  simp only [stationLetterWord, map_sum, map_smul, hLetter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext r
  simp

theorem encoded_inputs (y : k.Data → B.idle.E) (hy : ∑ i, ‖y i‖^2 ≤ (1:ℝ)) :
    let v := ∑ i : k.Data, B.encoded (ket i) (y i)
    ‖v‖ ≤ 1 ∧ B.R.pair x.o v ∈ B.inputs := by
  intro v
  have hInner : ⟪v,v⟫_ℂ = ∑ i, ⟪y i,y i⟫_ℂ := by
    have hKet (i j : k.Data) : ⟪(ket i : k.Message.E),ket j⟫_ℂ =
        @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := ket_inner i j
    simp only [v, sum_inner, inner_sum, B.encoded_inner]
    simp_rw [hKet, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hNorm : ‖v‖ ≤ 1 := by
    have hMass : ‖v‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
      have h := congrArg Complex.re hInner
      change (⟪v,v⟫_ℂ).re = (∑ i, ⟪y i,y i⟫_ℂ).re at h
      rw [Complex.re_sum] at h
      simpa only [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)] using h
    apply (sq_le_sq₀ (norm_nonneg v) zero_le_one).mp
    rwa [hMass, one_pow]
  let idle (b : k.Codewords) := ∑ i : k.Data, ⟪ket b,E.encode (ket i)⟫_ℂ • y i
  have hExpand : v = ∑ b : k.Codewords,
      B.U.pair (B.X.pair (WriterWord b) ReaderVacuum) (idle b) := by
    simp only [v, B.encoded_words]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    let lift := pairWith (swapLegs B.U) (B.X.pair (WriterWord b) ReaderVacuum)
    change (∑ i : k.Data, ⟪ket b,E.encode (ket i)⟫_ℂ • lift (y i)) = lift (idle b)
    simp only [idle, map_sum, map_smul]
  refine ⟨hNorm, ?_⟩
  simp only [inputs, stationBareInput, Set.mem_ofPred_eq]
  refine ⟨?_,idle,?_⟩
  · rwa [pairNorm, Cutoffs.vacuumNorm x.D, one_mul]
  · let ground := pairWith (swapLegs B.R) x.o
    calc
      _ = ∑ b : k.Codewords, ground (B.U.pair (B.X.pair (WriterWord b) ReaderVacuum) (idle b)) := by
        change ground v = _
        rw [hExpand, map_sum]
      _ = _ := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext b
        simp

end StationSharpRows

end QG.Scalar.Measurements.Stations
