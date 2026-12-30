import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
import QG.Scalar.Measurements.Stations.Recovery.StationLetterLadders

/-! The exact first and symmetrized second moments of the installed writer stock. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical

set_option autoImplicit false

private theorem letterWord_graph {ι Key Group Slot : Type}
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    {A : PartialOp (StationEquipment ι Key Group Slot)}
    (slot : Group → Slot) (a : ℕ) (b : ι → Bit) (i : ι × Bool)
    (h : ∀ r : StationLetterIndex ι,
      Graph A (stationLetterKet slot a r) (stationLetterKick slot a r i)) :
    Graph A (stationLetterWord slot a b) (stationLetterWordKick slot a b i) :=
  stationLetterGraph_sum _ _ _ h

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {Slot : Type} [Fintype Slot]
variable (D : StationBatteryData (Fin k.s) Slot) (E : Code k C₅)

local notation "H" => StationEquipment k.Ports (Key k) (Fin k.s) Slot

private def encodedKick (v : k.Message.E) (i : StationFlags.AxisIndex k.Ports) : (H).E :=
  ∑ b : k.Codewords, ⟪ket b, E.encode v⟫_ℂ • stationLetterWordKick D.nominal k.level b i

private theorem encodedKick_first (u v : k.Message.E) (i : StationFlags.AxisIndex k.Ports) :
    ⟪stationEncodedIsometry D E u, encodedKick D E v i⟫_ℂ = 0 := by
  have ha : 3 ≤ k.level := le_trans (by decide : 3 ≤ 14) k.large
  rw [stationEncodedIsometry_apply]
  simp [encodedKick, stationLetterWord_first (Key := Key k) D.nominal ha]

private theorem encodedKick_second (u v : k.Message.E) (i j : StationFlags.AxisIndex k.Ports) :
    (⟪encodedKick D E u i, encodedKick D E v j⟫_ℂ +
      ⟪encodedKick D E u j, encodedKick D E v i⟫_ℂ) / 2 =
    if i = j then (2 * (k.level : ℂ) + 1) * ⟪u, v⟫_ℂ else 0 := by
  have ha : 3 ≤ k.level := le_trans (by decide : 3 ≤ 14) k.large
  simp only [encodedKick, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    ← Finset.sum_add_distrib, ← mul_add, Finset.sum_div, mul_div_assoc]
  simp_rw [stationLetterWord_second (Key := Key k) D.nominal ha]
  by_cases hij : i = j
  · simp only [hij, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rw [← E.encode.inner_map_map u v,
      ← (EuclideanSpace.basisFun k.Codewords ℂ).sum_inner_mul_inner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change ⟪ket b, E.encode v⟫_ℂ * (conj ⟪ket b, E.encode u⟫_ℂ * _) =
      _ * (⟪E.encode u, ket b⟫_ℂ * ⟪ket b, E.encode v⟫_ℂ)
    rw [inner_conj_symm]
    ring
  · simp [hij]

theorem stationEncodedStock_letterMoments {c : Constants} (x : Realized c) {L : ℝ} (hL : 0 < L) :
    Nonempty (StationFlags.LetterMoments
      (stationBatteryColumns (ι := k.Ports) x D (stationWriterFlagKey k) hL)
      (stationEncodedIsometry D E)) := by
  obtain ⟨A, hA⟩ := stationLetterQuadratures (ι := k.Ports) (Key := Key k) (Group := Fin k.s) (Slot := Slot)
  have hWord (b : k.Codewords) (i : StationFlags.AxisIndex k.Ports) :
      Graph (A i).operator (stationLetterWord (Key := Key k) D.nominal k.level b)
        (stationLetterWordKick D.nominal k.level b i) := by
    apply letterWord_graph
    intro r
    rw [stationLetterKick_column]
    change Graph (A i).operator
      (stationEquipmentBasis k.Ports (Key k) (Fin k.s) Slot
        ((stationLetterNumber k.level r, fun _ => true), D.nominal)) _
    rw [← stationEquipmentColumns_ket]
    exact hA i (stationLetterNumber k.level r) (fun _ => true) (stationLetterSlotKet D.nominal)
  have hEncoded (v : k.Message.E) (i : StationFlags.AxisIndex k.Ports) :
      Graph (A i).operator (stationEncodedIsometry D E v) (encodedKick D E v i) := by
    rw [stationEncodedIsometry_apply]
    exact stationLetterGraph_sum (ι := k.Codewords) _ _ _ (fun b => hWord b i)
  exact ⟨{
    quad := A
    ladder := hA
    common := fun u v => ⟨encodedKick D E u, encodedKick D E v,
      fun i => ⟨hEncoded u i, hEncoded v i⟩,
      encodedKick_first D E u v, encodedKick_second D E u v⟩ }⟩

end QG.Scalar.Measurements.Stations
