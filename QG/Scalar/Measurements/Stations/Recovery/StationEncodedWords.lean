import QG.Scalar.Measurements.Stations.Recovery.StationLetterColumns

/-! The installed letter isometry and compressed first and second quadrature moments. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
local notation "H" => StationEquipment ι Key Group Slot

def stationLetterWord (slot : Group → Slot) (a : ℕ) (b : ι → Bit) : (H).E :=
  ∑ r : StationLetterIndex ι, stationLetterWeight a b r • stationLetterKet slot a r

def stationLetterWordKick (slot : Group → Slot) (a : ℕ) (b : ι → Bit) (i : ι × Bool) : (H).E :=
  ∑ r : StationLetterIndex ι, stationLetterWeight a b r • stationLetterKick slot a r i

theorem stationLetterWord_inner (slot : Group → Slot) {a : ℕ} (ha : 0 < a) (b d : ι → Bit) :
    ⟪stationLetterWord (Key := Key) slot a b, stationLetterWord slot a d⟫_ℂ = if b = d then 1 else 0 := by
  simp only [stationLetterWord, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    stationLetterKet_inner (Key := Key) slot ha, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [mul_comm] using stationLetterWeight_gram ha b d

theorem stationLetterWord_first (slot : Group → Slot) {a : ℕ} (ha : 3 ≤ a) (b d : ι → Bit)
    (i : ι × Bool) : ⟪stationLetterWord (Key := Key) slot a b, stationLetterWordKick slot a d i⟫_ℂ = 0 := by
  simp [stationLetterWord, stationLetterWordKick, stationLetterKet_kick (Key := Key) slot ha]

theorem stationLetterWord_second (slot : Group → Slot) {a : ℕ} (ha : 3 ≤ a) (b d : ι → Bit)
    (i j : ι × Bool) :
    (⟪stationLetterWordKick (Key := Key) slot a b i, stationLetterWordKick slot a d j⟫_ℂ +
      ⟪stationLetterWordKick (Key := Key) slot a b j, stationLetterWordKick slot a d i⟫_ℂ) / 2 =
      if i = j then (if b = d then 2*(a : ℂ)+1 else 0) else 0 := by
  simp only [stationLetterWordKick, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    ← Finset.sum_add_distrib, ← mul_add, Finset.sum_div, mul_div_assoc]
  simp_rw [stationLetterKick_symm (Key := Key) slot ha]
  by_cases hij : i = j
  · simp only [hij, true_and, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    convert stationLetterWeight_second (by omega : 0 < a) b d j.1 using 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  · simp [hij]

variable [Fintype (ι → Bit)]

private def stationLetterMap (slot : Group → Slot) (a : ℕ) :
    (Register (ι → Bit)).E →ₗ[ℂ] (H).E :=
  (EuclideanSpace.basisFun (ι → Bit) ℂ).toBasis.constr ℂ (stationLetterWord slot a)

private theorem stationLetterMap_ket (slot : Group → Slot) (a : ℕ) (b : ι → Bit) :
    stationLetterMap (Key := Key) slot a (ket b) = stationLetterWord slot a b :=
  Module.Basis.constr_basis (EuclideanSpace.basisFun (ι → Bit) ℂ).toBasis ℂ _ b

def stationLetterEncode (slot : Group → Slot) {a : ℕ} (ha : 0 < a) : Iso (Register (ι → Bit)) H :=
  (stationLetterMap slot a).isometryOfOrthonormal (v := (EuclideanSpace.basisFun (ι → Bit) ℂ).toBasis) (EuclideanSpace.basisFun (ι → Bit) ℂ).orthonormal
    (orthonormal_iff_ite.mpr fun b d => by
      change ⟪stationLetterMap (Key := Key) slot a (ket b), stationLetterMap slot a (ket d)⟫_ℂ = _
      rw [stationLetterMap_ket, stationLetterMap_ket, stationLetterWord_inner slot ha])

theorem stationLetterEncode_ket (slot : Group → Slot) {a : ℕ} (ha : 0 < a) (b : ι → Bit) :
    stationLetterEncode (Key := Key) slot ha (ket b) = stationLetterWord slot a b :=
  stationLetterMap_ket slot a b

theorem stationLetterEncode_apply (slot : Group → Slot) {a : ℕ} (ha : 0 < a) (v : (Register (ι → Bit)).E) :
    stationLetterEncode (Key := Key) slot ha v = ∑ b : ι → Bit, ⟪ket b, v⟫_ℂ • stationLetterWord slot a b := by
  have hv : (∑ b : ι → Bit, ⟪ket b, v⟫_ℂ • ket b) = v :=
    (EuclideanSpace.basisFun (ι → Bit) ℂ).sum_repr' v
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro b _
  rw [stationLetterEncode_ket (Key := Key) slot ha]

end QG.Scalar.Measurements.Stations
