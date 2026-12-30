import QG.Scalar.Measurements.Stations.Rays.StationCutProjections
import QG.Scalar.Measurements.Stations.Rays.StationCapForms

/-! Finite affine traces and their canonical skew form on the signed cone. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators Interval

namespace QG.Scalar.Measurements.Stations

open private stationCutIndex_injective from QG.Scalar.Measurements.Stations.Rays.StationCutProduct
open private polarOrder from QG.Scalar.Measurements.Stations.Rays.StationCutProjections

set_option autoImplicit false

theorem stationWardSlots (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    ∃ s : Finset ModeIndex, ∀ f : ModeIndex → ℝ,
      ∑ j ∈ s, f j = (∑ j ∈ S, f j) +
        ∑ m ∈ P, ∑ i, f (seedMasterHighPair m.1.property m.2 i) := by
  let e : StationCutSlot S P ↪ ModeIndex := ⟨stationCutIndex, stationCutIndex_injective ho⟩
  refine ⟨Finset.univ.map e, fun f => ?_⟩
  simp only [Finset.sum_map, e, Function.Embedding.coeFn_mk, stationCutIndex, StationCutSlot,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort S f,
    Finset.sum_coe_sort P (fun m => ∑ i, f (seedMasterHighPair m.1.property m.2 i))]

theorem stationWardSum {d : ℝ} (hd : 0 < d) {S : Finset ModeIndex}
    {P : Finset StationPolarIndex} {s : Finset ModeIndex}
    (hSplit : ∀ f : ModeIndex → ℝ,
      ∑ j ∈ s, f j = (∑ j ∈ S, f j) +
        ∑ m ∈ P, ∑ i, f (seedMasterHighPair m.1.property m.2 i))
    {F G : Profile} (h : ∀ j ∈ s, EqOn (F j) (G j) (Ioo 0 d)) :
    (∑ j ∈ s, stationCapMode d (order true j) (F j)) = stationCapEnergy d G S P := by
  calc
    _ = ∑ j ∈ s, stationCapMode d (order true j) (G j) :=
      Finset.sum_congr rfl fun j hj => stationCapMode_congr hd (order true j) (h j hj)
    _ = _ := by
      rw [hSplit (fun j => stationCapMode d (order true j) (G j)), stationCapEnergy]
      simp only [polarOrder]

theorem stationWardSkew {d : ℝ} (hd : 0 < d) {S : Finset ModeIndex}
    {P : Finset StationPolarIndex} {s : Finset ModeIndex}
    (hSplit : ∀ f : ModeIndex → ℝ,
      ∑ j ∈ s, f j = (∑ j ∈ S, f j) +
        ∑ m ∈ P, ∑ i, f (seedMasterHighPair m.1.property m.2 i))
    {F G W V : Profile} (hs : Function.support G ⊆ ↑s)
    (hf : ∀ j ∈ s, EqOn (F j) (W j) (Ioo 0 d))
    (hg : ∀ j ∈ s, EqOn (G j) (V j) (Ioo 0 d)) :
    stationCapForm d W V S P = -faceSigma d F G := by
  rw [faceSigma, neg_neg, tsum_eq_sum (s := s)]
  · unfold stationCapForm
    rw [← hSplit (fun j => stationCapSkew d (V j) (W j))]
    apply Finset.sum_congr rfl
    intro j hj
    unfold stationCapSkew
    apply intervalIntegral.integral_congr_Ioo_of_le hd.le
    intro r hr
    have hDf := ((hf j hj).eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2)).deriv_eq
    have hDg := ((hg j hj).eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2)).deriv_eq
    simp only [← hf j hj hr, ← hg j hj hr, ← hDf, ← hDg]
    ring
  · intro j hj
    have hZero : G j = 0 := Function.notMem_support.mp fun h => hj (hs h)
    simp [hZero]

end QG.Scalar.Measurements.Stations
