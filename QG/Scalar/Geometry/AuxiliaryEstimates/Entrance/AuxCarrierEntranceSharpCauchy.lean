import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSharpWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSharpCauchyTrace

/-! The exact order-four entrance hypothesis of charge conservation. -/

noncomputable section
open Set QG.ScalarModel QG.Canonical QG.Scalar.Fields
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge

open private carrierField_smooth from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial
open private eq_map_succ_of_time_absent exteriorD4Word_spatial_restrict exteriorD4Word_append_time from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSharpCauchyTrace

/-- The finite-regularity entrance extension supplies every Cauchy word
used by the order-four charge-conservation theorem. -/
theorem CarrierEntranceSlice.sharp_orderFour_cauchy_of_graph
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {z : AuxiliaryModeGraph Q}
    (hu : CarrierInput S Q B u) (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j)))) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x j (L : List Index), L.length ≤ 4 → L.count 0 ≤ 1 →
      ‖exteriorD4Word L (carrierField (E.development t) j) (-1,x)‖ ≤
        C * Lab.endRateWeight x ^ (L.length+1) := by
  obtain ⟨C,hC,hBound⟩ := CarrierEntranceSlice.sharp_physical_spatial_words_of_graph hu hz E t 4
  refine ⟨C,hC,?_⟩
  intro x j L hL hCount
  let f := carrierField (E.development t) j
  have hf : ContDiff ℝ (L.length : ℕ∞ω) f :=
    (carrierField_smooth (E.slice t) j).of_le (by exact_mod_cast (show L.length ≤ 44 by omega))
  by_cases ht : (0 : Index) ∈ L
  · have hW : (0 : Index) ∉ L.erase 0 := by
      apply List.count_eq_zero.mp
      have hp := (List.perm_cons_erase ht).count_eq (0 : Index)
      simp only [List.count_cons_self] at hp
      omega
    obtain ⟨W,hMap⟩ := eq_map_succ_of_time_absent hW
    have hPerm : L.Perm (W.map Fin.succ ++ [0]) :=
      (List.perm_cons_erase ht).trans (hMap ▸ (List.perm_append_singleton 0 (W.map Fin.succ)).symm)
    have hOrder : L.length = W.length + 1 := by
      simpa only [List.length_append,List.length_map,List.length_singleton] using hPerm.length_eq
    have hd : ContDiffOn ℝ (W.length : ℕ∞ω) (d4 f 0) univ :=
      contDiffOn_d4_of_succ isOpen_univ (by exact_mod_cast (hOrder ▸ hf.contDiffOn (s := univ))) 0
    change ‖exteriorD4Word L f (-1,x)‖ ≤ _
    rw [exteriorD4Word_perm isOpen_univ hPerm hf.contDiffOn (mem_univ _),exteriorD4Word_append_time,
      exteriorD4Word_spatial_restrict isOpen_univ (fun _ => mem_univ _) W hd x,hOrder]
    exact (hBound x j W (by omega)).2
  · obtain ⟨W,rfl⟩ := eq_map_succ_of_time_absent ht
    simp only [List.length_map] at hf hL ⊢
    change ‖exteriorD4Word (W.map Fin.succ) f (-1,x)‖ ≤ _
    rw [exteriorD4Word_spatial_restrict isOpen_univ (fun _ => mem_univ _) W hf.contDiffOn x]
    exact (hBound x j W hL).1

end QG.Scalar.Geometry.AuxiliaryPrice
