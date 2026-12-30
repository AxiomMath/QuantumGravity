import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEntranceOrder
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierWholeSpaceGluing

/-! Spatial Cauchy derivatives on the physical slice of the glued carrier. -/

noncomputable section
open Set QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge ADM QG.Scalar.Fields

open private partialD_slice_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial

private theorem exteriorD4Word_spatial_restrict {f : Function4} {O : Set Four} {t : ℝ}
    (hO : IsOpen O) (hSlice : ∀ x : Space3, (t,x) ∈ O) (L : List Axis)
    (hf : ContDiffOn ℝ (L.length : ℕ∞ω) f O) (x : Space3) :
    exteriorD4Word (L.map Fin.succ) f (t,x) = spatialDerivative (fun y => f (t,y)) L x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    have hWord : ContDiffOn ℝ 1 (exteriorD4Word (L.map Fin.succ) f) O :=
      exteriorD4Word_contDiffOn hO _ 1 (by simpa only [List.length_map,List.length_cons,Nat.add_comm] using hf)
    have hD := ((hWord.contDiffAt (hO.mem_nhds (hSlice x))).differentiableAt one_ne_zero)
    have he : (fun y => exteriorD4Word (L.map Fin.succ) f (t,y)) = spatialDerivative (fun y => f (t,y)) L :=
      funext (ih (hf.of_le (by exact_mod_cast Nat.le_succ L.length)))
    change d4 (exteriorD4Word (L.map Fin.succ) f) i.succ (t,x) =
      partialD (spatialDerivative (fun y => f (t,y)) L) i x
    rw [← he, partialD_slice_eq hD]

private theorem eq_map_succ_of_time_absent {L : List Index} (hL : (0 : Index) ∉ L) :
    ∃ W : List Axis, L = W.map Fin.succ := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons i L ih =>
    have hi : i ≠ 0 := fun he => hL (he ▸ List.mem_cons_self)
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq.mpr hi
    obtain ⟨W,rfl⟩ := ih fun h => hL (List.mem_cons_of_mem _ h)
    exact ⟨a :: W,rfl⟩

private theorem exteriorD4Word_append_time (L : List Index) (f : Function4) :
    exteriorD4Word (L ++ [0]) f = exteriorD4Word L (d4 f 0) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.cons_append,exteriorD4Word,ih]

private theorem CarrierCauchyJetEq.field_profiles {F G : Development} {t s : ℝ}
    (h : ∀ x : Space3, CarrierCauchyJetEq F G (t,x) (s,x)) (j : ReducedComponent) :
    ((fun y => carrierField F j (t,y)) = fun y => carrierField G j (s,y)) ∧
    ((fun y => d4 (carrierField F j) 0 (t,y)) = fun y => d4 (carrierField G j) 0 (s,y)) := by
  constructor
  · funext y
    cases j with
    | inl ij => exact congrArg (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2) (h y).1
    | inr u => exact (h y).2.1
  · funext y
    cases j with
    | inr u => exact (h y).2.2.2 0
    | inl ij =>
      have hEntry := congrArg (fun g : Tensor => g ij.1 ij.2) ((h y).2.2.1 0)
      rw [matrixD_apply,matrixD_apply] at hEntry
      simpa only [carrierField,Sum.elim_inl,d4,fderiv_sub_const] using hEntry

/-- The two physical slice profiles supply the charged development's
sharp Cauchy words. The reference extension of the slice only supplies
its first jet. -/
theorem CarrierCauchyJetEq.endWord_bound_of_spatial_profiles
    {F G : Development} {O : Set Four} {t s C : ℝ}
    (hO : IsOpen O) (hSlice : ∀ x : Space3, (t,x) ∈ O)
    (h : ∀ x : Space3, CarrierCauchyJetEq F G (t,x) (s,x))
    {j : ReducedComponent} {L : List Index}
    (hF : ContDiffOn ℝ (L.length : ℕ∞ω) (carrierField F j) O) (hL : L.count 0 ≤ 1)
    (hValue : ∀ x (W : List Axis), W.length = L.length →
      ‖spatialDerivative (fun y => carrierField G j (s,y)) W x‖ ≤
        C * QG.Canonical.Lab.endRateWeight x ^ (L.length+1))
    (hTime : ∀ x (W : List Axis), W.length + 1 = L.length →
      ‖spatialDerivative (fun y => d4 (carrierField G j) 0 (s,y)) W x‖ ≤
        C * QG.Canonical.Lab.endRateWeight x ^ (L.length+1))
    (x : Space3) :
    ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤
      C * QG.Canonical.Lab.endRateWeight x ^ (L.length+1) := by
  obtain ⟨hValueEq,hTimeEq⟩ := CarrierCauchyJetEq.field_profiles h j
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
    have hFd : ContDiffOn ℝ (W.length : ℕ∞ω) (d4 (carrierField F j) 0) O :=
      contDiffOn_d4_of_succ hO (by exact_mod_cast (hOrder ▸ hF)) 0
    rw [exteriorD4Word_perm hO hPerm hF (hSlice x), exteriorD4Word_append_time,
      exteriorD4Word_spatial_restrict hO hSlice W hFd x, hTimeEq]
    exact hTime x W hOrder.symm
  · obtain ⟨W,hW⟩ := eq_map_succ_of_time_absent ht
    have hOrder : W.length = L.length := by simp [hW]
    have hf : ContDiffOn ℝ (W.length : ℕ∞ω) (carrierField F j) O := by rwa [hOrder]
    rw [hW,exteriorD4Word_spatial_restrict hO hSlice W hf x,hValueEq,List.length_map, hOrder]
    exact hValue x W hOrder

/-- Every Cauchy word with at most one time derivative is determined
by the configuration and velocity as functions on the physical slice. -/
theorem CarrierCauchyJetEq.endWord {F G : Development} {O : Set Four} {t s : ℝ}
    (hO : IsOpen O) (hSlice : ∀ x : Space3, (t,x) ∈ O)
    (h : ∀ x : Space3, CarrierCauchyJetEq F G (t,x) (s,x))
    {j : ReducedComponent} {L : List Index}
    (hF : ContDiffOn ℝ (L.length : ℕ∞ω) (carrierField F j) O)
    (hG : ContDiff ℝ (L.length : ℕ∞ω) (carrierField G j)) (hL : L.count 0 ≤ 1)
    (x : Space3) :
    exteriorD4Word L (carrierField F j) (t,x) = exteriorD4Word L (carrierField G j) (s,x) := by
  obtain ⟨hValue,hTime⟩ := CarrierCauchyJetEq.field_profiles h j
  have hSpatial {f g : Function4} (W : List Axis)
      (hf : ContDiffOn ℝ (W.length : ℕ∞ω) f O)
      (hg : ContDiff ℝ (W.length : ℕ∞ω) g)
      (he : (fun y => f (t,y)) = fun y => g (s,y)) :
      exteriorD4Word (W.map Fin.succ) f (t,x) = exteriorD4Word (W.map Fin.succ) g (s,x) := by
    rw [exteriorD4Word_spatial_restrict hO hSlice W hf x,
      exteriorD4Word_spatial_restrict isOpen_univ (fun _ => mem_univ _) W hg.contDiffOn x, he]
  by_cases ht : (0 : Index) ∈ L
  · have hW : (0 : Index) ∉ L.erase 0 := by
      apply List.count_eq_zero.mp
      have hp := (List.perm_cons_erase ht).count_eq (0 : Index)
      simp only [List.count_cons_self] at hp
      omega
    obtain ⟨W, hMap⟩ := eq_map_succ_of_time_absent hW
    have hPerm : L.Perm (W.map Fin.succ ++ [0]) :=
      (List.perm_cons_erase ht).trans (hMap ▸ (List.perm_append_singleton 0 (W.map Fin.succ)).symm)
    have hOrder : L.length = W.length + 1 := by simpa only [List.length_append,List.length_map,
      List.length_singleton] using hPerm.length_eq
    have hFd : ContDiffOn ℝ (W.length : ℕ∞ω) (d4 (carrierField F j) 0) O :=
      contDiffOn_d4_of_succ hO (by exact_mod_cast (hOrder ▸ hF)) 0
    have hGdOn : ContDiffOn ℝ (W.length : ℕ∞ω) (d4 (carrierField G j) 0) univ :=
      contDiffOn_d4_of_succ isOpen_univ (by
        have hc : ContDiff ℝ ((W.length + 1 : ℕ) : ℕ∞ω) (carrierField G j) := hOrder ▸ hG
        exact_mod_cast hc.contDiffOn (s := Set.univ)) 0
    rw [exteriorD4Word_perm hO hPerm hF (hSlice x),
      exteriorD4Word_perm isOpen_univ hPerm hG.contDiffOn (mem_univ _),
      exteriorD4Word_append_time, exteriorD4Word_append_time]
    exact hSpatial W hFd (contDiffOn_univ.mp hGdOn) hTime
  · obtain ⟨W,rfl⟩ := eq_map_succ_of_time_absent ht
    simp only [List.length_map] at hF hG
    exact hSpatial W hF hG hValue

end QG.Scalar.Geometry.AuxiliaryPrice
