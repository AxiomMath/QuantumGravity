import QG.Scalar.Measurements.Stations.Writing.StationWeylCost
import QG.Scalar.Measurements.Stations.Writing.StationCountDuhamel

/-! The finite Bessel test through driven prefixes, reverse prefixes and insertions. -/

noncomputable section

open Set QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

namespace StationWeylCost

variable {H K Y : Hilbert} {S : Sectors H} {J : Split H K Y}
  {A : Op Y} {C D : ℝ}

theorem mono (h : StationWeylCost S J A C) (hCD : C ≤ D) : StationWeylCost S J A D := by
  refine ⟨h.1.trans hCD,?_⟩
  intro ι _ f R hf v
  exact (h.2 f hf v).trans (pow_le_pow_left₀
    (mul_nonneg (mul_nonneg h.1 hf.1) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hf.1) (norm_nonneg _)) _)

theorem one (S : Sectors H) (J : Split H K Y) : StationWeylCost S J 1 0 := by
  simpa only [J.right.total] using equipment S J 1

theorem smul (h : StationWeylCost S J A C) (z : ℂ) :
    StationWeylCost S J (z • A) (‖z‖*C) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,?_⟩
  intro ι _ f R hf v
  have hb := mul_le_mul_of_nonneg_left (h.2 f hf v) (sq_nonneg ‖z‖)
  rw [Finset.mul_sum] at hb
  simpa only [smul_apply,map_smul,← smul_sub,norm_smul,mul_pow,mul_assoc] using hb

theorem sum {ι : Type} (s : Finset ι) (A : ι → Op Y) (C : ι → ℝ)
    (h : ∀ i ∈ s, StationWeylCost S J (A i) (C i)) :
    StationWeylCost S J (∑ i ∈ s, A i) (∑ i ∈ s, C i) := by
  induction s using Finset.induction_on with
  | empty => simpa using equipment S J 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem symm {U : Unitary Y Y} (h : StationWeylCost S J (unitaryOp U) C) :
    StationWeylCost S J (unitaryOp U.symm) C := by
  refine ⟨h.1,?_⟩
  intro ι _ f R hf v
  have he (W : Op Y) : ‖W (U.symm v) - U.symm (W v)‖ =
      ‖W (U (U.symm v)) - U (W (U.symm v))‖ := by
    rw [← U.norm_map (W (U.symm v) - U.symm (W v)),map_sub,
      U.apply_symm_apply,U.apply_symm_apply,norm_sub_rev]
  change (∑ i, ‖stationWeyl S J (f i) (U.symm v) - U.symm (stationWeyl S J (f i) v)‖^2) ≤ _
  simp_rw [he]
  exact (h.2 f hf (U.symm v)).trans_eq (by rw [U.symm.norm_map])

/-- The same cost works through any prefix and its adjoint. The bound
may vary with the whole switch, independently of the test vectors. -/
theorem evolve (U : ℝ → Unitary Y Y) (G : ℝ → Op Y) {a b : ℝ} (hC : 0 ≤ C)
    (hStart : ∀ v, U a v = v)
    (hU : ∀ s ∈ Icc a b, ∀ v, HasDerivAt (fun r => U r v) (G s (U s v)) s)
    (hG : ∀ s ∈ Icc a b, StationWeylCost S J (G s) C)
    (t : ℝ) (ht : t ∈ Icc a b) :
    StationWeylCost S J (unitaryOp (U t)) ((t-a)*C) ∧
    StationWeylCost S J (unitaryOp (U t).symm) ((t-a)*C) := by
  suffices h : StationWeylCost S J (unitaryOp (U t)) ((t-a)*C) from ⟨h,h.symm⟩
  refine ⟨mul_nonneg (sub_nonneg.mpr ht.1) hC,?_⟩
  intro ι _ f R hf v
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  rw [mul_assoc (t-a) C R]
  exact stationCountDuhamel (fun i => stationWeyl S J (f i)) U G ht.1
    (mul_nonneg hC hf.1) hStart (fun s h => hU s (hs h))
    (fun s h => (hG s (hs h)).2 f hf) v

end StationWeylCost

end QG.Scalar.Measurements.Stations
