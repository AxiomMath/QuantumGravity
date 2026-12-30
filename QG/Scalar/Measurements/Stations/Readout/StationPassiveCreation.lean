import QG.Scalar.Measurements.Stations.Readout.StationPassiveCoherent
import QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

/-! The creation matrix entries of passive second quantization at every number. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel hiding raise
open QG.Recognition QG.Witness QG.Spectral
open private occupationCoefficient from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private raise lower raise_lower lower_raise lower_total occupationTotal
  from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι]

private theorem passiveCoefficient_succ (z : ℂ) (n : ℕ) :
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * occupationCoefficient z (n+1) =
      z * occupationCoefficient z n := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hs : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h).ne'
  have ht : (Real.sqrt n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hf).ne'
  rw [occupationCoefficient, occupationCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    Real.sqrt_mul h.le, Complex.ofReal_mul, pow_succ]
  field_simp

private theorem passiveRise_coherent (a : ι → ℕ) (i : ι) (z : ι → ℂ) :
    ⟪(Real.sqrt ((a i : ℝ)+1) : ℂ) • stationPassiveBasis (raise a i), stationPassiveExp z⟫_ℂ =
      z i * ⟪stationPassiveBasis a, stationPassiveExp z⟫_ℂ := by
  rw [inner_smul_left, Complex.conj_ofReal, stationPassiveExp_entry, stationPassiveExp_entry,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hRest :
      (∏ j ∈ Finset.univ.erase i, occupationCoefficient (z j) (raise a i j)) =
        ∏ j ∈ Finset.univ.erase i, occupationCoefficient (z j) (a j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [raise, changeNumber, (Finset.mem_erase.mp hj).1]
  rw [show raise a i i = a i + 1 by simp [raise, changeNumber],
    hRest, ← mul_assoc, passiveCoefficient_succ, mul_assoc]

private theorem passiveBasis_inner (a b : ι → ℕ) :
    ⟪stationPassiveBasis a, stationPassiveBasis b⟫_ℂ = if a = b then 1 else 0 := by
  let e : (ι →₀ ℕ) ≃ (ι → ℕ) := Finsupp.equivFunOnFinite
  change ⟪stationCountBasis _ (e.symm a), stationCountBasis _ (e.symm b)⟫_ℂ = _
  have he := stationBasis_inner (stationCountBasis (ι →₀ ℕ)) (e.symm a) (e.symm b)
  by_cases hab : a = b
  · subst b
    simpa only [ite_true] using he
  · simpa only [ite_eq_right hab, ite_eq_right (fun h => hab (e.symm.injective h))] using he

private def passiveFinite (f : (ι → ℕ) →₀ ℂ) : (StationPassiveNumber ι).E :=
  f.sum fun a t => t • stationPassiveBasis a

private def passiveRise (i : ι) (f : (ι → ℕ) →₀ ℂ) : (StationPassiveNumber ι).E :=
  f.sum fun a t => t • ((Real.sqrt ((a i : ℝ)+1) : ℂ) • stationPassiveBasis (raise a i))

private theorem passiveRise_span (i : ι) (f : (ι → ℕ) →₀ ℂ) :
    passiveRise i f ∈ Submodule.span ℂ (Set.range (stationPassiveBasis (ι := ι))) := by
  apply Submodule.sum_mem
  intro a _
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self (raise a i))))

private theorem passiveRise_inner (i : ι) (f : (ι → ℕ) →₀ ℂ) (z : ι → ℂ) :
    ⟪passiveRise i f, stationPassiveExp z⟫_ℂ = z i * ⟪passiveFinite f, stationPassiveExp z⟫_ℂ := by
  simp only [passiveRise, passiveFinite, Finsupp.sum, sum_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_smul_left, passiveRise_coherent, inner_smul_left]
  ring

private theorem passiveRise_row (i : ι) (f : (ι → ℕ) →₀ ℂ) (b : ι → ℕ) :
    ⟪stationPassiveBasis b, passiveRise i f⟫_ℂ =
      (Real.sqrt (b i) : ℂ) * ⟪stationPassiveBasis (lower b i), passiveFinite f⟫_ℂ := by
  simp only [passiveRise, passiveFinite, Finsupp.sum, inner_sum, inner_smul_right,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [passiveBasis_inner b (raise a i), passiveBasis_inner (lower b i) a]
  by_cases h : b = raise a i
  · subst b
    rw [ite_eq_left rfl, lower_raise, ite_eq_left rfl]
    simp [raise, changeNumber, Nat.cast_succ, mul_comm]
  · rw [ite_eq_right h, mul_zero, mul_zero]
    by_cases hz : b i = 0
    · simp [hz]
    · rw [ite_eq_right (fun he => h ((raise_lower b i (Nat.pos_of_ne_zero hz)).symm.trans
        (congrArg (fun t => raise t i) he))), mul_zero, mul_zero]

variable [DecidableEq ι]

variable (M : Matrix ι ι ℝ) (hM : Mᵀ * M = 1)
  (U : Unitary (StationPassiveNumber ι) (StationPassiveNumber ι))
  (hU : ∀ z, U (stationPassiveExp z) = stationPassiveExp (stationPassiveComplex M *ᵥ z))

include hM in
private theorem passiveComplex_surjective : Function.Surjective (fun z => stationPassiveComplex M *ᵥ z) := by
  intro z
  refine ⟨(stationPassiveComplex M)ᵀ *ᵥ z, ?_⟩
  change stationPassiveComplex M *ᵥ ((stationPassiveComplex M)ᵀ *ᵥ z) = z
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp (stationPassiveComplex_orthogonal M hM), Matrix.one_mulVec]

include hM hU in
private theorem passiveVacuum : U (stationPassiveBasis (0 : ι → ℕ)) = stationPassiveBasis 0 := by
  apply eqByTotal stationPassiveExp_total
  intro w
  obtain ⟨z, hz⟩ := passiveComplex_surjective M hM w
  change stationPassiveComplex M *ᵥ z = w at hz
  subst w
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, inner_conj_symm]
  conv_lhs => rw [← hU z, U.inner_map_map]
  rw [stationPassiveExp_entry (0 : ι → ℕ) z,
    stationPassiveExp_entry (0 : ι → ℕ) (stationPassiveComplex M *ᵥ z)]
  simp [occupationCoefficient]

include hM hU in
private theorem passiveRise_expansion (a : ι → ℕ) (j : ι) (f : (ι → ℕ) →₀ ℂ)
    (hf : passiveFinite f = U (stationPassiveBasis a)) :
    U ((Real.sqrt ((a j : ℝ)+1) : ℂ) • stationPassiveBasis (raise a j)) =
      ∑ i, (M i j : ℂ) • passiveRise i f := by
  apply eqByTotal stationPassiveExp_total
  intro w
  obtain ⟨z, hz⟩ := passiveComplex_surjective M hM w
  change stationPassiveComplex M *ᵥ z = w at hz
  subst w
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, inner_conj_symm]
  conv_lhs => rw [← hU z, U.inner_map_map, passiveRise_coherent]
  have hPair :
      ⟪passiveFinite f, stationPassiveExp (stationPassiveComplex M *ᵥ z)⟫_ℂ =
        ⟪stationPassiveBasis a, stationPassiveExp z⟫_ℂ := by
    rw [hf, ← hU z, U.inner_map_map]
  rw [sum_inner]
  have hsum : ∑ i, (M i j : ℂ) * (stationPassiveComplex M *ᵥ z) i = z j := by
    change ((stationPassiveComplex M)ᵀ *ᵥ (stationPassiveComplex M *ᵥ z)) j = _
    rw [Matrix.mulVec_mulVec, stationPassiveComplex_orthogonal M hM, Matrix.one_mulVec]
  conv_lhs => rw [← hsum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, Complex.conj_ofReal, passiveRise_inner i f (stationPassiveComplex M *ᵥ z),
    hPair, mul_assoc]

include hM hU in
private theorem passiveFinite_column (a : ι → ℕ) :
    U (stationPassiveBasis a) ∈ Submodule.span ℂ (Set.range (stationPassiveBasis (ι := ι))) := by
  let V := Submodule.span ℂ (Set.range (stationPassiveBasis (ι := ι)))
  have aux : ∀ m (a : ι → ℕ), occupationTotal a = m → U (stationPassiveBasis a) ∈ V := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha
      by_cases hZero : a = 0
      · rw [hZero, passiveVacuum M hM U hU]
        exact Submodule.subset_span (Set.mem_range_self 0)
      obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
        by_contra! h
        exact hZero (funext fun j => Nat.eq_zero_of_le_zero (h j))
      let b := lower a i
      have hlt : occupationTotal b < m := by
        change occupationTotal (lower a i) < m
        have ht := lower_total a i hi
        omega
      obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (ih (occupationTotal b) hlt b rfl)
      have he := passiveRise_expansion M hM U hU b i f hf
      rw [raise_lower a i hi, map_smul] at he
      have hs : (Real.sqrt ((b i : ℝ)+1) : ℂ) • U (stationPassiveBasis a) ∈ V := by
        rw [he]
        exact V.sum_mem fun j _ => V.smul_mem _ (passiveRise_span j f)
      have hn : (Real.sqrt ((b i : ℝ)+1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < (b i : ℝ)+1)).ne'
      have hv := V.smul_mem (Real.sqrt ((b i : ℝ)+1) : ℂ)⁻¹ hs
      rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hv
  exact aux (occupationTotal a) a rfl

/-- The passive unitary fixes the vacuum and satisfies the full creation
matrix identity in every countable occupation column. -/
theorem stationPassiveNumber_exists (M : Matrix ι ι ℝ) (hM : Mᵀ * M = 1) :
    ∃ U : Unitary (StationPassiveNumber ι) (StationPassiveNumber ι),
      U (stationPassiveBasis (0 : ι → ℕ)) = stationPassiveBasis 0 ∧
      ∀ (j : ι) (a b : ι → ℕ),
      ⟪stationPassiveBasis b, U (Real.sqrt ((a j : ℝ)+1) •
        stationPassiveBasis (changeNumber a j (a j + 1)))⟫_ℂ =
      ∑ i, (M i j : ℂ) * (Real.sqrt (b i) : ℂ) *
        ⟪stationPassiveBasis (changeNumber b i (b i-1)), U (stationPassiveBasis a)⟫_ℂ := by
  obtain ⟨U,hU⟩ := stationPassiveExp_unitary M hM
  refine ⟨U, passiveVacuum M hM U hU, fun j a b => ?_⟩
  obtain ⟨f,hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (passiveFinite_column M hM U hU a)
  have hReal : Real.sqrt ((a j : ℝ)+1) • stationPassiveBasis (raise a j) =
      (Real.sqrt ((a j : ℝ)+1) : ℂ) • stationPassiveBasis (raise a j) := rfl
  change ⟪stationPassiveBasis b, U (Real.sqrt ((a j : ℝ)+1) • stationPassiveBasis (raise a j))⟫_ℂ = _
  rw [hReal, passiveRise_expansion M hM U hU a j f hf, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, passiveRise_row i f b, show passiveFinite f = U (stationPassiveBasis a) from hf,
    mul_assoc]
  rfl

end QG.Scalar.Measurements.Stations
