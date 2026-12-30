import QG.ScalarModel.Observables
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Cartesian position and momentum words in each homogeneous phase-space jet. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open scoped Classical ContDiff

set_option autoImplicit false

abbrev PilotGrazingCoordinate := Fin 3 ⊕ Fin 3

def pilotGrazingBasis : PilotGrazingCoordinate → Space3 × Space3 :=
  Sum.elim (fun i => (EuclideanSpace.single i (1:ℝ),0))
    (fun i => (0,EuclideanSpace.single i (1:ℝ)))

def pilotGrazingXWord {n : ℕ} (v : Fin n → PilotGrazingCoordinate) :=
  (List.ofFn v).filterMap (Sum.elim some (fun _ => none))

def pilotGrazingPWord {n : ℕ} (v : Fin n → PilotGrazingCoordinate) :=
  (List.ofFn v).filterMap (Sum.elim (fun _ => none) some)

def pilotGrazingJet (F : Space3 × Space3 → ℂ) (n : ℕ)
    (v : Fin n → PilotGrazingCoordinate) : ℂ :=
  (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n F 0 (fun j => pilotGrazingBasis (v j))

private def grazingPhaseCoefficient (X z : Space3) : PilotGrazingCoordinate → ℝ :=
  Sum.elim (fun i => X i) (fun i => z i)

private theorem grazingPhaseBasis_sum (X z : Space3) :
    (∑ a, grazingPhaseCoefficient X z a • pilotGrazingBasis a) = (X,z) := by
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp only [grazingPhaseCoefficient, pilotGrazingBasis, Sum.elim_inl, Sum.elim_inr,
      Prod.smul_mk, smul_zero, Prod.fst_add, Prod.fst_sum, Finset.sum_const_zero, add_zero]
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr X
  · simp only [grazingPhaseCoefficient, pilotGrazingBasis, Sum.elim_inl, Sum.elim_inr,
      Prod.smul_mk, smul_zero, Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, zero_add]
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z

private theorem grazingPhaseCoefficient_prod (X z : Space3) (n : ℕ)
    (v : Fin n → PilotGrazingCoordinate) :
    (∏ j, (grazingPhaseCoefficient X z (v j) : ℂ)) =
      ((pilotGrazingXWord v).map (fun j => (X j : ℂ))).prod *
        ((pilotGrazingPWord v).map (fun j => (z j : ℂ))).prod := by
  induction n with
  | zero => simp [pilotGrazingXWord, pilotGrazingPWord]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun j => v j.succ)]
    rcases h : v 0 with i | i
    · simp [pilotGrazingXWord, pilotGrazingPWord, List.ofFn_succ, List.filterMap_cons,
        grazingPhaseCoefficient, h,
        mul_assoc]
    · simp [pilotGrazingXWord, pilotGrazingPWord, List.ofFn_succ, List.filterMap_cons,
        grazingPhaseCoefficient, h,
        mul_left_comm]

theorem pilotGrazingTaylor_word (F : Space3 × Space3 → ℂ) (n : ℕ) (X z : Space3) :
    ((n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n F 0 (fun _ => (X,z))) =
      ∑ v : Fin n → PilotGrazingCoordinate,
        pilotGrazingJet F n v * ((pilotGrazingXWord v).map (fun j => (X j:ℂ))).prod *
          ((pilotGrazingPWord v).map (fun j => (z j:ℂ))).prod := by
  let D := ((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n F 0).toMultilinearMap
  change D (fun _ => (X,z)) = _
  have hBasis : (fun _ : Fin n => (X,z)) =
      fun _ => ∑ a, grazingPhaseCoefficient X z a • pilotGrazingBasis a :=
    funext fun _ => (grazingPhaseBasis_sum X z).symm
  rw [hBasis, D.map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D.map_smul_univ]
  change (∏ j, grazingPhaseCoefficient X z (v j)) • pilotGrazingJet F n v = _
  rw [Complex.real_smul]
  change Complex.ofRealHom (∏ j, grazingPhaseCoefficient X z (v j)) * pilotGrazingJet F n v = _
  rw [map_prod]
  change (∏ j, (grazingPhaseCoefficient X z (v j) : ℂ)) * pilotGrazingJet F n v = _
  rw [grazingPhaseCoefficient_prod X z n v]
  ring

private theorem grazingWord_lengths (n : ℕ) (v : Fin n → PilotGrazingCoordinate) :
    (pilotGrazingXWord v).length + (pilotGrazingPWord v).length = n := by
  induction n with
  | zero => simp [pilotGrazingXWord, pilotGrazingPWord]
  | succ n ih =>
    have hLengths := ih (fun j => v j.succ)
    simp only [pilotGrazingXWord, pilotGrazingPWord] at hLengths
    rcases h : v 0 with i | i <;>
      simp [pilotGrazingXWord, pilotGrazingPWord, List.ofFn_succ, List.filterMap_cons, h] <;> omega

theorem pilotGrazingJet_bound (F : Space3 × Space3 → ℂ) (n : ℕ)
    (v : Fin n → PilotGrazingCoordinate) :
    ‖pilotGrazingJet F n v‖ ≤ ‖iteratedFDeriv ℝ n F 0‖ ∧
      (pilotGrazingXWord v).length + (pilotGrazingPWord v).length = n := by
  refine ⟨?_, grazingWord_lengths n v⟩
  have hUnit (i : PilotGrazingCoordinate) : ‖pilotGrazingBasis i‖ = 1 := by
    cases i <;> simp [pilotGrazingBasis, Prod.norm_def]
  have hFactorial : 1 ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos n)
  have hFactor : (n.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hFactorial
  rw [pilotGrazingJet, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (‖iteratedFDeriv ℝ n F 0‖ * ∏ j, ‖pilotGrazingBasis (v j)‖) :=
      mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ n F 0).le_opNorm _) (by positivity)
    _ = (n.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ n F 0‖ := by simp [hUnit]
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hFactor

end QG.Scalar.Measurements.Stations
