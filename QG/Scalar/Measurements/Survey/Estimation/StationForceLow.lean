import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Scattering.Products.OrderedGraph
import QG.Scalar.Scattering.Products.OrderedLift

/-! The ordinary Stone generator raises a finite free occupation bound by at most one. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Scattering
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open InnerProductSpace
open scoped ComplexConjugate

open private orderedCount_wave_same orderedCount_wave_other from
  QG.Scalar.Scattering.Products.OrderedPower
open private single_coherent_pair from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

variable {H : Hilbert} (S : Sectors H)

private theorem singleCountPair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec g, orderedCount S 1 (S.expVec f)⟫_ℂ = pairAmp g f := by
  apply single_coherent_pair S hg
  · rw [QG.Scalar.Fields.rareSingleSector_exponential]
    exact (orderedCount_wave_same S 1 _).trans (S.exponential hf 1)
  · intro m hm
    exact orderedCount_wave_other S hm _

private def liftBound (r s m : ℕ) : ℝ :=
  Real.sqrt ((r+(m-s)).choose r) * Real.sqrt ((s+(m-s)).choose s)

private theorem liftBound_nonneg (r s m : ℕ) : 0 ≤ liftBound r s m :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem liftNorm (r s m : ℕ) (M : Op H) :
    ‖orderedLift S r s M m‖ ≤ liftBound r s m * ‖M‖ := by
  by_cases hm : s ≤ m
  · let k := m-s
    let I := ContinuousLinearMap.id ℂ H.E
    let T := orderedTensorMap M I
    have hT : ‖T‖ ≤ ‖M‖ := (orderedTensorMap_norm_le M I).trans
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    rw [orderedLift, ite_eq_left hm]
    change ‖(orderedSplit S r k).adjoint.comp (T.comp (orderedSplit S s k))‖ ≤ _
    calc
      _ ≤ ‖orderedSplit S r k‖ * (‖T‖ * ‖orderedSplit S s k‖) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ Real.sqrt ((r+k).choose r) * (‖M‖ * Real.sqrt ((s+k).choose s)) :=
        mul_le_mul (orderedSplit_norm_le S r k)
          (mul_le_mul hT (orderedSplit_norm_le S s k)
            (norm_nonneg (orderedSplit S s k)) (norm_nonneg M))
          (by positivity) (Real.sqrt_nonneg _)
      _ = _ := by unfold liftBound; ring
  · rw [orderedLift, ite_eq_right hm, norm_zero]
    exact mul_nonneg (liftBound_nonneg r s m) (norm_nonneg _)

private theorem liftLow (r s m : ℕ) (hr : r ≤ 1) (M : Op H) (v : H.E) :
    orderedLift S r s M m v ∈ orderedLow S (m+1) := by
  by_cases hm : s ≤ m
  · rw [orderedLift, ite_eq_left hm]
    exact orderedLow_of_count S (show r + (m-s) ≤ m+1 by omega)
      (orderedBlock_output S r s M (m-s) v)
  · rw [orderedLift, ite_eq_right hm, zero_apply]
    exact Submodule.zero_mem _

theorem stationForceLow (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {H : Hilbert} (S : Sectors H)
      {f : Amp}, Amplitude f → ∀ {A : Spectrum H},
      Stone A (fun t : ℝ => S.displacement (t • f)) →
      ∀ v ∈ orderedLow S n, ∃ z, Graph A.operator v z ∧
        z ∈ orderedLow S (n+1) ∧ ‖z‖ ≤ C * normAmp f * ‖v‖ := by
  let C := ∑ m ∈ Finset.range (n+1), (liftBound 1 0 m + liftBound 0 1 m)
  refine ⟨C, Finset.sum_nonneg (fun m _ =>
    add_nonneg (liftBound_nonneg 1 0 m) (liftBound_nonneg 0 1 m)), ?_⟩
  intro H S f hf A hA v hv
  let a := orderedCount S 1 (S.expVec f)
  have ha : orderedCount S 1 a = a := by
    dsimp only [a]
    rw [orderedCount_count, ite_eq_left rfl]
  have hnorm : ‖a‖ = normAmp f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    have hinner : ⟪a,a⟫_ℂ = pairAmp f f := calc
      _ = ⟪S.expVec f,a⟫_ℂ := by
        change ⟪orderedCount S 1 (S.expVec f),a⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, ha]
      _ = _ := singleCountPair S hf hf
    calc
      ‖a‖ ^ 2 = (⟪a,a⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) a
      _ = (normAmp f) ^ 2 := by
        rw [hinner, pair_norm_sq hf, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hvac : ‖S.vac‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)).mp
    calc
      ‖S.vac‖ ^ 2 = (⟪S.vac,S.vac⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) S.vac
      _ = 1 ^ 2 := by rw [S.vac_unit]; norm_num
  have hleft (u : realFrameSpace) : ⟪orderedPower S 1 u,a⟫_ℂ = pairAmp (configuration u) f := by
    rw [orderedPower, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, ha]
    exact singleCountPair S hf (config_valid u)
  have hright (u : realFrameSpace) : ⟪a,orderedPower S 1 u⟫_ℂ = pairAmp f (configuration u) := by
    rw [← inner_conj_symm, hleft, pair_conj]
  let R : Op H := rankOne ℂ a S.vac
  let L : Op H := rankOne ℂ S.vac a
  have hR : ‖R‖ = normAmp f := by
    change ‖rankOne ℂ a S.vac‖ = _
    rw [norm_rankOne, hvac, mul_one, hnorm]
  have hL : ‖L‖ = normAmp f := by
    change ‖rankOne ℂ S.vac a‖ = _
    rw [norm_rankOne, hvac, one_mul, hnorm]
  let X : ℕ → Op H :=
    (-Complex.I) • (orderedLift S 1 0 R + (-1 : ℂ) • orderedLift S 0 1 L)
  have hX : OrderedExpansion S X
      (fun u b => -Complex.I * (pairAmp (configuration u) f - pairAmp f (configuration b))) := by
    have h₁ := orderedLift_expansion S (r := 1) (by decide) 0 R
    have h₂ := orderedLift_expansion S (r := 0) (by decide) 1 L
    simpa only [X, R, L, inner_right_rankOne_apply, orderedPower_zero, S.vac_unit,
      mul_one, one_mul, hleft, hright, neg_one_mul, ← sub_eq_add_neg] using
      (h₁.add (h₂.smul (-1))).smul (-Complex.I)
  have hGraph : Graph A.operator v (orderedAct X n v) := by
    apply hX.graph ?_ hv
    intro b
    obtain ⟨y, hy, hs⟩ := QG.Scalar.Fields.ordinary_graph S hf (config_valid b) hA
    exact ⟨y, hy, fun u => by rw [hs (config_valid u), config_pair]⟩
  have hXlow (m : ℕ) : X m v ∈ orderedLow S (m+1) := by
    change (-Complex.I) • (orderedLift S 1 0 R m v + (-1 : ℂ) • orderedLift S 0 1 L m v) ∈ _
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (liftLow S 1 0 m le_rfl R v)
      (Submodule.smul_mem _ _ (liftLow S 0 1 m (Nat.zero_le _) L v)))
  have hLow : orderedAct X n v ∈ orderedLow S (n+1) := by
    rw [orderedAct, sum_apply]
    refine Submodule.sum_mem _ fun m hm => ?_
    exact orderedLow_mono S (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) (hXlow m)
  have hXnorm (m : ℕ) : ‖X m‖ ≤ (liftBound 1 0 m + liftBound 0 1 m) * normAmp f := by
    change ‖(-Complex.I) • (orderedLift S 1 0 R m + (-1 : ℂ) • orderedLift S 0 1 L m)‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hR]
      exact liftNorm S 1 0 m R
    · rw [norm_smul, norm_neg, norm_one, one_mul, ← hL]
      exact liftNorm S 0 1 m L
  have hBound : ‖orderedAct X n‖ ≤ C * normAmp f := by
    change ‖∑ m ∈ Finset.range (n+1), X m‖ ≤ C * normAmp f
    unfold C
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hXnorm m)
  exact ⟨orderedAct X n v, hGraph, hLow,
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))⟩

end QG.Scalar.Measurements.Stations
