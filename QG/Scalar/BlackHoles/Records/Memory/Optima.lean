import QG.ScalarModel.BlackHoles.Storage
import QG.Scalar.BlackHoles.Records.Memory.Stability
import QG.Scalar.BlackHoles.Records.Memory.Choi
import QG.Witness.Amplification

/-! Complete-error stability of optimal qubit recovery and the Bell score. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {H : Hilbert}

theorem qubitBell_norm : ‖bellVector (Fin 2)‖ = 1 := by
  have ht := (bellDensity (Fin 2)).trace_one.tsum_eq
  rw [tsum_eq_single 0] at ht
  · change ‖(if (0 : ℕ) = 0 then bellVector (Fin 2) else 0)‖ ^ 2 = 1 at ht
    rw [ite_eq_left rfl] at ht
    nlinarith [norm_nonneg (bellVector (Fin 2))]
  · intro n hn
    change ‖(if n = 0 then bellVector (Fin 2) else 0)‖ ^ 2 = 0
    simp [hn]

/-- Orthogonal projection onto the normalized qubit Bell vector. -/
def qubitBellProjection : Op (joint Qubit (Fin 2)) :=
  InnerProductSpace.rankOne ℂ (bellVector (Fin 2)) (bellVector (Fin 2))

/-- The Bell-line probability of a joint qubit output and its idle. -/
def bellTest (σ : Density (Idle Qubit (Fin 2))) : ℝ :=
  (σ.read qubitBellProjection).re

private def bellReflection : Op (joint Qubit (Fin 2)) :=
  (2 : ℂ) • qubitBellProjection - 1

private theorem bellReflection_norm_le : ‖bellReflection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have h (v : Idle Qubit (Fin 2)) :
      bellReflection v = (ℂ ∙ bellVector (Fin 2)).reflection v := by
    rw [Submodule.reflection_singleton_apply, qubitBell_norm]
    change (2 : ℂ) • (InnerProductSpace.rankOne ℂ (bellVector (Fin 2)) (bellVector (Fin 2)) v) - v =
      (2 : ℕ) • (⟪bellVector (Fin 2), v⟫_ℂ / ((1 : ℝ) : ℂ) ^ 2) • bellVector (Fin 2) - v
    simp only [InnerProductSpace.rankOne_apply, Complex.ofReal_one, one_pow, div_one, two_smul]
  rw [h, LinearIsometryEquiv.norm_map]

private theorem bellReflection_read (σ : Density (Idle Qubit (Fin 2))) :
    (σ.read bellReflection).re = 2 * bellTest σ - 1 := by
  change (readFunctional (H := joint Qubit (Fin 2)) σ bellReflection).re = _
  rw [bellReflection, map_sub]
  change (σ.read ((2 : ℂ) • qubitBellProjection) - σ.read 1).re = _
  rw [readScale σ, readOne (H := joint Qubit (Fin 2)), Complex.sub_re]
  simp [bellTest, Complex.mul_re]

theorem bellTest_bellDensity : bellTest (bellDensity (Fin 2)) = 1 := by
  have h := pureRead (H := joint Qubit (Fin 2)) _ qubitBell_norm qubitBellProjection
  change (bellDensity (Fin 2)).read qubitBellProjection = _ at h
  rw [bellTest, h]
  simp only [qubitBellProjection, InnerProductSpace.rankOne_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, qubitBell_norm, RCLike.ofReal_one, one_pow, one_mul, Complex.one_re]

/-- A common Bell-line test costs half the unhalved predual distance. -/
theorem bellTest_distance (σ τ : Density (Idle Qubit (Fin 2))) :
    |bellTest σ - bellTest τ| ≤ predual σ τ / 2 := by
  have h := (Complex.abs_re_le_norm (σ.read bellReflection - τ.read bellReflection)).trans
    (le_csSup (unitBound σ τ) ⟨bellReflection, Set.mem_univ _, bellReflection_norm_le, rfl⟩)
  rw [Complex.sub_re, bellReflection_read, bellReflection_read,
    show 2 * bellTest σ - 1 - (2 * bellTest τ - 1) = 2 * (bellTest σ - bellTest τ) by ring,
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h
  change 2 * |bellTest σ - bellTest τ| ≤ predual σ τ at h
  linarith

private def qubitIdentity : Channel Qubit Qubit :=
  inclusionChannel (LinearIsometry.id : Iso Qubit Qubit)

private theorem qubitIdentity_pull (T : Op Qubit) :
    qubitIdentity.pull T = T := by
  simp only [qubitIdentity, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  apply operatorDiag
  intro x
  exact sandwichEntry (H := Qubit) (K := Qubit) _ _ _ _

/-- A fixed decoder's Bell failure gives a lower bound on its complete error. -/
theorem decoder_bell_bound (A : Channel Qubit H) (D : Channel H Qubit)
    {δ : ℝ} {σ : Density (Idle Qubit (Fin 2))}
    (he : ErrorLE (A.pull ∘ D.pull) (identityOp Qubit) δ Set.univ)
    (hσ : Applies (postChannel A D) (bellDensity (Fin 2)) σ) :
    2 * (1 - bellTest σ) ≤ δ := by
  obtain ⟨X, Y, hp, hXY⟩ := he
  have hX : X = postChannel A D := channel_eq_of_pull_eq fun T => (hp T).1.symm
  have hY : Y = qubitIdentity := channel_eq_of_pull_eq fun T =>
    (hp T).2.symm.trans (qubitIdentity_pull T).symm
  subst X
  subst Y
  have hId : Applies qubitIdentity (bellDensity (Fin 2)) (bellDensity (Fin 2)) := by
    intro i j T
    rw [qubitIdentity_pull]
  obtain ⟨ρ, hm⟩ := marginalExists (bellDensity (Fin 2))
  have hd := (le_completeError (Set.mem_univ ρ) hm hσ hId).trans hXY
  have hp := (bellTest_distance σ (bellDensity (Fin 2))).trans
    (div_le_div_of_nonneg_right hd zero_le_two)
  rw [bellTest_bellDensity] at hp
  linarith [neg_le_abs (bellTest σ - 1)]

private def bellValues (A : Channel Qubit H) : Set ℝ :=
  {p | ∃ (D : Channel H Qubit) (Q : Channel Qubit Qubit),
    Accessible Set.univ D.pull ∧ (∀ T, Q.pull T = A.pull (D.pull T)) ∧
    ∃ v : Idle Qubit (Fin 2), ∃ hv : ‖v‖ = 1, (∀ j, v j = (Real.sqrt 2)⁻¹ • ket j) ∧
      ∃ σ, Applies Q (Density.pure v hv) σ ∧ p = (σ.read (InnerProductSpace.rankOne ℂ v v)).re}

private theorem bellValues_bddAbove (A : Channel Qubit H) : BddAbove (bellValues A) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨_, _, _, _, v, hv, _, σ, _, rfl⟩
  exact (Complex.re_le_norm _).trans ((readBound σ _).trans_eq
    (by rw [InnerProductSpace.norm_rankOne, hv, one_mul]))

private theorem bellTest_mem (A : Channel Qubit H) (D : Channel H Qubit)
    {σ : Density (Idle Qubit (Fin 2))} (hσ : Applies (postChannel A D) (bellDensity (Fin 2)) σ) :
    bellTest σ ∈ bellValues A :=
  ⟨D, postChannel A D, fun _ => Set.mem_univ _, postChannel_pull A D,
    bellVector (Fin 2), qubitBell_norm,
    fun j => by simpa only [Fintype.card_fin, Nat.cast_ofNat] using bellVector_apply (Fin 2) j,
    σ, hσ, rfl⟩

theorem bellTest_le_bellChance (A : Channel Qubit H) (D : Channel H Qubit)
    {σ : Density (Idle Qubit (Fin 2))} (hσ : Applies (postChannel A D) (bellDensity (Fin 2)) σ) :
    bellTest σ ≤ BH.bellChance A.pull Set.univ :=
  le_csSup (bellValues_bddAbove A) (bellTest_mem A D hσ)

private def prepareDecoder (H : Hilbert) : Channel H Qubit :=
  prepare H (stateAt (0 : Fin 2))

private theorem bellValues_nonempty (A : Channel Qubit H) : (bellValues A).Nonempty := by
  obtain ⟨σ, hσ, _⟩ := extendedState (postChannel A (prepareDecoder H)) (bellDensity (Fin 2))
  exact ⟨_, bellTest_mem A (prepareDecoder H) hσ⟩

private def recoveryBudgets (A : Channel Qubit H) : Set ℝ :=
  {δ | 0 ≤ δ ∧ RecoverOn A.pull Set.univ δ}

private theorem recoveryBudgets_bddBelow (A : Channel Qubit H) : BddBelow (recoveryBudgets A) :=
  ⟨0, fun _ h => h.1⟩

private theorem recoveryBudgets_nonempty (A : Channel Qubit H) : (recoveryBudgets A).Nonempty := by
  let D := prepareDecoder H
  refine ⟨completeError (postChannel A D) qubitIdentity Set.univ,
    completeError_nonneg _ _ _, ⟨A, fun _ => rfl⟩, D, fun _ => Set.mem_univ _, ?_⟩
  exact ⟨postChannel A D, qubitIdentity, fun T => ⟨rfl, (qubitIdentity_pull T).symm⟩, le_rfl⟩

theorem bestError_le_decoder (A : Channel Qubit H) (D : Channel H Qubit) {δ : ℝ}
    (h : ErrorLE (A.pull ∘ D.pull) (identityOp Qubit) δ Set.univ) :
    BH.bestError A.pull Set.univ ≤ δ := by
  have hδ : 0 ≤ δ := by
    obtain ⟨X, Y, _, he⟩ := h
    exact (completeError_nonneg X Y Set.univ).trans he
  exact csInf_le (recoveryBudgets_bddBelow A)
    ⟨hδ, ⟨A, fun _ => rfl⟩, D, fun _ => Set.mem_univ _, h⟩

theorem bestError_bell (A : Channel Qubit H) :
    2 * (1 - BH.bellChance A.pull Set.univ) ≤ BH.bestError A.pull Set.univ := by
  apply le_csInf (recoveryBudgets_nonempty A)
  rintro δ ⟨_, _, D, _, hD⟩
  obtain ⟨σ, hσ, _⟩ := extendedState (postChannel A D) (bellDensity (Fin 2))
  linarith [decoder_bell_bound A D hD hσ, bellTest_le_bellChance A D hσ]

private theorem bestError_le_add (A B : Channel Qubit H) :
    BH.bestError A.pull Set.univ ≤ completeError A B Set.univ + BH.bestError B.pull Set.univ := by
  change BH.bestError A.pull Set.univ ≤ completeError A B Set.univ + sInf (recoveryBudgets B)
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_csInf (recoveryBudgets_nonempty B)
  rintro ε ⟨_, _, D, _, hD⟩
  have hAB : ErrorLE A.pull B.pull (completeError A B Set.univ) Set.univ :=
    ⟨A, B, fun _ => ⟨rfl, rfl⟩, le_rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  exact bestError_le_decoder A D (ErrorLE_triangle (ErrorLE_post D hAB) hD)

theorem bestError_stability (A B : Channel Qubit H) :
    |BH.bestError A.pull Set.univ - BH.bestError B.pull Set.univ| ≤ completeError A B Set.univ := by
  have h := bestError_le_add A B
  have h' := bestError_le_add B A
  rw [completeError_symm B A] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem bellChance_le_add (A B : Channel Qubit H) :
    BH.bellChance A.pull Set.univ ≤ BH.bellChance B.pull Set.univ + completeError A B Set.univ / 2 := by
  apply csSup_le (bellValues_nonempty A)
  rintro _ ⟨D, Q, _, hQ, v, hv, he, σ, hσ, rfl⟩
  have hv' : v = bellVector (Fin 2) := by
    apply lp.ext
    funext j
    exact (he j).trans (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      (bellVector_apply (Fin 2) j).symm)
  subst v
  have hQ' : Q = postChannel A D := channel_eq_of_pull_eq hQ
  subst Q
  obtain ⟨τ, hτ, _⟩ := extendedState (postChannel B D) (bellDensity (Fin 2))
  obtain ⟨ρ, hm⟩ := marginalExists (bellDensity (Fin 2))
  have hd := (le_completeError (Set.mem_univ ρ) hm hσ hτ).trans (completeError_post A B D Set.univ)
  have ht := (bellTest_distance σ τ).trans (div_le_div_of_nonneg_right hd zero_le_two)
  change bellTest σ ≤ _
  linarith [le_abs_self (bellTest σ - bellTest τ), bellTest_le_bellChance B D hτ]

theorem bellChance_stability (A B : Channel Qubit H) :
    |BH.bellChance A.pull Set.univ - BH.bellChance B.pull Set.univ| ≤ completeError A B Set.univ / 2 := by
  have h := bellChance_le_add A B
  have h' := bellChance_le_add B A
  rw [completeError_symm B A] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end QG.Scalar.Records
