import QG.Scalar.BlackHoles.Records.Memory.Optima
import QG.Scalar.BlackHoles.Records.Memory.ChoiEntries
import QG.Recognition.Preparation

/-! Bell scores of replacement channels and their mixtures with arbitrary channels. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {H : Hilbert}

private def diagonalBellBasis (i : Fin 2) : Idle Qubit (Fin 2) := choiBasis (Fin 2) (Fin 2) (i, i)

private theorem bellProjection_sum :
    (2 : ℂ) • qubitBellProjection =
      ∑ i : Fin 2, ∑ j : Fin 2, outer (H := joint Qubit (Fin 2)) (K := joint Qubit (Fin 2))
        (diagonalBellBasis i) (diagonalBellBasis j) := by
  let v := bellVector (Fin 2)
  let s : ℝ := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs' : (s : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, show s ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    norm_num
  have hv : (s : ℂ) • v = ∑ i : Fin 2, diagonalBellBasis i := by
    apply lp.ext
    funext k
    have he : (∑ i : Fin 2, diagonalBellBasis i) k = ket k := by
      simp only [diagonalBellBasis, choiBasis_apply, lp.coeFn_sum, Finset.sum_apply, idleAxis,
        lp.singleContinuousLinearMap_apply, lp.single_apply, Pi.single_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro hk
        exact (hk (Finset.mem_univ _)).elim
    change (s : ℂ) • v k = _
    rw [he, show v k = s⁻¹ • ket k from by
      simpa only [s, v, Fintype.card_fin, Nat.cast_ofNat] using bellVector_apply (Fin 2) k]
    rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  calc
    _ = InnerProductSpace.rankOne ℂ ((s : ℂ) • v) ((s : ℂ) • v) := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [smul_apply, qubitBellProjection, v, InnerProductSpace.rankOne_apply,
        inner_smul_left, Complex.conj_ofReal, smul_smul]
      congr 1
      linear_combination -⟪bellVector (Fin 2), z⟫_ℂ * hs'
    _ = _ := by
      rw [hv]
      apply ContinuousLinearMap.ext
      intro z
      simp only [outer, sum_apply, InnerProductSpace.rankOne_apply, sum_inner]
      rw [Finset.smul_sum]
      simp only [Finset.sum_smul]

/-- The qubit Bell score is the sum of the paired channel entries divided by four. -/
theorem bellTest_entries (Q : Channel Qubit Qubit) {σ : Density (Idle Qubit (Fin 2))}
    (hσ : Applies Q (bellDensity (Fin 2)) σ) :
    bellTest σ = (∑ i : Fin 2, ∑ j : Fin 2, ⟪ket i, Q.pull (mu i j) (ket j)⟫_ℂ).re / 4 := by
  let r := readFunctional (H := joint Qubit (Fin 2)) σ
  have ht : (∑ i : Fin 2, ∑ j : Fin 2, ⟪ket i, Q.pull (mu i j) (ket j)⟫_ℂ) =
      (4 : ℂ) * σ.read qubitBellProjection := by
    calc
      _ = ∑ i : Fin 2, ∑ j : Fin 2, (2 : ℂ) *
          σ.read (outer (H := joint Qubit (Fin 2)) (K := joint Qubit (Fin 2))
            (diagonalBellBasis i) (diagonalBellBasis j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simpa only [Fintype.card_fin, Nat.cast_ofNat, diagonalBellBasis] using choi_entry Q hσ i j i j
      _ = (2 : ℂ) * r (∑ i : Fin 2, ∑ j : Fin 2,
          outer (H := joint Qubit (Fin 2)) (K := joint Qubit (Fin 2))
            (diagonalBellBasis i) (diagonalBellBasis j)) := by
        simp only [map_sum, Finset.mul_sum]
        rfl
      _ = _ := by
        rw [← bellProjection_sum, map_smul]
        change (2 : ℂ) * (2 * σ.read qubitBellProjection) = _
        ring
  rw [ht, Complex.mul_re]
  norm_num [bellTest]

private theorem sum_diag :
    (∑ j : Fin 2, mu j j) = (1 : Op Qubit) := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [mu, outer, ket, sum_apply, InnerProductSpace.rankOne_apply, one_apply_eq_self] using
    (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr' x

/-- Every Bell output of a qubit replacement channel has success probability one quarter. -/
theorem bellTest_replacement (Q : Channel Qubit Qubit) {τ : State Qubit} (hQ : Replacement Q τ)
    {σ : Density (Idle Qubit (Fin 2))} (hσ : Applies Q (bellDensity (Fin 2)) σ) :
    bellTest σ = 1 / 4 := by
  rw [bellTest_entries Q hσ]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, ⟪ket i, Q.pull (mu i j) (ket j)⟫_ℂ) = 1 := by
    calc
      _ = ∑ i : Fin 2, ∑ j : Fin 2, if i = j then τ.read (mu i j) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hQ (mu i j), smul_apply, one_apply_eq_self, inner_smul_right, ket_inner]
        simp only [mul_ite, mul_one, mul_zero]
      _ = ∑ i : Fin 2, τ.read (mu i i) := by simp
      _ = τ.read 1 := by
        change (∑ i : Fin 2, readFunctional (H := Qubit) τ (mu i i)) = readFunctional (H := Qubit) τ 1
        rw [← map_sum, sum_diag]
      _ = 1 := readOne τ
  rw [hsum, Complex.one_re]

private theorem bellChance_le_forall_decoder (A : Channel Qubit H) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (D : Channel H Qubit) (σ : Density (Idle Qubit (Fin 2))),
      Applies (postChannel A D) (bellDensity (Fin 2)) σ → bellTest σ ≤ b) :
    BH.bellChance A.pull Set.univ ≤ b := by
  apply Real.sSup_le _ hb
  rintro _ ⟨D, Q, _, hQ, v, hv, he, σ, hσ, rfl⟩
  have hv' : v = bellVector (Fin 2) := by
    apply lp.ext
    funext j
    exact (he j).trans (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      (bellVector_apply (Fin 2) j).symm)
  subst v
  have hQ' : Q = postChannel A D := channel_eq_of_pull_eq hQ
  subst Q
  exact h D σ hσ

private theorem post_replacement (A : Channel Qubit H) {τ : State H} (hA : Replacement A τ)
    (D : Channel H Qubit) : ∃ ω : State Qubit, Replacement (postChannel A D) ω := by
  obtain ⟨ω, hω⟩ := channelState D τ
  exact ⟨ω, fun T => by rw [postChannel_pull, hA (D.pull T), hω T]⟩

/-- Optimizing over all decoders does not change the Bell score of replacement. -/
theorem bellChance_replacement (A : Channel Qubit H) {τ : State H} (hA : Replacement A τ) :
    BH.bellChance A.pull Set.univ = 1 / 4 := by
  apply le_antisymm
  · apply bellChance_le_forall_decoder A (by norm_num)
    intro D σ hσ
    obtain ⟨ω, hω⟩ := post_replacement A hA D
    exact (bellTest_replacement _ hω hσ).le
  · let D : Channel H Qubit := prepare H (stateAt (0 : Fin 2))
    obtain ⟨σ, hσ, _⟩ := extendedState (postChannel A D) (bellDensity (Fin 2))
    obtain ⟨ω, hω⟩ := post_replacement A hA D
    rw [← bellTest_replacement _ hω hσ]
    exact bellTest_le_bellChance A D hσ

private theorem bellTest_le_one (σ : Density (Idle Qubit (Fin 2))) : bellTest σ ≤ 1 := by
  have hv := qubitBell_norm
  exact (Complex.re_le_norm _).trans ((readBound σ qubitBellProjection).trans_eq
    (by rw [qubitBellProjection, InnerProductSpace.norm_rankOne, hv, one_mul]))

/-- The Bell score is affine in the pull of the decoded channel. -/
theorem bellTest_mixture (C A B : Channel Qubit Qubit) {p : ℝ}
    (h : ∀ T, C.pull T = (p : ℂ) • A.pull T + ((1 - p : ℝ) : ℂ) • B.pull T)
    {γ σ τ : Density (Idle Qubit (Fin 2))}
    (hC : Applies C (bellDensity (Fin 2)) γ) (hA : Applies A (bellDensity (Fin 2)) σ)
    (hB : Applies B (bellDensity (Fin 2)) τ) :
    bellTest γ = p * bellTest σ + (1 - p) * bellTest τ := by
  rw [bellTest_entries C hC, bellTest_entries A hA, bellTest_entries B hB]
  simp_rw [h, add_apply, smul_apply, inner_add_right, inner_smul_right]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- No decoder beats the weighted Bell scores of the two branches. -/
theorem bellChance_mixture_upper (C A B : Channel Qubit H) {τ : State H} (hB : Replacement B τ)
    {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ T, C.pull T = (p : ℂ) • A.pull T + ((1 - p : ℝ) : ℂ) • B.pull T) :
    BH.bellChance C.pull Set.univ ≤ (1 + 3 * p) / 4 := by
  apply bellChance_le_forall_decoder C (by positivity)
  intro D γ hγ
  obtain ⟨σ, hσ, _⟩ := extendedState (postChannel A D) (bellDensity (Fin 2))
  obtain ⟨υ, hυ, _⟩ := extendedState (postChannel B D) (bellDensity (Fin 2))
  obtain ⟨ω, hω⟩ := post_replacement B hB D
  have hmix (T : Op Qubit) : (postChannel C D).pull T =
      (p : ℂ) • (postChannel A D).pull T + ((1 - p : ℝ) : ℂ) • (postChannel B D).pull T :=
    h (D.pull T)
  rw [bellTest_mixture _ _ _ hmix hγ hσ hυ, bellTest_replacement _ hω hυ]
  linarith [mul_le_mul_of_nonneg_left (bellTest_le_one σ) hp]

end QG.Scalar.Records
