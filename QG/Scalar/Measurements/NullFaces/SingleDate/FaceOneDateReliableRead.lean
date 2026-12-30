import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRankConverse
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression
import QG.Scalar.BlackHoles.Records.Memory.Stability
import QG.Scalar.BlackHoles.Records.Memory.Units

/-! The reliable classical or quantum decoder on the original mean input. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression
open private finiteNormalMixture normalPull_positive from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness

variable {H A K : Hilbert} {M : Algebra H} {n d : ℕ}

private theorem basis_reflection_norm (i : Fin n) : ‖(2 : ℂ) • diag i - 1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have he : (((2 : ℂ) • diag i - 1) : Op (Dits n)) v = (ℂ ∙ ket i).reflection v := by
    rw [Submodule.reflection_singleton_apply, show ‖(ket i : (Dits n).E)‖ = 1 from
      (EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one i]
    change (2 : ℂ) • InnerProductSpace.rankOne ℂ (ket i) (ket i) v - v =
      (2 : ℕ) • (⟪ket i, v⟫_ℂ / ((1 : ℝ) : ℂ) ^ 2) • ket i - v
    simp only [InnerProductSpace.rankOne_apply, Complex.ofReal_one, one_pow, div_one, two_smul]
  rw [he, LinearIsometryEquiv.norm_map, one_mul]

private theorem basis_reflection_read (i : Fin n) (σ : State (Dits n)) :
    (σ.read ((2 : ℂ) • diag i - 1)).re = 2 * probability σ (diag i) - 1 := by
  change (readFunctional σ ((2 : ℂ) • diag i - 1)).re = _
  rw [map_sub]
  change (σ.read ((2 : ℂ) • diag i) - σ.read 1).re = _
  rw [readScale σ, readOne (H := Dits n)]
  simp [probability, Complex.sub_re, Complex.mul_re]

/-- The original basis test on a recovered letter uses half the
unhalved complete error. -/
theorem oneDateBasis_read_of_error (C : Channel (Dits n) H) (D : Channel H (Dits n))
    {ε : ℝ} (h : ErrorLE (C.pull ∘ D.pull) (identityOp (Dits n)) ε) (i : Fin n) :
    1 - ε / 2 ≤ probability (pushed C (stateAt i)) (D.pull (diag i)) := by
  let σ := pushed (postChannel C D) (stateAt i)
  have hσ : Reduced (C.pull ∘ D.pull) (stateAt i) σ := by
    intro B
    rw [pushed_reduced, postChannel_pull]
    rfl
  have h₀ : Reduced (identityOp (Dits n)) (stateAt i) (stateAt i) := fun _ => rfl
  have hdist := predual_of_error h (Set.mem_univ (stateAt i)) hσ h₀
  let B : Op (Dits n) := (2 : ℂ) • diag i - 1
  have he := predualBound σ (stateAt i) (M := 1) one_pos (basis_reflection_norm i)
  rw [one_mul] at he
  have hTest := (Complex.abs_re_le_norm (σ.read B - (stateAt i).read B)).trans (he.trans hdist)
  have hOne : probability (stateAt i) (diag i) = 1 := by
    change ((stateAt i).read (diag i)).re = _
    rw [show (stateAt i).read (diag i) = ev (ket i) (diag i) from
      pureRead (H := Dits n) (ket i) ((EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one i) _]
    change (⟪ket i, mu i i (ket i)⟫_ℂ).re = _
    rw [ketEntry]
    simp
  change |(σ.read ((2 : ℂ) • diag i - 1) - (stateAt i).read ((2 : ℂ) • diag i - 1)).re| ≤ ε at hTest
  rw [Complex.sub_re, basis_reflection_read, basis_reflection_read, hOne] at hTest
  have hLow := (abs_le.mp hTest).1
  have hSuccess : probability σ (diag i) = probability (pushed C (stateAt i)) (D.pull (diag i)) :=
    congrArg Complex.re ((hσ (diag i)).trans ((pushed_reduced C (stateAt i) (D.pull (diag i))).symm))
  rw [← hSuccess]
  linarith

/-- Keep the same accessible read in the classical case, and read a
basis through the same accessible recovery channel in the quantum case. -/
theorem oneDateReliable_basisMeasurement (C : Channel (Dits n) H)
    {qu : Bool} {ε : ℝ} (hn : 0 < n) (h : reliable C.pull M qu ε) :
    ∃ D : Measurement H M n,
      1 - ε / 2 ≤ (∑ i, probability (pushed C (stateAt i)) (D.effect i)) / n := by
  cases qu
  · obtain ⟨p, hSucc, D, rfl⟩ := h.2
    refine ⟨D, ?_⟩
    have hs (i : Fin n) : probability (pushed C (stateAt i)) (D.effect i) =
        probability (stateAt i) (C.pull (D.effect i)) :=
      congrArg Complex.re (pushed_reduced C (stateAt i) (D.effect i))
    simp_rw [hs]
    exact hSucc
  · obtain ⟨_, R, hR, he⟩ := h.2
    refine ⟨nativeLabelMeasurement R hR, (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_⟩
    calc
      _ = ∑ _i : Fin n, (1 - ε / 2) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => oneDateBasis_read_of_error C R he i

private theorem uniform_normal_input (hn : 0 < n) :
    ∃ ρ : State (Dits n), maximallyMixed ρ ∧
      mixture (fun _ => (1 / (n : ℝ))) (fun i : Fin n => stateAt i) ρ := by
  obtain ⟨ρ, hρ⟩ := finiteNormalMixture (fun i : Fin n => stateAt i) (fun _ => 1 / (n : ℝ))
    (fun _ => by positivity) (by simp [Nat.cast_ne_zero.mpr hn.ne'])
  refine ⟨ρ, fun i j => ?_, hρ⟩
  rw [hρ.2.2]
  have hk (k : Fin n) : (stateAt k).read (mu i j) = if k = i ∧ k = j then 1 else 0 := by
    rw [show (stateAt k).read (mu i j) = ev (ket k) (mu i j) from
      pureRead (H := Dits n) (ket k) ((EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one k) _]
    unfold ev
    rw [ketEntry]
    split <;> simp_all
  simp_rw [hk, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst j
    simp [one_div]
  · have hzero (k : Fin n) : ¬ (k = i ∧ k = j) := fun h' => hij (h'.1.symm.trans h'.2)
    simp [hzero, hij]

/-- A containment inclusion sends the original POVM to the retained
factor via an actual unital partial expectation, with unchanged reads. -/
def oneDateContainingMeasurement (J : Split A K H) (blank : State K)
    (D : Measurement H M n) : Measurement A Set.univ n where
  effect i := (partialExpectation J blank).pull (D.effect i)
  positive i := normalPull_positive (partialExpectation J blank).toOperation (D.positive i)
  complete := by rw [← map_sum, D.complete, Channel.total]
  access _ := Set.mem_univ _

theorem oneDateContainingMeasurement_pull (J : Split A K H) (blank : State K)
    (D : Measurement H M n) (hM : M ⊆ Set.range J.left.pull) (i : Fin n) :
    J.left.pull ((oneDateContainingMeasurement J blank D).effect i) = D.effect i := by
  obtain ⟨T, hT⟩ := hM (D.access i)
  have h := (blankFresh J blank).2 T 1
  rw [J.right.total, mul_one, readOne (H := K), one_smul] at h
  change J.left.pull ((partialExpectation J blank).pull (D.effect i)) = D.effect i
  rw [← hT, h]

/-- The rank bound on the original paid code, for either reliability convention.
A lift of its finite POVM gives the same probabilities on the normal
containing reduction. The cutoff acts on the exact uniform mean. -/
theorem oneDatePaid_log_le_of_factorRank {c : Constants} (x : Realized c)
    {M : Algebra x.H} {qu : Bool} {m ε s r : ℝ} (hp : paid x M qu false m ε s)
    (G : Channel x.H A)
    (hLift : ∀ {k : ℕ} (D : Measurement x.H M k),
      ∃ E : Measurement A Set.univ k, ∀ i, G.pull (E.effect i) = D.effect i)
    (V : Iso (Dits d) A) (hr : 0 ≤ r) (hgap : r < 1 - ε / 2)
    (hCut : ∀ ω : State x.H, MeanBound ω x.D.energy (m * c.mass) →
      probability (pushed G ω) (1 - projector V) ≤ r) :
    s ≤ Real.log d - 2 * Real.log (Real.sqrt (1 - ε / 2) - Real.sqrt r) := by
  obtain ⟨n, hn, rfl, C, hC, hPay⟩ := hp
  obtain ⟨ρ, hMixed, hAvg⟩ := uniform_normal_input hn
  obtain ⟨ω, hω, hPrice⟩ := hPay ρ (Or.inr hMixed)
  obtain ⟨D, hD⟩ := oneDateReliable_basisMeasurement C hn hC
  obtain ⟨E, hE⟩ := hLift D
  let τ (i : Fin n) := pushed G (pushed C (stateAt i))
  have hSucc (i : Fin n) : probability (τ i) (E.effect i) =
      probability (pushed C (stateAt i)) (D.effect i) := by
    change ((pushed G (pushed C (stateAt i))).read (E.effect i)).re = _
    rw [pushed_reduced G (pushed C (stateAt i)) (E.effect i), hE i]
    rfl
  have hTail (B : Op A) : probability (pushed G ω) B =
      (∑ i, probability (τ i) B) / n := by
    change ((pushed G ω).read B).re = _
    rw [pushed_reduced, hω, hAvg.2.2, Complex.re_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change (((((1 / (n : ℝ)) : ℝ) : ℂ) * (stateAt i).read (C.pull (G.pull B))).re) =
      ((pushed G (pushed C (stateAt i))).read B).re / n
    rw [pushed_reduced, pushed_reduced]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      one_div, inv_mul_eq_div]
  exact oneDateReliable_log_le_of_rank E V τ hn hr hgap
    (by simpa only [hSucc] using hD) (by rw [← hTail]; exact hCut ω hPrice)

/-- On a containing split of the original field, the same effects lift
by the unital remainder expectation. -/
theorem oneDatePaid_log_le_of_containingRank {c : Constants} (x : Realized c)
    {M : Algebra x.H} {qu : Bool} {m ε s r : ℝ} (hp : paid x M qu false m ε s)
    (J : Split A K x.H) (blank : State K) (hM : M ⊆ Set.range J.left.pull)
    (V : Iso (Dits d) A) (hr : 0 ≤ r) (hgap : r < 1 - ε / 2)
    (hCut : ∀ ω : State x.H, MeanBound ω x.D.energy (m * c.mass) →
      probability (pushed J.left ω) (1 - projector V) ≤ r) :
    s ≤ Real.log d - 2 * Real.log (Real.sqrt (1 - ε / 2) - Real.sqrt r) :=
  oneDatePaid_log_le_of_factorRank x hp J.left
    (fun D => ⟨oneDateContainingMeasurement J blank D, oneDateContainingMeasurement_pull J blank D hM⟩)
    V hr hgap hCut

end QG.Scalar.Laboratory
