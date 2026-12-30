import QG.Scalar.Laboratory.Controls.LabIdealFlagChannel
import QG.Scalar.BlackHoles.Records.Memory.Stability

/-! The classical contact test on the original reached dated report. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness QG.Scalar.Records
open private recorded_injective stateAt_read from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

variable {H K : Hilbert} {I : Type} [Fintype I]

private theorem contactDiag_projection (i : I) : IsStarProjection (diag i) := by
  rw [isStarProjection_iff']
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have hi : ‖ket i‖ = 1 := (EuclideanSpace.basisFun I ℂ).norm_eq_one i
    simp [diag, mu, outer, InnerProductSpace.rankOne_apply, mul_apply_eq_comp, hi]
  · rw [ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne (ket i) (ket i)

private theorem contactProjection_read {ρ σ : State K} {P : Op K} {δ : ℝ}
    (h : predual ρ σ ≤ δ) (hP : IsStarProjection P) :
    |(ρ.read P - σ.read P).re| ≤ δ / 2 := by
  let A : Op K := P + P - 1
  have hA : star A * A = 1 := by
    have hId : P * P = P := hP.isIdempotentElem
    simp only [A, star_sub, star_add, star_one, hP.isSelfAdjoint.star_eq, sub_mul,
      mul_sub, add_mul, mul_add, one_mul, mul_one, hId]
    abel
  have hNorm : ‖A‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [pow_two, ← CStarRing.norm_star_mul_self, hA]
    simpa only [one_pow] using opNorm_le_bound (1 : Op K) zero_le_one (fun z => by simp)
  have hRead : ‖ρ.read A - σ.read A‖ ≤ δ :=
    (le_csSup (unitBound ρ σ) ⟨A, Set.mem_univ _, hNorm, rfl⟩).trans h
  have hDiff : (ρ.read A - σ.read A).re = 2 * (ρ.read P - σ.read P).re := by
    change (readFunctional ρ (P + P - 1) - readFunctional σ (P + P - 1)).re = _
    rw [map_sub, map_sub, map_add, map_add]
    change ((ρ.read P + ρ.read P - ρ.read 1) - (σ.read P + σ.read P - σ.read 1)).re = _
    simp only [readOne, Complex.sub_re, Complex.add_re, Complex.one_re]
    ring
  have hRe := (Complex.abs_re_le_norm (ρ.read A - σ.read A)).trans hRead
  rw [hDiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hRe
  linarith

private theorem sent_stateAt (b : Bool) (i : Fin 2) (A : Op (Register Lab.Letter)) :
    (stateAt i).read (sent b A) = (stateAt (letter b i)).read A := by
  rw [stateAt_read i (sent b A), stateAt_read (letter b i) A]
  have hEntry (u v : Fin 2) : ⟪ket i, mu u v (ket i)⟫_ℂ = if i = u ∧ i = v then 1 else 0 := by
    by_cases h : i = u ∧ i = v <;> simpa [h] using ketEntry u v i i
  simp only [ev, sent, isometryMatrix, sum_apply, inner_sum, smul_apply, inner_smul_right,
    hEntry, ite_and, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero]

private theorem basisWord_letter_Z (s : Program) (b : Bool) (hb : s.basis b = 0) (i : Fin 2) :
    basisWord s (letter b i) = ket (letter b i) := by
  have hL (r : Fin 4) : decoderVector (s.basis false) (letter b i).1 r =
      if (letter b i).1 = r then 1 else 0 := by
    cases b <;> simp [letter, decoderVector, hb]
  have hR (r : Fin 4) : decoderVector (s.basis true) (letter b i).2 r =
      if (letter b i).2 = r then 1 else 0 := by
    cases b <;> simp [letter, decoderVector, hb]
  unfold basisWord
  simp only [hL, hR]
  rw [Finset.sum_eq_single (letter b i)]
  · simp
  · intro a _ ha
    have h : ¬ ((letter b i).1 = a.1 ∧ (letter b i).2 = a.2) := fun h =>
      ha (Prod.ext h.1.symm h.2.symm)
    by_cases h₁ : (letter b i).1 = a.1 <;> by_cases h₂ : (letter b i).2 = a.2 <;>
      simp_all
  · simp

private theorem ideal_contact_diag (s : Program) (k : Use) (hWriter : s.writer = true)
    (hAccept : s.accept = true) (hReached : reached s = true) (hClassical : s.coherent = false)
    (hk : k ≠ .entry) (b : Bool) (hb : s.basis b = 0) :
    ideal s k (diag (recorded k (letter b 0))) = diag (letter b 0) := by
  simp only [ideal, hAccept, hReached, true_and, ite_true, idealWord, hWriter, not_true_eq_false,
    false_and, hClassical, Bool.false_eq_true, false_or, hk, ite_false]
  have hCoeff (l : Lab.Letter) : ev (ket (recorded k l)) (diag (recorded k (letter b 0))) =
      if l = letter b 0 then 1 else 0 := by
    change ⟪ket (recorded k l), mu (recorded k (letter b 0)) (recorded k (letter b 0))
      (ket (recorded k l))⟫_ℂ = _
    rw [ketEntry]
    by_cases h : l = letter b 0
    · simp [h]
    · simp [h, (recorded_injective k).ne h]
  simp only [hCoeff, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, basisWord_letter_Z s b hb]
  rfl

/-- The two computational letters are distinguished by the original
dated report effect with contrast at least `1 - δ`. The comparison uses
the frozen allowed-input promise, including the two literal pure inputs. -/
theorem labContactRead_classical_of_error (s : Program) (k : Use)
    (hWriter : s.writer = true) (hAccept : s.accept = true) (hReached : reached s = true)
    (hClassical : s.coherent = false) (hk : k ≠ .entry)
    {Φ : Pull (Register Lab.Letter) (Register Report)} {δ : ℝ}
    (h : ErrorLE Φ (ideal s k) δ allowed) : contactRead s Φ δ := by
  intro b
  simp only [hClassical, Bool.false_eq_true, ite_false]
  intro hb
  let P : Op (Register Report) := diag (recorded k (letter b 0))
  have hP : IsStarProjection P := contactDiag_projection _
  have hIdeal : ideal s k P = diag (letter b 0) :=
    ideal_contact_diag s k hWriter hAccept hReached hClassical hk b hb
  have hNe : letter b (1 : Fin 2) ≠ letter b (0 : Fin 2) := by cases b <;> decide
  have hReads (i : Fin 2) : (stateAt (letter b i)).read (ideal s k P) = if i = 0 then 1 else 0 := by
    rw [hIdeal, stateAt_read]
    change ⟪ket (letter b i), mu (letter b 0) (letter b 0) (ket (letter b i))⟫_ℂ = _
    rw [ketEntry]
    fin_cases i <;> simp [hNe]
  have hErr (i : Fin 2) :
      |((stateAt (letter b i)).read (Φ P) - (stateAt (letter b i)).read (ideal s k P)).re| ≤ δ / 2 := by
    have hChannels := h
    obtain ⟨C, D, hp, _⟩ := hChannels
    let ρ := stateAt (letter b i)
    have hρ : ρ ∈ allowed := Or.inr ⟨letter b i, fun _ => rfl⟩
    obtain ⟨u, hu⟩ := channelState C ρ
    obtain ⟨v, hv⟩ := channelState D ρ
    have hu' : Reduced Φ ρ u := fun B => by rw [(hp B).1, hu B]
    have hv' : Reduced (ideal s k) ρ v := fun B => by rw [(hp B).2, hv B]
    rw [← hu' P, ← hv' P]
    exact contactProjection_read (predual_of_error h hρ hu' hv') hP
  refine ⟨P, hP.nonneg, hP.le_one, ?_⟩
  change 1 - δ ≤ |((stateAt 0).read (sent b (Φ P)) - (stateAt 1).read (sent b (Φ P))).re|
  rw [sent_stateAt, sent_stateAt, Complex.sub_re]
  have h0 := (abs_le.mp (hErr 0)).1
  have h1 := (abs_le.mp (hErr 1)).2
  rw [hReads 0] at h0
  rw [hReads 1] at h1
  have hFin : (1 : Fin 2) ≠ 0 := by decide
  norm_num only [ite_true, ite_false, hFin, Complex.sub_re, Complex.one_re,
    Complex.zero_re] at h0 h1
  exact (by linarith : 1 - δ ≤ ((stateAt (letter b 0)).read (Φ P)).re -
    ((stateAt (letter b 1)).read (Φ P)).re).trans (le_abs_self _)

end QG.Scalar.Laboratory
