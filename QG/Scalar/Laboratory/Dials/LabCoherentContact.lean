import QG.Scalar.Laboratory.Controls.LabIdealFlagChannel
import QG.Scalar.Laboratory.Controls.LabContactDistance
import QG.ScalarModel.Laboratory

/-! The actual accepted coherent report is decoded on the original
single-qubit input inclusions and includes the full erasure register. -/

noncomputable section
open ContinuousLinearMap
open scoped Classical InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness QG.Scalar.Records
open private isoFromKet isoFromKet_ket inclusion_entry coherentWordIso
  from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

private theorem labContact_inclusion_pull {H K : Hilbert} (U : Iso H K) (T : Op K) :
    (inclusionChannel U).pull T = isometry U T := by
  change (sandwich U.toContinuousLinearMap + sandwich (0 : Between H K)) T = _
  rw [add_apply, sandwichZero, add_zero]
  rfl

private theorem labContact_letter_injective (b : Bool) : Function.Injective (letter b) := by
  intro i j h
  apply Fin.ext
  cases b
  · have h' := congrArg (fun l : ScalarModel.Lab.Letter => l.1.val) h
    simp only [letter, Bool.false_eq_true, ↓reduceIte] at h'
    omega
  · have h' := congrArg (fun l : ScalarModel.Lab.Letter => l.2.val) h
    simp only [letter, ↓reduceIte] at h'
    omega

private def labSentIso (b : Bool) : Iso Qubit (Register ScalarModel.Lab.Letter) :=
  isoFromKet (fun i => ket (letter b i))
    ((EuclideanSpace.basisFun ScalarModel.Lab.Letter ℂ).orthonormal.comp _ (labContact_letter_injective b))

private def labSuccessIso : Iso Qubit (Register (Option (Fin 2))) :=
  isoFromKet (fun i => ket (some i))
    ((EuclideanSpace.basisFun (Option (Fin 2)) ℂ).orthonormal.comp _ (Option.some_injective _))

private theorem labMatrixIso_pull {α : Type} [Fintype α] {H : Hilbert}
    (V : α → H.E) (hV : Orthonormal ℂ V) (B : Op H) :
    (inclusionChannel (isoFromKet V hV)).pull B = isometryMatrix V B := by
  conv_lhs => rw [expand_mu ((inclusionChannel (isoFromKet V hV)).pull B)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inclusion_entry, isoFromKet_ket, isoFromKet_ket]

private theorem labSentIso_pull (b : Bool) (B : Op (Register ScalarModel.Lab.Letter)) :
    (inclusionChannel (labSentIso b)).pull B = sent b B := labMatrixIso_pull _ _ _

private theorem labSuccessIso_pull (B : Op (Register (Option (Fin 2)))) :
    (inclusionChannel labSuccessIso).pull B = success B := labMatrixIso_pull _ _ _

private theorem labSentIso_allowed (b : Bool) (ρ : State Qubit) (τ : State (Register ScalarModel.Lab.Letter))
    (hτ : ∀ B, ρ.read ((inclusionChannel (labSentIso b)).pull B) = τ.read B) :
    τ ∈ allowed := by
  left
  rw [← hτ]
  suffices hp : (inclusionChannel (labSentIso b)).pull
      (∑ l : ScalarModel.Lab.Letter, if l.1 < 3 ∧ l.2 < 3 then diag l else 0) = 1 by
    rw [hp, readOne]
  apply op_ext_ket
  intro i j
  rw [inclusion_entry]
  have hi (i : Fin 2) : labSentIso b (ket i) = ket (letter b i) := isoFromKet_ket _ _ _
  rw [hi, hi, sum_apply, inner_sum]
  have hGate : (letter b j).1 < 3 ∧ (letter b j).2 < 3 := by
    have h₀ : (0 : Fin 4) < 3 := by decide
    have h₁ : (⟨j.val + 1, by omega⟩ : Fin 4) < 3 := by
      change j.val + 1 < 3
      omega
    cases b
    · exact ⟨h₁, h₀⟩
    · exact ⟨h₀, h₁⟩
  rw [Finset.sum_eq_single (letter b j)]
  · rw [ite_eq_left hGate, one_apply_eq_self]
    change ⟪ket (letter b i), mu (letter b j) (letter b j) (ket (letter b j))⟫_ℂ = _
    rw [ketEntry, ket_inner]
    by_cases hij : i = j
    · subst i; simp
    · have hne := (labContact_letter_injective b).ne hij
      simp [hij, hne]
  · intro l _ h
    split_ifs
    · change ⟪ket (letter b i), mu l l (ket (letter b j))⟫_ℂ = _
      rw [ketEntry]
      exact ite_eq_right (fun h' => h h'.2.symm)
    · rw [zero_apply, inner_zero_right]
  · simp

private theorem labContact_error_input {K : Hilbert} {Φ Ψ : Pull (Register ScalarModel.Lab.Letter) K}
    {δ : ℝ} (b : Bool) (h : ErrorLE Φ Ψ δ allowed) :
    ErrorLE (sent b ∘ Φ) (sent b ∘ Ψ) δ := by
  obtain ⟨A, B, hAB, hError⟩ := h
  let V := labSentIso b
  refine ⟨process A V, process B V, fun T => ?_, ?_⟩
  · change sent b (Φ T) = isometry V (A.pull T) ∧
      sent b (Ψ T) = isometry V (B.pull T)
    simp only [← labSentIso_pull, labContact_inclusion_pull, (hAB T).1, (hAB T).2, V, and_self]
  · apply Real.sSup_le _ ((completeError_nonneg _ _ _).trans hError)
    rintro _ ⟨R, hR, ρ, τ, _, hτ, σ, ω, hσ, hω, rfl⟩
    let : Countable R := hR
    obtain ⟨τ', hτ'⟩ := channelState (inclusionChannel V) τ
    have hMarg : HasMarginal (includeDensity V ρ) τ' := by
      intro P
      rw [← hτ' P, labContact_inclusion_pull, hτ]
      exact tsum_congr fun i => (includeBlocks V ρ i i P).symm
    refine (le_completeError (A := A) (B := B) (labSentIso_allowed b τ τ' hτ') hMarg ?_ ?_).trans hError
    · intro i j T
      rw [includeBlocks]
      exact hσ i j T
    · intro i j T
      rw [includeBlocks]
      exact hω i j T

/-- Complete comparison on the allowed main inputs supplies the full
coherent contact test with the same error, including the replacement
distance of the recovered qubit in the erased output register. -/
theorem labCoherent_contactRead {Φ : Pull (Register ScalarModel.Lab.Letter) (Register Report)}
    (s : Program) (k : Use) {δ : ℝ} (ha : s.accept) (hr : reached s)
    (hc : s.coherent) (hw : s.writer) (h : ErrorLE Φ (ideal s k) δ allowed) :
    contactRead s Φ δ := by
  intro b
  dsimp only
  rw [ite_eq_left hc]
  let U := coherentWordIso.comp (labSentIso b)
  let D := postChannel (inverseChannel U qubitMixed) (inclusionChannel labSuccessIso)
  have hIdeal (B : Op (Register Report)) :
      sent b (ideal s k B) = (inclusionChannel U).pull B := by
    rw [← labSentIso_pull, ideal, ite_eq_left ⟨ha, hr⟩, ← labIdealWordChannel_pull]
    have hWord : labIdealWordChannel s k = inclusionChannel coherentWordIso := by
      simp [labIdealWordChannel, hc, hw]
    rw [hWord]
    apply op_ext_ket
    intro i j
    rw [inclusion_entry, inclusion_entry, inclusion_entry]
    rfl
  have hExact : sent b ∘ ideal s k ∘ D.pull = success := by
    funext B
    simp only [Function.comp_apply, hIdeal, D, postChannel_pull, labContact_inclusion_pull,
      inverseChannel_left, ← labSuccessIso_pull]
  have hRead := ErrorLE_post D (labContact_error_input b h)
  change ErrorLE (sent b ∘ Φ ∘ D.pull) (sent b ∘ ideal s k ∘ D.pull) δ at hRead
  rw [hExact] at hRead
  obtain ⟨V, W, hVW, hDist⟩ := hRead
  have hW : W = inclusionChannel labSuccessIso :=
    channel_eq_of_pull_eq fun B => ((hVW B).2).symm.trans (labSuccessIso_pull B).symm
  subst W
  exact ⟨D, ⟨V, inclusionChannel labSuccessIso, hVW, hDist⟩,
    V, fun B => (hVW B).1.symm, labCoherentIso_replacementDistance_of_error _ V hDist⟩

end QG.Scalar.Laboratory
