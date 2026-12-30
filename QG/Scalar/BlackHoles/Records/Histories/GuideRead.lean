import QG.Scalar.BlackHoles.Records.Histories.OffsetGuide
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! Old subalgebra and exact number readings of the installed guide columns. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition Canonical.BodyLaunch
open Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {M : Hilbert} {ε : ℝ} (D : Receiver t L P) (oldInput : Iso M (OldRegister D))

theorem guideEmbed_old (π : Path t) (T : Op (OldRegister D)) :
    isometry (guideEmbed D π) ((canonicalMarginals P).read D.old T) = T := by
  apply op_ext_ket (ι := OldString D)
  intro a b
  have he : identical P D.oldᶜ (guideString D π a) (guideString D π b) := by
    intro j hj
    simp only [guideString,dite_eq_right (Finset.mem_compl.mp hj)]
  let X := (canonicalMarginals P).read D.old T
  change ⟪ket a,sandwich (guideEmbed D π).toContinuousLinearMap X (ket b)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪guideEmbed D π (ket a), X (guideEmbed D π (ket b))⟫_ℂ = _
  rw [guideEmbed_ket,guideEmbed_ket,read_entry,ite_eq_left he]
  change ⟪ket (oldPart D (guideString D π a)), T (ket (oldPart D (guideString D π b)))⟫_ℂ = _
  rw [oldPart_guideString,oldPart_guideString]

theorem guideFromOld_old (π τ : Path t) (v w : M.E) (T : Op P.H) :
    ⟪guideFromOld D oldInput π v,T (guideFromOld D oldInput π w)⟫_ℂ =
      ⟪guideFromOld D oldInput τ v,T (guideFromOld D oldInput τ w)⟫_ℂ ∨
      T ∉ P.algebra D.old := by
  by_cases ht : T ∈ P.algebra D.old
  · left
    rw [← tape_left] at ht
    obtain ⟨X,rfl⟩ := ht
    have he (p : Path t) :
        ⟪guideFromOld D oldInput p v,(tapeSplit P D.old).left.pull X
          (guideFromOld D oldInput p w)⟫_ℂ = ⟪oldInput v,X (oldInput w)⟫_ℂ := by
      conv_rhs => rw [← guideEmbed_old D p X]
      exact (sandwichEntry (guideEmbed D p).toContinuousLinearMap _ _ _).symm
    exact (he π).trans (he τ).symm
  · exact Or.inr ht

theorem letter_units {π : Path t} {b : P.String} (hb : letter D π b) (u : t.Port) :
    Driven.units D b u = (π u).val := by
  unfold Driven.units
  unfold letter at hb
  simp only [hb,Fin.val_eq_zero_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable (W : Window D ε)

theorem offsetGuide_number (ρ : ℝ) (π : Path t) (v : M.E) (b : P.String)
    (hb : ⟪ket b,offsetGuide D oldInput W ρ π v⟫_ℂ ≠ 0) (u : t.Port) :
    Driven.units D b u = (π u).val := by
  by_cases hρ : ρ ≠ 0 ∧ ρ ∈ Set.Icc (-width R) (width R)
  · rw [offsetGuide_coeff D oldInput W hρ.2 hρ.1] at hb
    exact guideOffset_coefficient_support D (left_ne_zero_of_mul hb) u
  · rw [offsetGuide,dite_eq_right hρ,guideFromOld_coeff] at hb
    exact letter_units D (by by_contra hn; exact hb (ite_eq_right hn)) u

theorem offsetGuide_orthogonal (ρ : ℝ) (π τ : Path t) (v w : M.E) :
    ⟪offsetGuide D oldInput W ρ π v,offsetGuide D oldInput W ρ τ w⟫_ℂ =
      if π = τ then ⟪v,w⟫_ℂ else 0 := by
  by_cases h : π = τ
  · subst τ
    simp
  rw [ite_eq_right h]
  apply inner_eq_zero_of_ket_support
  intro b
  by_contra! hn
  exact h (funext fun u => Fin.ext ((offsetGuide_number D oldInput W ρ π v b hn.1 u).symm.trans
    (offsetGuide_number D oldInput W ρ τ w b hn.2 u)))

end QG.Scalar.Records
