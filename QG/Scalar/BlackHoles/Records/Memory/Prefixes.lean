import QG.Scalar.BlackHoles.Records.Memory.Tape
import QG.Witness.Processing

/-! One reached state supplies every restriction, with the same idle and error budget. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.RecordTape Witness Recognition

variable {P : Tape} {A B C : P.Part} {H K : Hilbert}

theorem left_injective {L : Hilbert} (J : Split H K L) (z : K.E) (hz : ‖z‖ = 1) :
    Function.Injective J.left.pull := by
  intro X Y h
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have he := congrArg (fun T : Op L => ⟪J.pair y z, T (J.pair x z)⟫_ℂ) h
  change ⟪_, J.left.pull X _⟫_ℂ = ⟪_, J.left.pull Y _⟫_ℂ at he
  rw [J.first, J.first, J.inner, J.inner] at he
  simpa only [inner_self_eq_norm_sq_to_K, hz, one_pow, RCLike.ofReal_one, mul_one] using he

theorem read_injective (P : Tape) (A : P.Part) :
    Function.Injective ((canonicalMarginals P).read A) :=
  let z := Classical.choice (digitsNonempty P Aᶜ)
  left_injective (tapeSplit P A) (ket z) ((EuclideanSpace.basisFun _ ℂ).norm_eq_one z)

theorem restriction_comp (hab : A ⊆ B) (hbc : B ⊆ C)
    (X : Op ((canonicalMarginals P).H A)) :
    (restriction hbc).pull ((restriction hab).pull X) =
      (restriction (hab.trans hbc)).pull X := by
  apply read_injective P C
  rw [← read_restriction hbc, ← read_restriction hab, ← read_restriction (hab.trans hbc)]

theorem all_reductions (ρ : State P.H) :
    let d := canonicalMarginals P
    ∃ s : ∀ A, State (d.H A), (∀ A, Reduced (d.read A) ρ (s A)) ∧
      ∀ A B (h : A ⊆ B), Reduced (restriction h).pull (s B) (s A) := by
  let d := canonicalMarginals P
  choose s hs using fun A => channelState (d.split A).left ρ
  refine ⟨s,fun A X => (hs A X).symm,fun A B h X => ?_⟩
  exact (hs A X).symm.trans ((congrArg ρ.read (read_restriction h X)).trans (hs B _))

theorem all_reductions_idle {R : Type} [Countable R] (ρ : Density (Idle P.H R)) :
    let d := canonicalMarginals P
    ∃ s : ∀ A, Density (Idle (d.H A) R), (∀ A, Applies (d.split A).left ρ (s A)) ∧
      ∀ A B (h : A ⊆ B), Applies (restriction h) (s B) (s A) := by
  let d := canonicalMarginals P
  choose s hs using fun A => extendedState (d.split A).left ρ
  refine ⟨s,fun A => (hs A).1,fun A B h i j X => ?_⟩
  exact ((hs A).1 i j X).trans ((congrArg (block ρ i j) (read_restriction h X)).trans
    ((hs B).1 i j _).symm)

theorem error_all_cuts (d : Marginals P) {Φ Ψ : Pull H P.H} {δ : ℝ} {S : Set (State H)}
    (h : ErrorLE Φ Ψ δ S) (A : P.Part) :
    ErrorLE (Φ ∘ d.read A) (Ψ ∘ d.read A) δ S :=
  ErrorLE_post (d.split A).left h

theorem isometry_all_cuts (d : Marginals P) (D : Channel K P.H) (J Y : Iso H K)
    (S : Set (State H)) (A : P.Part) :
    ErrorLE (isometry J ∘ D.pull ∘ d.read A) (isometry Y ∘ D.pull ∘ d.read A)
      (2 * ‖J.toContinuousLinearMap - Y.toContinuousLinearMap‖) S := by
  let E := postChannel D (d.split A).left
  exact ⟨process E J, process E Y, fun _ => ⟨rfl,rfl⟩, processedDistance E J Y S⟩

theorem predual_all_cuts (d : Marginals P) {ρ τ : State P.H} (A : P.Part)
    {σ υ : State (d.H A)} (h : Reduced (d.read A) ρ σ) (g : Reduced (d.read A) τ υ) :
    predual σ υ ≤ predual ρ τ :=
  predual_reduced (d.split A).left h g

end QG.Scalar.Records
