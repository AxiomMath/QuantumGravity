import QG.Scalar.BlackHoles.Records.Histories.Comparison

/-! The guide and its read are determined by the tape columns and residual Gram law. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.Canonical.BH.Driven (GuideComparison Load)
open QG.Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : QG.Canonical.BH.System w f J F}
variable {i : Bool} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}
variable {a : Load A i h d s₀ ε δ} {D₀ : Receiver t L P} {z : Draw t}

private theorem comparison_tape_eq {u v : P.H.E}
    (hcoeff : ∀ b : P.String, ⟪ket b, u⟫_ℂ = ⟪ket b, v⟫_ℂ) : u = v := by
  apply PiLp.ext
  intro b
  simpa only [ket, EuclideanSpace.basisFun_inner] using hcoeff b

/-- The specified tape coefficients determine the unshifted guide. -/
theorem comparison_guide_eq (I : GuideComparison a D₀ z) :
    I.guide = guideFromOld D₀ I.oldInput := by
  funext π
  apply LinearIsometry.ext
  intro v
  apply comparison_tape_eq
  intro b
  rw [I.oldCoefficients, guideFromOld_coeff]

/-- At every offset in the clock window the shifted guide is determined by its columns. -/
theorem comparison_offsetGuide_eq (I : GuideComparison a D₀ z) (W : Window D₀ ε)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-width R) (width R)) :
    I.offsetGuide ρ = offsetGuide D₀ I.oldInput W ρ := by
  by_cases hz : ρ = 0
  · subst ρ
    rw [I.offsetColumns.1, offsetGuide_zero, comparison_guide_eq I]
  · funext π
    apply LinearIsometry.ext
    intro v
    apply comparison_tape_eq
    intro b
    rw [I.offsetColumns.2 ρ hρ hz, (offsetGuide_columns D₀ I.oldInput W).2 ρ hρ hz,
      comparison_guide_eq I]

private theorem comparison_pair_entry (I : GuideComparison a D₀ z) (ρ : ℝ)
    (T : Op P.H) (π τ : Path t) (j k : ℕ)
    (hj : j < D d R (endLevel t π)) (hk : k < D d R (endLevel t τ))
    (l m : Fin a.old) :
    ⟪I.divide.pair (I.offsetGuide ρ π (ket l)) (I.env (endLevel t π) j),
      I.divide.left.pull T
        (I.divide.pair (I.offsetGuide ρ τ (ket m)) (I.env (endLevel t τ) k))⟫_ℂ =
      ⟪I.offsetGuide ρ π (ket l), T (I.offsetGuide ρ τ (ket m))⟫_ℂ *
        (if (endLevel t π, j) = (endLevel t τ, k) then 1 else 0) := by
  have hp : endLevel t π ≤ s₀ := Nat.sub_le _ _
  have ht : endLevel t τ ≤ s₀ := Nat.sub_le _ _
  rw [I.divide.first, I.divide.inner, I.leftOver _ hp _ hj _ ht _ hk]

private theorem comparison_read_eq_of_offsetGuide_eq (I I' : GuideComparison a D₀ z) (ρ : ℝ)
    (he : I.offsetGuide ρ = I'.offsetGuide ρ) (T : Op P.H) : I.read ρ T = I'.read ρ T := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, sandwich (I.transfer ρ).toContinuousLinearMap (I.divide.left.pull T) v⟫_ℂ =
    ⟪u, sandwich (I'.transfer ρ).toContinuousLinearMap (I'.divide.left.pull T) v⟫_ℂ
  rw [sandwichEntry, sandwichEntry]
  change ⟪I.transfer ρ u, I.divide.left.pull T (I.transfer ρ v)⟫_ℂ =
    ⟪I'.transfer ρ u, I'.divide.left.pull T (I'.transfer ρ v)⟫_ℂ
  rw [I.coherent ρ u, I.coherent ρ v, I'.coherent ρ u, I'.coherent ρ v]
  simp only [map_sum, map_smul, sum_inner]
  simp only [inner_sum]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m _ => ?_
  simp only [inner_smul_left, inner_smul_right]
  have hj' : j < D d R (endLevel t π) := Finset.mem_range.mp hj
  have hk' : k < D d R (endLevel t τ) := Finset.mem_range.mp hk
  have hI := comparison_pair_entry I ρ T π τ j k hj' hk' l m
  have hI' := comparison_pair_entry I' ρ T π τ j k hj' hk' l m
  simp only [endLevel] at hI hI'
  rw [hI, hI', he]

/-- The read on the clock window is unchanged by the residual register and division. -/
theorem comparison_read_eq (I : GuideComparison a D₀ z) (W : Window D₀ ε)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-width R) (width R)) (T : Op P.H) :
    I.read ρ T = (comparison a D₀ I.oldInput W z).read ρ T := by
  apply comparison_read_eq_of_offsetGuide_eq
  exact comparison_offsetGuide_eq I W hρ


end QG.Scalar.Records
