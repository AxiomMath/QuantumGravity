import QG.Scalar.Measurements.Area.Synthesis.MeshExceptional

/-! The mesh vertex and left multiplier suppliers built from deterministic
physical Weyls and exterior Borel symbols. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Measurements.Area.Physical
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- Select a deterministic physical vertex for each label. The same
family supplies its commutant membership, cut operator norm, column
identity and uncut Gaussian fourth moment. -/
theorem mesh_physical_vertices {κ ι : Type} (w : Field x) (B : FlatInverse e H I)
    (species : Set Species) (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b) {L : ℝ} (hL : 0 < L)
    (u : ι → realFrameSpace)
    (hu : ∀ i Y, chosen species Y → smoothList Y I.range → ⟪u i, shift (B.test Y)⟫_ℝ = 0)
    (uU uV corrected : κ → realFrameSpace) (Q : κ → WickForm)
    (E : κ → Set (ℕ → ℝ)) (M : κ → ℝ)
    (hCut : ∀ i, ∀ᵐ y ∂Gaussian.law, y ∈ E i →
      -whiteLinear b (uU i) y / 2 + ‖uV i‖^2 / 4 ≤ M i)
    (ψ : κ → (ι → ℝ) → ℂ) (hψ : ∀ i, Measurable (ψ i))
    (hRep : ∀ i, ∀ᵐ y ∂Gaussian.law, ψ i (whiteVariables b u y) =
      conditionalLeftMultiplier A hL b (uU i) (uV i) (corrected i) (Q i) (E i) y) :
    let F := fun i y => Complex.exp (conditionalExponent A hL b (uU i) (uV i) (corrected i) (Q i) y)
    let algebra := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
    (∀ i, unitaryOp (pulledWeyl w L (whiteShiftAmplitude (uV i))) ∈ commutant algebra) →
    ∃ T : κ → Op x.H, (∀ i, T i ∈ commutant algebra) ∧ (∀ i, ‖T i‖ ≤ Real.exp (M i)) ∧
      (∀ i, ∀ᵐ y ∂Gaussian.law, S.gaussian b (T i S.vac) y = (E i).indicator (F i) y) ∧
      (∀ i, MemLp (F i) 4 Gaussian.law) ∧
      (∀ i, lpNorm (F i) 4 Gaussian.law = Real.exp (‖uV i - uU i‖^2 / 2)) := by
  classical
  intro F algebra hW
  have hEach i := conditionalColumn_mem_interval_commutant w B species A S b hBoundary hL u hu
    (uU i) (uV i) (corrected i) (Q i) (E i) (hCut i) (hW i) (ψ i) (hψ i) (hRep i)
  choose T hT₁ hT₂ _ hT₃ using hEach
  exact ⟨T, hT₁, hT₂, hT₃, fun i =>
    conditionalColumn_memLp_fourth S A hL b (uU i) (uV i) (corrected i) (Q i), fun i =>
    conditionalColumn_lpNorm_fourth S A hL b (uU i) (uV i) (corrected i) (Q i)⟩

/-- A bounded exterior Borel symbol acts on the left of the finite
differences in every Gaussian vector, with its stated operator cap. -/
theorem mesh_physical_left {κ ι : Type} (w : Field x) (B : FlatInverse e H I)
    (species : Set Species) (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b) {L : ℝ} (hL : 0 < L)
    (u : ι → realFrameSpace)
    (hu : ∀ i Y, chosen species Y → smoothList Y I.range → ⟪u i, shift (B.test Y)⟫_ℝ = 0)
    (ψ : κ → (ι → ℝ) → ℂ) (hψ : ∀ i, Measurable (ψ i)) (C : κ → ℝ)
    (hC₀ : ∀ i, 0 ≤ C i)
    (hC : ∀ i, ∀ᵐ y ∂Gaussian.law, ‖ψ i (whiteVariables b u y)‖ ≤ C i) :
    ∃ T : κ → Op x.H,
      (∀ i, T i ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L)) ∧
      (∀ i, ‖T i‖ ≤ C i) ∧
      (∀ i q, ∀ᵐ y ∂Gaussian.law, S.gaussian b (T i q) y =
        ψ i (whiteVariables b u y) * S.gaussian b q y) := by
  have hm (i : κ) : AEStronglyMeasurable (ψ i ∘ whiteVariables b u) Gaussian.law :=
    ((hψ i).comp (whiteVariables_measurable b u)).aestronglyMeasurable
  let T i := gaussianMultiplier S b (ψ i ∘ whiteVariables b u) (hm i) (hC i)
  exact ⟨T, fun i => gaussianMultiplier_mem_interval_commutant w B species A S b hBoundary hL
    u hu (ψ i) (hψ i) (hC i), fun i => gaussianMultiplier_norm_le S b _ _ (hC₀ i) (hC i),
    fun i q => gaussianMultiplier_apply_ae S b _ _ (hC i) q⟩

end QG.Scalar.Measurements.Area.Synthesis
