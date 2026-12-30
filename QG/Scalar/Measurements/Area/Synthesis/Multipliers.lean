import QG.Scalar.Measurements.Area.Synthesis.GaussianMultiplierCommute
import QG.Scalar.Measurements.Area.Synthesis.PulledWeyl

/-! Exterior configuration multipliers in the exact pulled interval commutant. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.Physical
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- A real configuration commutes with the physical Weyl whenever its
pairing with the undilated ordinary shift vanishes. This is the ordinary
symplectic exterior condition by `Boson.shift_inner`. -/
theorem pulledWeyl_commutes_configuration (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary S b)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (u : realFrameSpace) (hu : ⟪u, shift f⟫_ℝ = 0) (t : ℝ) (v : x.H.E) :
    pulledWeyl w L f (S.M (t • u) v) = S.M (t • u) (pulledWeyl w L f v) := by
  let P := (A.form (shift (dilate L f))).pullback (dilationFrame hL)
  let τ := -1 / c.hbar
  have htu : ⟪(t • u : realFrameSpace), shift f⟫_ℝ = 0 :=
    (real_inner_smul_left u (shift f) t).trans (by rw [hu, mul_zero])
  rw [pulledWeyl_apply w A S b hBoundary hL hf, pulledWeyl_apply w A S b hBoundary hL hf,
    S.M_shift (t • u) hf,
    htu, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul]
  congr 1
  apply (S.gaussian b).injective
  apply Lp.ext
  filter_upwards [P.gaussian_action b S τ (S.M (t • u) v),
    P.gaussian_action b S τ v, gaussian_configuration_mul S b u t v,
    gaussian_configuration_mul S b u t (P.action S b τ v)] with y hLeft hP hM hRight
  change S.gaussian b (P.action S b τ (S.M (t • u) v)) y =
    S.gaussian b (S.M (t • u) (P.action S b τ v)) y
  rw [hLeft, hRight, hM, hP, mul_left_comm]

/-- Every bounded measurable function of jointly exterior real white
coordinates gives an operator in the commutant of the literal interval
algebra, after pulling by the original transport. -/
theorem gaussianMultiplier_mem_interval_commutant {ι : Type}
    (w : Field x) (B : FlatInverse e H I) (species : Set Species) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary S b)
    {L : ℝ} (hL : 0 < L) (u : ι → realFrameSpace)
    (hu : ∀ i Y, chosen species Y → smoothList Y I.range → ⟪u i, shift (B.test Y)⟫_ℝ = 0)
    (ψ : (ι → ℝ) → ℂ) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ᵐ y ∂Gaussian.law, ‖ψ (whiteVariables b u y)‖ ≤ C) :
    gaussianMultiplier S b (ψ ∘ whiteVariables b u)
      (hψ.comp (whiteVariables_measurable b u)).aestronglyMeasurable hC ∈
      commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) := by
  let T := gaussianMultiplier S b (ψ ∘ whiteVariables b u)
    (hψ.comp (whiteVariables_measurable b u)).aestronglyMeasurable hC
  let J : Algebra x.H := {D | ∃ Y, chosen species Y ∧ smoothList Y I.range ∧
    D = intervalRead w B L Y}
  change T ∈ commutant (pullOp (intervalTransport x L) '' generated J)
  rw [markPull_generated]
  intro D hD
  apply Commute.symm
  apply hD
  have hOn (Y : Profile) (hY : chosen species Y) (hSmooth : smoothList Y I.range)
      (v : x.H.E) : T (pulledWeyl w L (B.test Y) v) =
        pulledWeyl w L (B.test Y) (T v) :=
    gaussianMultiplier_commutes S b u _ (fun i t q =>
      pulledWeyl_commutes_configuration w A S b hBoundary hL (B.finite Y hSmooth).1
        (u i) (hu i Y hY hSmooth) t q) ψ hψ hC v
  rintro _ (⟨_, ⟨Y, hY, hs, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨Y, hY, hs, rfl⟩, rfl⟩, rfl⟩)
  · rw [QG.Canonical.Null.intervalRead, ← pulledWeyl_unitaryOp]
    apply ContinuousLinearMap.ext
    exact hOn Y hY hs
  · rw [QG.Canonical.Null.intervalRead, ← pulledWeyl_unitaryOp]
    let U := pulledWeyl w L (B.test Y)
    have hAdj : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
    change Commute T (unitaryOp U).adjoint
    rw [hAdj]
    apply ContinuousLinearMap.ext
    intro v
    change T (U.symm v) = U.symm (T v)
    apply U.injective
    rw [U.apply_symm_apply]
    simpa only [U, LinearIsometryEquiv.apply_symm_apply] using (hOn Y hY hs (U.symm v)).symm

end QG.Scalar.Measurements.Area.Synthesis
