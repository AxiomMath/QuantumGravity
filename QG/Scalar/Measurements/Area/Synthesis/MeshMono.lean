import QG.Scalar.Measurements.Area.Synthesis.DifferenceGaussian
import QG.Scalar.Measurements.Area.Synthesis.ProjectionTail

/-! The finite mesh synthesis supplies the concrete projected white
monomial input of the physical interval far tail. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Measurements.Area.Physical
open QG.Scalar.Geometry.NativeCoherentAnalytic

namespace QG.Scalar.Measurements.Area.Synthesis

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The finite-cell construction supplies the concrete monomial
approximation at each parameter triple. The good-event and exceptional
budgets, and the logarithm of the finite operator price, are the
remaining quantitative inputs. -/
theorem projected_white_monomial_of_mesh {κ η α : Type} [Fintype κ] [Fintype η]
    [DecidableEq α] (w : Field x) (B : FlatInverse e H I) (species : Set Species)
    (b : WhiteBasis) {Y : Profile} (hY : B.Admitted Y) (L U T D : ℝ) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (J : η → Finset α) (Left : κ → η → Op x.H)
    (Vertex : κ → η → Finset α → Op x.H) (cells : κ → Set (ℕ → ℝ))
    (F : κ → η → Finset α → (ℕ → ℝ) → ℂ) (m : κ → η → (ℕ → ℝ) → ℂ) (C : κ → η → ℝ)
    (G : Set (ℕ → ℝ)) (hG : MeasurableSet G) {eGood eBad : ℝ}
    (heGood : 0 ≤ eGood) (heBad : 0 ≤ eBad) (he : eGood + eBad ≤ Real.exp (-U^2))
    (hBudget : Real.log (1 + ∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j)) ≤ U ^ D) :
    let S := sectors x.F
    let M := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
    let target (y : ℕ → ℝ) := whiteMonomialCoordinate b (projectedAmplitude c hY.1 T)
      (projectedAmplitude_valid c hY.1 T) (max 1 (normAmp (B.test Y))) y ^ k
    let actual (y : ℕ → ℝ) := ∑ i, (cells i).indicator (fun z => ∑ j, m i j z *
      normalizedDifference δ (J j) (fun V => F i j V z)) y
    (∀ i j, Left i j ∈ commutant M) →
    (∀ i j V, V ⊆ J j → Vertex i j V ∈ commutant M) →
    (∀ i j V, V ⊆ J j → ‖Vertex i j V‖ ≤ C i j) →
    (∀ i j q, ∀ᵐ y ∂Gaussian.law, S.gaussian b (Left i j q) y = m i j y * S.gaussian b q y) →
    (∀ i j V, V ⊆ J j → ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (Vertex i j V S.vac) y = (cells i).indicator (F i j V) y) →
    (∀ᵐ y ∂Gaussian.law, y ∈ G → ‖target y - actual y‖ ≤ eGood) →
    (∫ y in Gᶜ, ‖target y - actual y‖^2 ∂Gaussian.law) ≤ eBad^2 →
    ∃ A : Op x.H, A ∈ commutant M ∧
      ‖(S.gaussian b).symm (sqRep Gaussian.law target) - A x.F.o‖ ≤ Real.exp (-U^2) ∧
      Real.log (1 + ‖A‖) ≤ U ^ D := by
  intro S M target actual hLeft hVertex hC hLeftRead hVertexRead hGood hBad
  have hTarget : MemLp target 2 Gaussian.law :=
    whiteMonomialCoordinate_memLp S b (projectedAmplitude_valid c hY.1 T)
      (max 1 (normAmp (B.test Y))) k
  obtain ⟨A, hA, hApprox, hNorm⟩ :=
    mesh_white_column_approximation M S b hδ J Left Vertex cells F m C hLeft hVertex hC
      hLeftRead hVertexRead target hTarget G hG heGood heBad hGood hBad
  have hVac : x.F.o = S.vac := fock_expVec_eq x.F zero_amplitude
  refine ⟨A, hA, ?_, ?_⟩
  · rw [hVac]
    exact hApprox.trans he
  · have hLe : 1 + ‖A‖ ≤ 1 + ∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j) := by
      linarith only [hNorm]
    exact (Real.log_le_log (by positivity) hLe).trans hBudget

end QG.Scalar.Measurements.Area.Synthesis
