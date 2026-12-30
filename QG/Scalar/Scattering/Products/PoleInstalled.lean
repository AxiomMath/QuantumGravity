import QG.Scalar.Scattering.Products.PoleRotation

/-! One splitting choice on the pre-registration Fock space and its
pole at every compatible physical registration. -/

noncomputable section
open scoped ContDiff
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Witness Canonical QG.Approximation Fields

variable {N : ℕ}

theorem splitting_residues (C : WickVertexCubeFamily N) (c : Constants) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ d₀ : ℕ, 25 ≤ d₀ ∧ ∀ window : SplittingWindows N c, d₀ ≤ window.d →
      (∃ Z, window.Rotation C R ρ completedSectors Z) ∧
      ∀ (Z Q : Unitary completedHilbert completedHilbert), window.Rotation C R ρ completedSectors Z →
      ∀ (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
        (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert),
        let X := QG.Scalar.Integration.finalCut F plan o
        let f := QG.Scalar.Integration.registeredFactors F plan o
        let w := Fields.field F.finalLaws plan o
        ∀ {q : Packets X} {A : CollisionData} {W : RadialDelay.Windows} {start : ℝ},
        Calibrated q A f W start → QG.Scalar.Integration.LowSectorIdentities F →
        (∀ v, finiteCount X 2 v → F.placement.map v = v) →
        F.regular.map = Z.trans Q → (∀ v, finiteCount X 1 v → Q v = v) →
        PoleCorrelation w ∧ ∃ r : Residues q f w, r.D = markOperator w ∧
          r.vacuum = fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g) := by
  obtain ⟨d₀, hd₀, hZ⟩ := SplittingWindows.singleTransport C R hρ hρ₀ hρ₁ c
  refine ⟨d₀, hd₀, fun window hd => ⟨SplittingWindows.exists_rotation C R hρ hρ₀ hρ₁ window
    (hd₀.trans hd) completedSectors, ?_⟩⟩
  intro Z Q hrot F P m plan o X f w q A W start h hLow hpl hV hQ
  exact Calibrated.residues F plan o h hLow hpl hV hQ
    (hZ window hd q completedSectors rfl Z hrot)

end QG.Scalar.Scattering.RadialRegistration
