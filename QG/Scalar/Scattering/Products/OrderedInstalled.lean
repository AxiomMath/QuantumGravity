import QG.Scalar.Scattering.Products.OrderedColumns
import QG.Scalar.Scattering.Products.OrderedCubic
import QG.Scalar.Scattering.Products.PoleInstalled

/-! The full ordered end construction at the registered cut.
The same construction also applies at the separate pair fit. -/

noncomputable section
open scoped ContDiff
namespace QG.Scalar.Scattering
open ScalarModel Boson Witness Canonical QG.Approximation Fields
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

theorem physical_ends {c : Constants} {x : Realized c} {p : Packets x}
    {f : Factors x} {w : Field x} (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)
    (z : Residues p f w) :
    ∃ (M : Ends z) (T : Op x.H), OrderedVertex S (lateShear c) T ∧ OrderedColumns S T M := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = _
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = x.o := by
    rw [← ho]
    exact fieldMap_preserves_vacuum ha
  obtain ⟨T, hCount, hDiag⟩ := exists_orderedCubic p S B hF
  have hT : OrderedVertex S (lateShear c) T := ⟨hCount, hDiag⟩
  obtain ⟨M, hM⟩ := exists_orderedColumns p z S T hF hT B hx hJ
  exact ⟨M, T, hT, hM⟩

namespace RadialRegistration

theorem splitting_ends {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (R : WickShellRamp)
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
        CompleteWaves q f ∧ PoleCorrelation w ∧
        ∃ (z : Residues q f w) (M : Ends z) (T : Op X.H),
          z.D = markOperator w ∧
          z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
          OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M := by
  obtain ⟨d, hd, hz⟩ := splitting_residues C c R hρ hρ₀ hρ₁
  refine ⟨d, hd, fun window hw => ⟨(hz window hw).1, ?_⟩⟩
  intro Z Q hrot F P m plan o X f w q A W start h hLow hpl hV hQ
  obtain ⟨hPole, z, hD, hVac⟩ :=
    (hz window hw).2 Z Q hrot F plan o h hLow hpl hV hQ
  have ha : Assigned X f := (F.finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  obtain ⟨M, T, hT, hM⟩ := physical_ends completedSectors whiteBasis rfl ha z
  exact ⟨h.complete, hPole, z, M, T, hD, hVac, hT, hM⟩

end RadialRegistration

end QG.Scalar.Scattering
