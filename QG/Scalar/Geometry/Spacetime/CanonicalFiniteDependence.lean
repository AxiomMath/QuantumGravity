import QG.Scalar.Geometry.Spacetime.CanonicalFiniteDependenceFromRestart
import QG.Scalar.Geometry.Spacetime.CompatibleSpacelikeRestart

/-! Finite dependence of the canonical Einstein–scalar evolution. -/

noncomputable section

namespace QG.Scalar.Geometry
open ScalarModel Canonical

/-- The canonical background installed on the supplied Einstein chart carries
the actual two-sided history tangent and agrees on the common developments
of every pair of qualified comparison waits. -/
theorem EinsteinFlow.canonical_background_with_finiteDependence {c : Constants}
    (E : EinsteinFlow c) (x : Realized c)
    (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c) :
    ∃ e : Canonical.Background x, e.flow = E.flow ∧ e.lift = E.base.lift ∧
      (∃ S : History → ScalarModel.Tangent, Linearizes e S ∧
        ∀ D, GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      FiniteDependence e :=
  E.canonical_background_with_finiteDependence_of_compatible_restart
    (compatibleRestartAtSection c) x hchart

/-- Construct the actual Einstein evolution and its canonical finite
dependence on the single installed Einstein chart. -/
theorem exists_canonical_background_with_finiteDependence {c : Constants}
    (x : Realized c) (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c) :
    ∃ e : Canonical.Background x,
      (∃ S : History → ScalarModel.Tangent, Linearizes e S ∧
        ∀ D, GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      FiniteDependence e := by
  obtain ⟨e,_,_,hTang,hDep⟩ :=
    (solveEinsteinFlow c).canonical_background_with_finiteDependence x hchart
  exact ⟨e,hTang,hDep⟩

end QG.Scalar.Geometry
