import QG.Canonical.Stations
import QG.Scalar.Measurements.Stations.Cells.StationColumnSkew
import QG.Scalar.Measurements.Stations.AngularModes.StationOddGram
import QG.Scalar.Measurements.Stations.AngularModes.StationOddPatch

/-! The angular menu shared by all radial rows and programmed diamonds. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.Stations QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}

/-- The real potential on each disk, with one joint normalization over
its entire list of bands and columns. -/
structure StationOddMenu (k : Scale N) (O : Fin 5 → Disk) where
  test : Fin 5 → Fin k.cols × Fin k.s → Function3
  supported : ∀ d i, ContDiff ℝ ∞ (test d i) ∧ HasCompactSupport (test d i) ∧
    tsupport (test d i) ⊆ (O d).region
  gram : ∀ d i j, (∑' m, stationOddColumn Barriers.modes (test d i) m *
    stationOddColumn Barriers.modes (test d j) m) = if i = j then 1 else 0

namespace StationOddMenu

variable (M : StationOddMenu k O)

/-- Column, band and disk follow the port order. -/
def column (i : Fin k.cols × Fin k.s × Fin 5) : ModeIndex → ℝ :=
  stationOddColumn Barriers.modes (M.test i.2.2 (i.1,i.2.1))

theorem orthogonal (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (i j : Fin k.cols × Fin k.s × Fin 5) :
    (∑' m, M.column i m * M.column j m) = if i = j then 1 else 0 := by
  obtain ⟨i,s,d⟩ := i
  obtain ⟨j,t,e⟩ := j
  by_cases h : d = e
  · subst e
    simpa only [column,Prod.mk.injEq,and_true] using M.gram d (i,s) (j,t)
  have h₁ := M.supported d (i,s)
  have h₂ := M.supported e (j,t)
  have hz := stationOddColumn_separated 1 h₁.1.continuous h₂.1
    ((hO h).mono h₁.2.2 h₂.2.2)
  simpa only [column,Polynomial.eval_one,one_mul,Prod.mk.injEq,h,and_false,ite_false]
    using hz.tsum_eq

/-- Form both axes on each physical row before the passive change
of the radial index. -/
def row {A : Layout k} (f : Fin A.rows → Bool → ℝ → ℝ) (i : A.Ports) (s : Bool) : Profile :=
  stationColumnProfile (M.column (i.1.2,i.2)) (f i.1.1 s)

theorem selected (A : Layout k) (f : Fin A.rows → Bool → ℝ → ℝ) (i : k.Ports) (s : Bool) :
    A.selected (fun j => M.row (A := A) f j s) i =
      stationColumnProfile (M.column (i.1.2,i.2)) (fun t =>
        ∑ r, A.mixing i.2.1 i.2.2 r (A.select i.1.1) * f r s t) := by
  funext m t
  simp only [Layout.selected,row,stationColumnProfile,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

theorem skew {A : Layout k} (f : Fin A.rows → Bool → ℝ → ℝ)
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (i j : A.Ports) (s t : Bool) (B : ℝ) :
    faceSigma B (M.row (A := A) f i s) (M.row (A := A) f j t) =
      (if (i.1.2,i.2) = (j.1.2,j.2) then (1:ℝ) else 0) *
        (-(∫ x in (0:ℝ)..B, f i.1.1 s x * deriv (f j.1.1 t) x -
          deriv (f i.1.1 s) x * f j.1.1 t x)) := by
  rw [row,row,stationColumnProfile_skew,M.orthogonal hO]

end StationOddMenu

end QG.Scalar.Measurements.Stations
