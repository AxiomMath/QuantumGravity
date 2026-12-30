import QG.Geometry.Hamiltonian.SolutionBall
import QG.Geometry.Hamiltonian.Compatible

/-! Any chart agrees on each finite Schwartz plane with the weighted analytic solutions at
arbitrarily high orders. The neighborhood may shrink with the order. This supplies the
estimates behind the Taylor data for the actual planes used in the fit. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c : Constants} {s : ℕ}

theorem SolutionGerm.agrees (S : SolutionGerm c s) (C : Chart c) (hs : 5 ≤ s)
    (L : E →ₗ[ℝ] Label) :
    ∀ᶠ y in 𝓝 0, S.atLabel (L y) = C.solve (L y) := by
  let A := includeLabel s ∘L L.toContinuousLinearMap
  have ht := A.continuous.tendsto' 0 0 (map_zero A)
  filter_upwards [ht.eventually (S.near hs C.radii.2), smallData_plane L C.radii.1]
    with y hy hy'
  obtain ⟨hr, hn, hc⟩ := hy (L y) rfl
  exact (C.branch _ hy').2.2.2 _ hr hn hc

theorem analytic_potentials (C : Chart c) (L : E →ₗ[ℝ] Label) (s : ℕ) (hs : 5 ≤ s) :
    ∃ A : E → Unknown s, A 0 = 0 ∧ AnalyticAt ℝ A 0 ∧
      HasFDerivAt A (0 : E →L[ℝ] Unknown s) 0 ∧
      ∀ᶠ y in 𝓝 0, readPotential (A y) = C.solve (L y) := by
  let S := einsteinGerm c s
  let B := includeLabel s ∘L L.toContinuousLinearMap
  refine ⟨S.solve ∘ B, by simp [S.origin], S.analytic.comp_of_eq (B.analyticAt _) (map_zero B),
    ?_, S.agrees C hs L⟩
  have hd : HasFDerivAt S.solve (0 : FreeData s →L[ℝ] Unknown s) (B 0) := by
    rw [map_zero]
    exact S.flat
  have h := hd.comp 0 B.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h
  exact h

/-- The derivative-by-derivative bounds hold for every finite plane of every chart
satisfying the branch conditions. -/
theorem plane_bounds (C : Chart c) (L : E →ₗ[ℝ] Label) : PlaneBounds C L := by
  constructor
  · intro a
    obtain ⟨A, _, ha, _, he⟩ := analytic_potentials C L (a.length+5) (by omega)
    have hd := sobValue_derivative_decay (analyticAt_fst.comp ha) a (by omega)
    rw [Nat.zero_add] at hd
    apply hd.congr
    filter_upwards [he] with y hy
    rw [← hy]
    rfl
  · intro i a
    obtain ⟨A, _, ha, _, he⟩ := analytic_potentials C L (a.length+5) (by omega)
    have hd := sobValue_derivative_decay (analyticAt_pi_iff.mp (analyticAt_snd.comp ha) i)
      a (by omega)
    rw [Nat.zero_add] at hd
    apply hd.congr
    filter_upwards [he] with y hy
    rw [← hy]
    rfl

variable {g k : ℕ}

theorem chart_analytic_data (C : Chart c) (b : Series) (B : Resolution g k) :
    AnalyticData C b B := analytic_data (plane_bounds C (liftLinear B)) b

theorem chart_jets (C : Chart c) (b : Series) (B : Resolution g k) (d : ℕ) :
    Jet C b B d (jetList C b B d) := jetList_spec (chart_analytic_data C b B) d

theorem chart_prefix (C : Chart c) (b : Series) (B : Resolution g k) {d D : ℕ} (h : d ≤ D) :
    jetList C b B d <+: jetList C b B D :=
  jetList_prefix (plane_bounds C (liftLinear B)) b h

end QG.Geometry
