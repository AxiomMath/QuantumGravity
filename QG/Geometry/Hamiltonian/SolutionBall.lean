import QG.Geometry.Constraints.AnalyticBranch
import QG.Geometry.Hamiltonian.BallComparison

/-! Restriction of the small analytic branch to TT Schwartz data. All radii here compare
with the original sum norms. In particular the uniqueness test quantifies over arbitrary
regular smooth potentials. -/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {s : ℕ}

def reduceOrder (s : ℕ) : Unknown s →L[ℝ] Unknown 5 :=
  (forgetOrder (s+3) 0 8 0).prodMap (ContinuousLinearMap.piMap fun _ => forgetOrder (s+3) 0 8 0)

theorem read_reduceOrder (hs : 5 ≤ s) (w : Unknown s) :
    readPotential (reduceOrder s w) = readPotential w := by
  have he (u : Sob (s+3) 0) :
      ⇑(sobValue 7 0 (forgetOrder (s+3) 0 8 0 u)) = ⇑(sobValue (s+2) 0 u) :=
    sobValue_forget (by omega) le_rfl u
  change Potentials.mk (sobValue 7 0 (forgetOrder (s+3) 0 8 0 w.1))
    (fun i => ⇑(sobValue 7 0 (forgetOrder (s+3) 0 8 0 (w.2 i)))) = _
  simp only [he, readPotential]

namespace SolutionGerm

def atLabel (S : SolutionGerm c s) (z : Label) : Potentials :=
  readPotential (S.solve (includeLabel s z))

theorem atLabel_origin (S : SolutionGerm c s) :
    (S.atLabel 0).u = 0 ∧ (S.atLabel 0).Y = 0 := by
  simp [atLabel, readPotential, S.origin]
  rfl

theorem near (S : SolutionGerm c s) (hs : 5 ≤ s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ Z in 𝓝 0, ∀ z : Label, includeLabel s z = Z →
      RegularPotential (S.atLabel z) ∧ potentialNorm (S.atLabel z) < ENNReal.ofReal ρ ∧
        Constraints c z (S.atLabel z) := by
  have hc : ContinuousAt
      (fun Z => ENNReal.ofReal (4 * orderCount 8 * ‖reduceOrder s (S.solve Z)‖)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
      ((reduceOrder s).continuous.continuousAt.comp S.analytic.continuousAt).norm)
  have hlim : ∀ᶠ Z in 𝓝 0, ENNReal.ofReal (4 * orderCount 8 * ‖reduceOrder s (S.solve Z)‖) <
      ENNReal.ofReal ρ := hc.tendsto.eventually_lt_const (by simp [S.origin, hρ])
  filter_upwards [hlim, S.regular, S.constraints] with Z hz hr he z hZ
  subst Z
  have hp := hr z rfl
  refine ⟨hp, ?_, he z rfl⟩
  have hb (w : Unknown s) (hw : RegularPotential (readPotential w)) :
      potentialNorm (readPotential w) ≤ ENNReal.ofReal (4 * orderCount 8 * ‖reduceOrder s w‖) := by
    rw [← read_reduceOrder hs w] at hw ⊢
    exact potential_le _ hw.1 hw.2.1
  exact (hb _ hp).trans_lt hz

theorem unique_ball (S : SolutionGerm c 5) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (z : Label), ‖includeLabel 5 z‖ < ρ → ∀ p,
      RegularPotential p → potentialNorm p < ENNReal.ofReal ρ →
        Constraints c z p → p = S.atLabel z := by
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.mp S.unique
  refine ⟨ρ, hρ, fun z hz p hp hnorm hc => ?_⟩
  obtain ⟨u, hu, hu'⟩ := potential_lift hp hnorm
  have hpair : dist (includeLabel 5 z, u) 0 < ρ := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt hz hu'
  have he : Equations c (readData (includeLabel 5 z)) (readPotential u) := by
    rw [readData_include, hu]
    have h₁ : ContDiff ℝ 2 p.u := by simpa using hp.1 2
    have h₂ (i : Axis) : ContDiff ℝ 2 (p.Y i) := by simpa using hp.2.1 i 2
    exact ⟨constrained_source hc h₁, constrained_vector hc h₂⟩
  exact hu.symm.trans (congrArg readPotential (h hpair he))

theorem branch (S : SolutionGerm c 5) :
    ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ∀ z, smallData ε z →
      RegularPotential (S.atLabel z) ∧ potentialNorm (S.atLabel z) < ENNReal.ofReal ρ ∧
      Constraints c z (S.atLabel z) ∧
      ∀ p, RegularPotential p → potentialNorm p < ENNReal.ofReal ρ →
        Constraints c z p → p = S.atLabel z := by
  obtain ⟨ρ, hρ, hu⟩ := S.unique_ball
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (S.near le_rfl hρ)
  refine ⟨min r ρ, ρ, lt_min hr hρ, hρ, fun z hz => ?_⟩
  obtain ⟨hzr, hzρ⟩ := lt_min_iff.mp (smallData_include hz)
  obtain ⟨hp, hn, hc⟩ := h (y := includeLabel 5 z) (by rwa [dist_zero_right]) z rfl
  exact ⟨hp, hn, hc, hu z hzρ⟩

end SolutionGerm

def einsteinGerm (c : Constants) (s : ℕ) : SolutionGerm c s :=
  Classical.choice (solution_germ_exists c s)

def einsteinSolve (c : Constants) : Label → Potentials := (einsteinGerm c 5).atLabel

theorem einstein_branch (c : Constants) :
    ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ∀ z, smallData ε z →
      RegularPotential (einsteinSolve c z) ∧ potentialNorm (einsteinSolve c z) < ENNReal.ofReal ρ ∧
      Constraints c z (einsteinSolve c z) ∧
      ∀ p, RegularPotential p → potentialNorm p < ENNReal.ofReal ρ →
        Constraints c z p → p = einsteinSolve c z :=
  (einsteinGerm c 5).branch

end QG.Geometry
