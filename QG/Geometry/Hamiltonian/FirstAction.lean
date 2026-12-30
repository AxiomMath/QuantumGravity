import QG.Geometry.Hamiltonian.FirstBounds
import QG.Geometry.Hamiltonian.GeneratorCurves

/-! Comparison of the first-derivative integral in `sp:I:cl:functional` with the
ADM-subtracted integral on the weighted spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

def firstAction (c : Constants) (z : Fields) (p m : Potentials) :=
  ∫ x, firstDensity c z p m x

structure FirstAgreement (c : Constants) (z : Fields) (p m : Potentials) : Prop where
  first : Integrable (firstDensity c z p m)
  original : Integrable (z.hamiltonianDensity c p m)
  eq : firstAction c z p m = potential c z p m

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {c : Constants} {Z : E → FreeData s} {P M : E → Unknown s}

/-- All three families may vary independently. The identity on a joint
neighborhood gives equality of the derivatives in the auxiliary variables. -/
theorem first_agreement
    (hz : Z 0 = 0) (hp : P 0 = 0) (hm : M 0 = 0)
    (ha : AnalyticAt ℝ Z 0) (hb : AnalyticAt ℝ P 0) (hd : AnalyticAt ℝ M 0)
    (hs : ∀ᶠ y in 𝓝 0, Symmetric c (readData (Z y)) (readPotential (P y))) :
    let z := readData ∘ Z
    let p := readPotential ∘ P
    let m := readPotential ∘ M
    AnalyticL1 (fun y => firstDensity c (z y) (p y) (m y)) ∧
      SurfaceDecay (fun y => firstBoundary c (z y) (p y) (m y)) ∧
      ∀ᶠ y in 𝓝 0, FirstAgreement c (z y) (p y) (m y) := by
  intro z p m
  have H := fieldBounds_of_analytic hz hp ha hb
  have B := fieldBounds_of_analytic hz hm ha hd
  have hF := firstDensity_decay H c (m := m) B.u B.Y
  have hJ := firstBoundary_decay H c (m := m) B.u B.Y (hs.mono fun _ h => h.1)
  have hA := H.hamiltonian_decay c (m := m) B.u.decay (fun i => (B.Y i).decay)
  refine ⟨hF.analyticL1 (by decide), hJ, ?_⟩
  filter_upwards [hs, state_regular H c, (hF.integral (by decide)).1,
    (hA.integral (by decide)).1, eventually_all.mpr fun i => (hJ i).eventually_falls]
    with y hy hr hf hg hj
  have hn : ContDiff ℝ 1 (m y).u := (readPotential_smooth (M y)).1.of_le (by norm_num)
  have hv : Current (m y).Y := fun i => ((readPotential_smooth (M y)).2 i).of_le (by norm_num)
  exact ⟨hf, hg, first_integral_eq (hr hy.1 hy.2) hn hv hf hg hj⟩

end QG.Geometry.Hamiltonian
