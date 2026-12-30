import QG.Geometry.Constraints.FieldSpaces
import QG.Geometry.Constraints.SobGerm

/-! Analytic hypotheses shared by the ambient constraint map, its
restriction to the solved graph and the frame construction. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

structure FieldBounds (s : ℕ) (z : E → Fields) (p : E → Potentials) : Prop where
  q (i j : Axis) : SobGerm (s+2) 0 false (fun y => (z y).q i j)
  phi : SobGerm (s+2) 0 false (fun y => (z y).phi)
  pTensor (i j : Axis) : SobGerm (s+1) 1 false (fun y => (z y).p i j)
  pi : SobGerm (s+1) 1 false (fun y => (z y).pi)
  u : SobGerm (s+2) 0 false (fun y => (p y).u)
  Y (i : Axis) : SobGerm (s+2) 0 false (fun y => (p y).Y i)

set_option synthInstance.maxSize 1024 in
theorem fieldBounds_of_analytic {Z : E → FreeData s} {P : E → Unknown s}
    (hz : Z 0 = 0) (hp : P 0 = 0) (ha : AnalyticAt ℝ Z 0) (hb : AnalyticAt ℝ P 0) :
    FieldBounds s (fun y => readData (Z y)) (fun y => readPotential (P y)) := by
  have hq := analyticAt_fst.comp (analyticAt_fst.comp ha)
  have ht := analyticAt_fst.comp (analyticAt_snd.comp ha)
  have hY := analyticAt_snd.comp hb
  constructor
  · intro i j
    have h := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hq i) j
    exact SobGerm.of_analytic h (by simp [hz])
  · exact SobGerm.of_analytic (analyticAt_snd.comp (analyticAt_fst.comp ha)) (by simp [hz])
  · intro i j
    have h := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ht i) j
    exact SobGerm.of_analytic h (by simp [hz])
  · exact SobGerm.of_analytic (analyticAt_snd.comp (analyticAt_snd.comp ha)) (by simp [hz])
  · exact SobGerm.of_analytic (analyticAt_fst.comp hb) (by simp [hp])
  · intro i
    exact SobGerm.of_analytic (analyticAt_pi_iff.mp hY i) (by simp [hp])

set_option synthInstance.maxSize 1024 in
theorem ambient_bounds (s : ℕ) : FieldBounds s
    (fun y : Coupled s => readData y.1) (fun y => readPotential y.2) :=
  fieldBounds_of_analytic (Z := Prod.fst) (P := Prod.snd) rfl rfl analyticAt_fst analyticAt_snd

variable {z : E → Fields} {p : E → Potentials} (H : FieldBounds s z p)
include H

theorem FieldBounds.perturbation (c : Constants) (i j : Axis) :
    SobGerm (s+2) 0 false (fun y x => (z y).metric c (p y) x i j - kr i j) := by
  apply ((H.u.mul_const (kr i j)).add ((H.q i j).scale c.kappa)).congr
  exact .of_forall fun _ => funext fun _ => by simp only [Fields.metric, Matrix.of_apply]; ring

theorem FieldBounds.momentum (c : Constants) (i j : Axis) :
    SobGerm (s+1) 1 false (fun y x => (z y).momentum c (p y) x i j) := by
  unfold Fields.momentum
  simp only [Matrix.of_apply]
  exact ((((H.pTensor i j).div_const c.kappa).add ((H.Y j).diff i)).add ((H.Y i).diff j)).sub
    ((SobGerm.sum _ fun k _ => (H.Y k).diff k).scale (2/3 * kr i j))

theorem FieldBounds.metric_zero (c : Constants) (x : Space3) :
    (z 0).metric c (p 0) x = 1 := by
  ext i j
  have h : (z 0).metric c (p 0) x i j - kr i j = 0 :=
    congrFun (H.perturbation c i j).at_zero x
  exact sub_eq_zero.mp h

theorem FieldBounds.metric_small (c : Constants) :
    ∀ᶠ y in 𝓝 0, ∀ x, ((z y).metric c (p y) x).IsSymm →
      ((z y).metric c (p y) x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧
      ((2 : ℝ) • (1 : Mat3) - (z y).metric c (p y) x).PosDef := by
  obtain ⟨δ, hδ, h⟩ := small_metric_bounds
  have hentry (i j : Axis) : ∀ᶠ y in 𝓝 0, ∀ x,
      ‖(z y).metric c (p y) x i j - kr i j‖ < δ := by
    obtain ⟨F, hz, ha, hF, _⟩ := H.perturbation c i j
    have ht := ((sobValue (s+2) 0).continuous.continuousAt.comp ha.continuousAt).tendsto
    rw [Function.comp_apply, hz, map_zero] at ht
    filter_upwards [hF, ht.eventually (Metric.ball_mem_nhds _ hδ)] with y hy hfy x
    rw [congrFun hy x]
    exact ((sobValue (s+2) 0 (F y)).norm_coe_le_norm x).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right, Function.comp_apply] using hfy)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hentry i)] with y hy x hx
  exact h _ hx fun i j => hy i j x

end QG.Geometry
