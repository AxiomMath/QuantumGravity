import QG.Geometry.Constraints.FluxVariation
import QG.Geometry.Constraints.AnalyticL1
import QG.Geometry.Hamiltonian.SumReduction

/-! The unit-end Hamiltonian before imposing the constraints.
On every positive coordinate ball the ADM correction removes the
whole linear curvature divergence. The resulting density is analytic
with values in spatial L¹, also at independent potential variations. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel SpatialSimilarity

set_option synthInstance.maxSize 1024

namespace Fields

variable (z : Fields) (c : Constants) (p m : Potentials)

/-- Unsubtracted bulk density for lapse 1 + m.u and shift m.Y. -/
def constraintDensity (x : Space3) :=
  (1 + m.u x) * scalarResidual c z p x + ∑ i, m.Y i x * momentumResidual c z p x i

/-- Integrable density for the unit end, also off the constraint surface. -/
def hamiltonianDensity (x : Space3) :=
  z.kinetic c p x - curvatureRemainder (z.metric c p) x / c.gamma +
    m.u x * scalarResidual c z p x + ∑ i, m.Y i x * momentumResidual c z p x i

def hamiltonianBall (r : ℝ) :=
  surfaceFlux (admVector (z.metric c p)) r / c.gamma +
    ∫ x in Metric.ball 0 r, z.constraintDensity c p m x

theorem scalarResidual_eq (x : Space3) :
    scalarResidual c z p x = z.kinetic c p x - curvatureVolume (z.metric c p) x / c.gamma := by
  simp only [scalarResidual, kinetic, curvatureVolume]
  ring

theorem hamiltonianDensity_eq (x : Space3) :
    z.hamiltonianDensity c p m x =
      (∑ i, flatRicci (z.metric c p) i i x) / c.gamma + z.constraintDensity c p m x := by
  rw [hamiltonianDensity, constraintDensity, z.scalarResidual_eq, curvatureRemainder]
  ring

theorem hamiltonianBall_eq (hh : MatSmooth 2 (z.metric c p))
    (hs : ∀ x, (z.metric c p x).IsSymm) (hi : Integrable (z.hamiltonianDensity c p m))
    {r : ℝ} (hr : 0 < r) :
    z.hamiltonianBall c p m r = ∫ x in Metric.ball 0 r, z.hamiltonianDensity c p m x := by
  have hg (a i j : Axis) : ContDiff ℝ 1 (flatGamma (z.metric c p) a i j) :=
    (((partialD_smooth (m := 1) (hh a j) i).add
      (partialD_smooth (m := 1) (hh a i) j)).sub
      (partialD_smooth (m := 1) (hh i j) a)).div_const _
  let f := fun x => (∑ i, flatRicci (z.metric c p) i i x) / c.gamma
  have hf : Continuous f := (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    (partialD_continuous (hg k i i) k).sub (partialD_continuous (hg k i k) i)).div_const _
  have hi' : IntegrableOn f (Metric.ball 0 r) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) r)).mono_set
      Metric.ball_subset_closedBall
  have he : z.constraintDensity c p m = fun x => z.hamiltonianDensity c p m x - f x :=
    funext fun x => by rw [hamiltonianDensity_eq]; exact (add_sub_cancel_left _ _).symm
  rw [hamiltonianBall, adm_linear_ball hh hs hr, he, integral_sub hi.integrableOn hi']
  simp only [f, integral_div]
  ring

theorem hamiltonianBall_solved (h : z.AdmEquations c p) (r : ℝ) :
    z.hamiltonianBall c p m r = surfaceFlux (admVector (z.metric c p)) r / c.gamma := by
  have he (x) : z.constraintDensity c p m x = 0 := by simp [constraintDensity, (h x).1, (h x).2]
  simp [hamiltonianBall, he]

end Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {c : Constants} {z : E → Fields} {p : E → Potentials}

namespace FieldBounds

variable (H : FieldBounds s z p) (c : Constants)
include H

theorem scalar_residual :
    SobGerm s 2 false (fun y => scalarResidual c (z y) (p y)) := by
  apply SobGerm.congr ((H.kinetic c).of_quadratic.sub
    (((H.metric c).density.down.down.mul_left (H.metric c).scalar).div_const _))
  exact .of_forall fun y => funext fun x => ((z y).scalarResidual_eq c (p y) x).symm

theorem momentum_residual (i : Axis) :
    SobGerm s 2 false (fun y x => momentumResidual c (z y) (p y) x i) := by
  unfold momentumResidual
  apply SobGerm.add
  · apply SobGerm.scale
    apply SobGerm.sum
    intro j _
    apply ((H.metric c).entry i j).down.down.mul_left
    apply SobGerm.sum
    intro k _
    refine ((H.momentum c j k).diff k).add (SobGerm.sum _ fun l _ => ?_)
    exact (((H.metric c).connection j k l).down.mul (H.momentum c k l).down).of_quadratic
  · exact (H.pi.down.mul (H.phi.diff i).down).of_quadratic

set_option maxHeartbeats 500000 in
theorem hamiltonian_decay {m : E → Potentials} (hu : Decay 3 (fun y => (m y).u))
    (hV : ∀ i, Decay 3 (fun y => (m y).Y i)) :
    Decay 14 (fun y => (z y).hamiltonianDensity c (p y) (m y)) := by
  have ha := ((H.kinetic c).sub ((H.metric c).remainder.div_const c.gamma)).improved
  have hb := hu.mul (H.scalar_residual c).decay
  have hc (i : Axis) := (hV i).mul (H.momentum_residual c i).decay
  have hd := Decay.sum Finset.univ (u := fun i y x =>
    (m y).Y i x * momentumResidual c (z y) (p y) x i) (fun i _ => hc i)
  exact (ha.add hb).add hd

end FieldBounds

variable {Z : E → FreeData s} {P M : E → Unknown s}

theorem potential_decay (ha : AnalyticAt ℝ M 0) :
    Decay 3 (fun y => (readPotential (M y)).u) ∧
    ∀ i, Decay 3 (fun y => (readPotential (M y)).Y i) := by
  have h : AnalyticAt ℝ (fun y => (M y).2) 0 := analyticAt_snd.comp ha
  exact ⟨sobValue_decay (s := s+2) (d := 0) (u := fun y => (M y).1) (analyticAt_fst.comp ha),
    fun i => sobValue_decay (s := s+2) (d := 0) (u := fun y => (M y).2 i)
      (analyticAt_pi_iff.mp h i)⟩

/-- The potentials may be prescribed independently, and the multiplier
corrections can be held fixed or varied. One neighborhood suffices for
every positive radius and every finite order of differentiation. -/
theorem hamiltonian_derivatives (c : Constants)
    (hz : Z 0 = 0) (hp : P 0 = 0) (ha : AnalyticAt ℝ Z 0) (hb : AnalyticAt ℝ P 0)
    (hm : AnalyticAt ℝ M 0)
    (hs : ∀ᶠ y in 𝓝 0, ∀ x, ((readData (Z y)).metric c (readPotential (P y)) x).IsSymm) :
    let A := fun y => (readData (Z y)).hamiltonianDensity c
      (readPotential (P y)) (readPotential (M y))
    AnalyticL1 A ∧ AnalyticFlux (fun r y => (readData (Z y)).hamiltonianBall c
      (readPotential (P y)) (readPotential (M y)) r) (fun y => ∫ x, A y x) := by
  intro A
  obtain ⟨hu, hV⟩ := potential_decay hm
  have hd : Decay 14 A := (fieldBounds_of_analytic hz hp ha hb).hamiltonian_decay c hu hV
  refine ⟨hd.analyticL1 (by decide), (hd.ball_derivatives (by decide)).congr ?_⟩
  filter_upwards [hs, (hd.integral (by decide)).1] with y hy hi
  exact ⟨rfl, fun r hr => (Fields.hamiltonianBall_eq _ _ _ _
    ((weighted_spatial_smooth (Z y) (P y) c).1.of_le (by omega)) hy hi hr).symm⟩

theorem chart_hamiltonian_derivatives [FiniteDimensional ℝ E] (C : Chart c)
    (L : E →ₗ[ℝ] Label) (m : E → Potentials) :
    AnalyticFlux (fun r y => (fields (L y)).hamiltonianBall c (C.solve (L y)) (m y) r)
      (C.energy ∘ L) := by
  apply (adm_flux_derivatives C L).congr
  filter_upwards [smallData_plane L C.radii.1] with y hy
  have h := (fields_constraints _ _ _).mpr (C.branch _ hy).2.2.1
  exact ⟨rfl, fun r _ => (Fields.hamiltonianBall_solved _ _ _ _
    (fun x => (h x).2) r).symm⟩

end QG.Geometry
