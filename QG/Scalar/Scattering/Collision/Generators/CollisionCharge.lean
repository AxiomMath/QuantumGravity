import QG.Scalar.Scattering.Collision.Generators.CollisionCommute
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.Clustering.LiftEvent

/-! From conservation of the finite matrix elements to charge conservation
on the full closed generator graph and on every collision phase. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {full : Bool}
variable {U : Set Four} {u v : x.H.E} {D : ℝ} {N : ℕ}

theorem charge_cut_energy (hU : MeasurableSet U) (hu : boundedEnergy x D u) :
    boundedEnergy x D (x.F.charge.P U u) := by
  classical
  apply (boundedEnergy_iff D _).mpr
  intro n
  filter_upwards [x.F.particles _ hU n u, (boundedEnergy_iff D _).mp hu n] with k hk h₀ h
  rw [hk, h₀ h, ite_self]

theorem charge_cut_count (hU : MeasurableSet U) (hu : finiteCount x N u) :
    finiteCount x N (x.F.charge.P U u) := by
  classical
  apply (finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [x.F.particles _ hU n u, (finiteCount_iff N _).mp hu n hn] with k hk h₀
  simpa only [h₀, Pi.zero_apply, ite_self] using hk

private theorem generator_charge_core (g : GeneratorLaw p A full) (hU : MeasurableSet U)
    (hu : u ∈ collisionCore x) (h : Graph x.K.operator u v) :
    x.F.charge.P U u ∈ collisionCore x ∧
      Graph x.K.operator (x.F.charge.P U u) (x.F.charge.P U v) := by
  obtain ⟨N, D, huD, huN⟩ := hu
  have hc : x.F.charge.P U u ∈ collisionCore x :=
    ⟨N, D, charge_cut_energy hU huD, charge_cut_count hU huN⟩
  have hd := g.1 hc
  refine ⟨hc, hd, ?_⟩
  let y := x.K.operator ⟨x.F.charge.P U u, hd⟩
  have he : (fun w => ⟪w, y⟫_ℂ) = (fun w => ⟪w, x.F.charge.P U v⟫_ℂ) := by
    refine Continuous.ext_on (dense_collisionCore x)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_
    rintro w ⟨M, E, hwE, hwM⟩
    have hu' := (boundedEnergy_iff (max D E) u).mpr fun n =>
      ((boundedEnergy_iff D u).mp huD n).mono fun _ hk hgt => hk ((le_max_left D E).trans_lt hgt)
    have hw' := (boundedEnergy_iff (max D E) w).mpr fun n =>
      ((boundedEnergy_iff E w).mp hwE n).mono fun _ hk hgt => hk ((le_max_right D E).trans_lt hgt)
    have hu'' := (finiteCount_iff (max N M) u).mpr fun n hn =>
      (finiteCount_iff N u).mp huN n (by omega)
    have hw'' := (finiteCount_iff (max N M) w).mpr fun n hn =>
      (finiteCount_iff M w).mp hwM n (by omega)
    calc
      ⟪w, y⟫_ℂ = _ := g.2.1 _ _ _ _ _ (charge_cut_energy hU hu') hw'
        (charge_cut_count hU hu'') hw'' ⟨hd, rfl⟩
      _ = _ := liftElement_event p _ _ hU u w
      _ = ⟪x.F.charge.P U w, v⟫_ℂ := (g.2.1 _ _ _ _ _ hu' (charge_cut_energy hU hw')
        hu'' (charge_cut_count hU hw'') h).symm
      _ = ⟪w, x.F.charge.P U v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (x.F.charge.symm _ hU).adjoint_eq]
  exact ext_inner_left ℂ (congrFun he)

theorem generator_charge (g : GeneratorLaw p A full) (hU : MeasurableSet U)
    (h : Graph x.K.operator u v) :
    Graph x.K.operator (x.F.charge.P U u) (x.F.charge.P U v) := by
  let S := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph x.K.operator z.1 z.2}
  let T := x.F.charge.P U
  have hmap : Set.MapsTo (Prod.map T T) S S := fun _ hz =>
    generator_charge_core g hU hz.1 hz.2
  exact (g.2.2.1 _ _).mpr (hmap.closure (T.continuous.prodMap T.continuous)
    ((g.2.2.1 _ _).mp h))

theorem collision_charge (g : GeneratorLaw p A full) (t : ℝ) :
    Transported x.F.charge x.F.charge (collisionUnitary x t) := by
  intro U hU u
  exact (collision_commute_of_graph (x.F.charge.P U) (fun _ _ h => generator_charge g hU h) t u).symm

theorem collision_translation (g : GeneratorLaw p A full) (t : ℝ) (y : Four) (v : x.H.E) :
    collision x t (freeTranslation x y v) = freeTranslation x y (collision x t v) :=
  Spectral.transportBounded (collision_charge g t) (Recognition.charBB _ y) v

theorem collision_energy (g : GeneratorLaw p A full) (t : ℝ) :
    Transported x.F.energy x.F.energy (collisionUnitary x t) := by
  intro V hV v
  rw [x.F.totalEnergy _ hV]
  exact collision_charge g t _ (measurable_fst hV) v

end QG.Scalar.Scattering
