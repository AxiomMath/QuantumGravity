import QG.Scalar.Scattering.PhaseSpace.CollisionBoostWave
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import QG.Scalar.Scattering.PhaseSpace.PhysicalWaitLimits

/-! The physical boost preserves the collision core. Invariance of its
finite matrix entries then gives the boost law on the closed graph. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson AnnularFrame

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {full : Bool}

private theorem norm_total_energy {n : ℕ} (p : Shell n) : ‖total p‖ = (total p).1 := by
  apply le_antisymm
  · refine (norm_sum_le _ _).trans ?_
    simp [total, nullVec, Prod.norm_def, Prod.fst_sum]
  · exact (le_abs_self _).trans (norm_fst_le (total p))

theorem freeTotal_boost_bound (L : Lorentz) {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar (momentumMap L ∘ k)).1 ≤
      ‖L.L.toLinearMap.toContinuousLinearMap‖ * (freeTotal c.hbar k).1 := by
  have heq : momentumMap L ∘ (c.hbar • k) = c.hbar • (momentumMap L ∘ k) :=
    funext fun i => momentumMap_smul_positive L c.quantum _
  rw [freeTotal_eq_total, freeTotal_eq_total, ← norm_total_energy, ← norm_total_energy,
    ← heq, ordinary_total_momentumMap]
  exact L.L.toLinearMap.toContinuousLinearMap.le_opNorm _

theorem finiteCount_boost (L : Lorentz) {N : ℕ} {u : x.H.E} (hu : finiteCount x N u) :
    finiteCount x N (x.F.boost L u) := by
  refine (finiteCount_iff _ _).mpr fun n hn => ?_
  have h := (momentumMap_shell_quasi (inverseBoost L) n).ae
    ((wave_boost_vanishes x L n u).and ((finiteCount_iff N u).mp hu n hn))
  filter_upwards [h] with k hk
  simpa only [Function.comp_def, momentum_inverse_right, Pi.zero_apply] using hk.1 hk.2

theorem boundedEnergy_boost (L : Lorentz) {D : ℝ} {u : x.H.E} (hu : boundedEnergy x D u) :
    boundedEnergy x (‖L.L.toLinearMap.toContinuousLinearMap‖ * D) (x.F.boost L u) := by
  refine (boundedEnergy_iff _ _).mpr fun n => ?_
  have h := (momentumMap_shell_quasi (inverseBoost L) n).ae
    ((wave_boost_vanishes x L n u).and ((boundedEnergy_iff D u).mp hu n))
  filter_upwards [h] with k hk hgt
  have hpre : D < (freeTotal c.hbar (momentumMap (inverseBoost L) ∘ k)).1 := by
    by_contra! hle
    have hb := (freeTotal_boost_bound (c := c) L (momentumMap (inverseBoost L) ∘ k)).trans
      (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
    simp only [Function.comp_def, momentum_inverse_right] at hb
    exact hgt.not_ge hb
  simpa only [Function.comp_def, momentum_inverse_right] using hk.1 (hk.2 hpre)

/-- It suffices to compare a common finite Wick sum at the same count.
Neither the test states nor the operator need a separate boost domain. -/
theorem generator_boost_of_lift (g : GeneratorLaw p A full) (L : Lorentz)
    (hLift : ∀ (N : ℕ) (D : ℝ) (u v : x.H.E), boundedEnergy x D u → boundedEnergy x D v →
      finiteCount x N u → finiteCount x N v →
        liftElement p (prescribedBlock A c full) N (x.F.boost L u) (x.F.boost L v) =
          liftElement p (prescribedBlock A c full) N u v)
    (u v : x.H.E) (h : Graph x.K.operator u v) :
    Graph x.K.operator (x.F.boost L u) (x.F.boost L v) := by
  let T := x.F.boost L
  let S := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph x.K.operator z.1 z.2}
  have hmap : Set.MapsTo (Prod.map T T) S S := by
    rintro ⟨a,b⟩ ⟨⟨N,D,haD,haN⟩,hab⟩
    have hc : T a ∈ collisionCore x :=
      ⟨N, _, boundedEnergy_boost L haD, finiteCount_boost L haN⟩
    have hd := g.1 hc
    let y := x.K.operator ⟨T a,hd⟩
    refine ⟨hc, hd, ?_⟩
    have he : (fun w => ⟪w, T.symm y⟫_ℂ) = (fun w => ⟪w, b⟫_ℂ) := by
      refine Continuous.ext_on (dense_collisionCore x)
        (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_
      rintro w ⟨M,E,hwE,hwM⟩
      have haD' := boundedEnergy_mono (le_max_left D E) haD
      have hwE' := boundedEnergy_mono (le_max_right D E) hwE
      have haN' := finiteCount_mono (le_max_left N M) haN
      have hwM' := finiteCount_mono (le_max_right N M) hwM
      calc
        ⟪w, T.symm y⟫_ℂ = ⟪T w, y⟫_ℂ := by rw [← T.inner_map_map w (T.symm y), T.apply_symm_apply]
        _ = _ := g.2.1 _ _ _ _ _ (boundedEnergy_boost L haD') (boundedEnergy_boost L hwE')
          (finiteCount_boost L haN') (finiteCount_boost L hwM') ⟨hd,rfl⟩
        _ = _ := hLift _ _ _ _ haD' hwE' haN' hwM'
        _ = ⟪w, b⟫_ℂ := (g.2.1 _ _ _ _ _ haD' hwE' haN' hwM' hab).symm
    exact T.symm_apply_eq.mp (ext_inner_left ℂ (congrFun he))
  exact (g.2.2.1 _ _).mpr (hmap.closure (T.continuous.prodMap T.continuous)
    ((g.2.2.1 _ _).mp h))

end QG.Scalar.Scattering
