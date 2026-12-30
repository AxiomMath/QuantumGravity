import QG.Scalar.Fields.Returns.Laws.FiniteCounts
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSurroundingRadial
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Canonical.FactorBounds
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral
import QG.Scalar.Scattering.RegisteredPrescription

/-! Strong low-energy identity and eventual energy graph bounds for the
dilation-conjugated comparison on the calibrated radial registration. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering.RadialRegistration

open ScalarModel Boson Recognition Canonical QG.Spectral Fields

section
-- The fixed-count rate and homogeneous carry enter together.
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private rareReturn_cutoff_sup rareReturn_full_collision_band_count
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount
open private installedCollision_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (fix : ∀ v, boundedEnergy x 1 v → f.particle.symm v = v)

include hF h g hp he fix

private theorem rate {D : ℝ} (hD : 1 ≤ D) {N : ℕ} {v : x.H.E}
    (hv : boundedEnergy x D v) (hn : finiteCount x N v) :
    ∃ M : ℝ → ℝ, subpower atTop id M 0 ∧ ∀ᶠ L in atTop,
      x.F.energy.graphBound 0 (spectralComparison x L v - v) (M L / L) := by
  obtain ⟨G⟩ := hp.gated
  obtain ⟨η, hη, C, hC, hRate⟩ := QG.Scalar.Integration.rareReturn_radial_fixedCount_of_installed_lower
    h g R G hp.rows hp.ordinary R.low.shifts.small.1 hp.half hp.shifts (le_refl 0) N
  have hSub := radialSubpower_const D
  obtain ⟨M, hM, hPrice⟩ := rareReturn_closingSurrounding_radial_uniform S hF R
    (le_refl 0) hη.1 hC hη.2 hRate (fun _ => D) (fun _ => ‖v‖)
    (Eventually.of_forall fun _ => hD) hSub (radialSubpower_const _)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hPrice, rareReturn_closingSurrounding_eventual_floor one_pos hSub,
    eventually_gt_atTop (0 : ℝ)] with L price hOne hL
  have hE : boundedEnergy x (D/L) (x.F.scaling L v) := by
    have hcap := rareReturn_reached_comoving_cap S hF hL D (x.F.scaling L v)
    rwa [LinearIsometryEquiv.symm_apply_apply, hv, eq_comm] at hcap
  have hN : finiteCount x N (x.F.scaling L v) := by
    unfold finiteCount
    rw [QG.Scalar.Integration.fock_number_scaling x.F hL measurableSet_Iic, hn]
  have hPrice' := price _ hE hN ((x.F.scaling L).norm_map v).le false
  simpa only [spectralComparison, he, LinearIsometryEquiv.trans_apply,
    fix _ (boundedEnergy_mono hOne hE), Bool.false_eq_true, ite_false,
    map_sub, LinearIsometryEquiv.symm_apply_apply] using hPrice'

private theorem carry (hf : FactorBounds f) {m : ℝ} (hm : 0 < m) :
    ∃ q C : ℝ, m ≤ q ∧ 0 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph ((S.fock (L*c.hbar)).energy.power q) v z →
      (S.fock (L*c.hbar)).energy.graphBound m (x.energyMap v) (C*‖z‖) := by
  obtain ⟨G⟩ := hp.gated
  have hB := R.low.shifts.small.1
  obtain ⟨M, hM, hPrice⟩ := rareReturn_full_collision_band_count h (c.mass * R.M.B)
  obtain ⟨D, hD, hCut⟩ := rareReturn_cutoff_sup R.ϑ
  have hK := installedCollision_operator_eq h g
  obtain ⟨K, hK₀, hCarry⟩ := rareReturn_reached_radial_carry_homogeneous R G
    h.ratio_eq h.mark_radius hp.rows g (occupationRadialCarrier_restScreen x R.ϑ _)
    hB hp.half hp.shifts hD hCut hM hm (fun n u v hu hn hv => hPrice n u v hu hn (hK ▸ hv))
  have hGraph := graphControl_trans (hf f.particle (by simp)).2 (hf f.radial (by simp)).1
  rw [he]
  exact rareReturn_reached_outer_radial_carry S hF f.particle.symm
    (lt_min one_pos (half_pos hB)) hm.le hK₀
    (fun v hv => fix v (boundedEnergy_mono (min_le_left _ _) hv))
    (fun hu => hCarry (rareReturn_closingSurrounding_lower_projection
      ((min_le_right _ _).trans_lt (half_lt_self hB)) hu)) hGraph

end

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}

/-- The calibrated comparison tends strongly to the identity. For each
output energy order a single input order and bound work on a tail in the dilation. -/
theorem Calibrated.lowIdentity (h : Calibrated p A f W start) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : Assigned x f) (hf : Canonical.FactorBounds f)
    (R : Canonical.RadialProduct.Data p A f) (hp : LowerClockPrescription R.low) :
    Fields.lowIdentity x.F.energy (Fields.spectralComparison x) := by
  have hFix (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle.symm v = v :=
    (h.fixed v (Or.inr (Or.inl hv))).2
  refine ⟨?_, ?_⟩
  · have hCore (v : x.H.E) (hv : v ∈ collisionCore x) :
        Tendsto (fun L => spectralComparison x L v) atTop (𝓝 v) := by
      obtain ⟨N, D, hEnergy, hCount⟩ := hv
      obtain ⟨M, hM, hRate⟩ := rate S hF h.core h.generator R hp ha.1 hFix
        (le_max_left 1 D) (boundedEnergy_mono (le_max_right 1 D) hEnergy) hCount
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hRate, rareReturn_closingSurrounding_eventual_floor (half_pos hε) hM]
        with L hPrice hSmall
      obtain ⟨y, hy, hyNorm⟩ := hPrice
      rw [powerZero] at hy
      rw [dist_eq_norm, hy]
      exact (hyNorm.trans hSmall).trans_lt (half_lt_self hε)
    intro v
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hThird : 0 < ε / 3 := by positivity
    obtain ⟨u, huDist, huCore⟩ := Metric.dense_iff.mp (dense_collisionCore x) v _ hThird
    have huv : dist u v < ε / 3 := Metric.mem_ball.mp huDist
    filter_upwards [Metric.tendsto_nhds.mp (hCore u huCore) _ hThird] with L hLu
    calc
      _ ≤ dist (spectralComparison x L v) (spectralComparison x L u) +
          dist (spectralComparison x L u) u + dist u v := dist_triangle4 _ _ _ _
      _ < ε := by
        rw [(spectralComparison x L).isometry.dist_eq, dist_comm v u]
        linarith
  · intro m
    by_cases hm : m = 0
    · subst m
      refine ⟨0, 1, zero_le_one, Eventually.of_forall fun L v z hz => ?_⟩
      rw [Nat.cast_zero, powerZero] at hz
      subst z
      refine ⟨spectralComparison x L v, ?_, ?_⟩
      · rw [Nat.cast_zero, powerZero]
      · rw [one_mul, LinearIsometryEquiv.norm_map]
    · have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      obtain ⟨q, C, _, hC, hCarry⟩ := carry S hF h.core h.generator R hp ha.1 hFix hf hmPos
      obtain ⟨k, hk⟩ := exists_nat_ge q
      refine ⟨k, C, hC, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      intro v z hz
      have hLPos : 0 < L := zero_lt_one.trans_le hL
      obtain ⟨u, hu, huNorm⟩ := powerMono (freeOrbit x.F c.quantum).positive hk hz
      have huComoving : Graph ((S.fock c.hbar).energy.power q) v u := by
        rw [← hF]
        exact hu
      have huLab := (rareReturn_ordered_scaledGraph S c hLPos q (S.scaling L v) (S.scaling L u)).mpr
        (by simpa only [LinearIsometryEquiv.symm_apply_apply] using huComoving)
      have hOut := rareReturn_ordered_scaledPrice S c hLPos (hCarry hL huLab)
      rw [LinearIsometryEquiv.norm_map] at hOut
      obtain ⟨y, hy, hyNorm⟩ := hOut
      refine ⟨y, ?_, hyNorm.trans (mul_le_mul_of_nonneg_left huNorm hC)⟩
      rw [spectralComparison, hF]
      exact hy


namespace Selection
open Witness QG.Approximation ParticleCalibration

variable (S : Selection c A)
local notation "V₀" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1800000 in
/-- The low comparison for the actual registered maps, prior to the
choice of the remaining returns, passage to large counts or rare expansion. -/
theorem registeredLowIdentity {D : ℝ} {T : Table c}
    (C : Calibration c S.design.windows S.fit.region.carrierStart D S.blocks.trialPower T)
    {U : UpperClock.Data S.design V₀} (b : PhysicalRadialBounds S.low U)
    (Z V B K O E : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (o s : OperatingData completedHilbert) :
    let F := family C.particle (factor S.core b) Z V B K O E
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let ops := operating S.core o
    let X := QG.Scalar.Integration.finalCut F plans.1 ops
    QG.Scalar.Integration.RegisteredPair F plans.1 plans.2 ops s ∧
      Fields.lowIdentity X.F.energy (Fields.spectralComparison X) := by
  intro F plans ops X
  obtain ⟨reg,hcal,R,_,_,_,_,hp,_⟩ := S.registeredPrescription C b Z V B K O E m k o s
  exact ⟨reg, hcal.lowIdentity completedSectors rfl reg.1.2.2 reg.2.1 R hp⟩

end Selection

end QG.Scalar.Scattering.RadialRegistration
