import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEntries

/-! The exact physical spin transports vary continuously on each rest shape. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

private theorem continuousAt_boost_fixed (p : Four) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => boostTo Q p) P := by
  have hm : 0 < invariantMass P := invariantMass_pos_of_future P hP
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have cM : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have ci : Continuous (fun Q : Four => ⟪Q.2, p.2⟫_ℝ) := continuous_snd.inner continuous_const
  unfold boostTo
  refine (((continuous_fst.mul continuous_const).add ci).continuousAt.div cM.continuousAt hm.ne').prodMk ?_
  have hcoef : ContinuousAt (fun Q : Four => (p.1 + ⟪Q.2,p.2⟫_ℝ / (Q.1 + invariantMass Q)) /
      invariantMass Q) P :=
    (continuousAt_const.add (ci.continuousAt.div (continuous_fst.add cM).continuousAt
      (add_pos hE hm).ne')).div cM.continuousAt hm.ne'
  exact continuousAt_const.add (hcoef.smul continuous_snd.continuousAt)

private theorem continuousAt_screenTransport_boost (p : Space3) (hp : p ≠ 0)
    (a : Axis) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => screenTransport (boostTo Q) p a) P := by
  let v := axis a - (p a / ‖p‖ ^ 2) • p
  have cb := continuousAt_boost_fixed (0,v) hP
  have ck := continuousAt_boost_fixed (nullVec p) hP
  have hk : 0 < (boostTo P (nullVec p)).1 := momentum_time_pos (pairBoost P hP) hp
  exact cb.snd.sub ((cb.fst.div ck.fst hk.ne').smul ck.snd)

private theorem continuousAt_componentTransport_boost (p : Space3) (hp : p ≠ 0)
    (i j : Component) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => componentTransport (boostTo Q) p i j) P := by
  rcases i with ⟨a,b⟩ | i <;> rcases j with ⟨d,e⟩ | j
  · change ContinuousAt (fun Q => ((screenTransport (boostTo Q) p a d *
      screenTransport (boostTo Q) p b e : ℝ) : ℂ)) P
    have hs (a d : Axis) : ContinuousAt (fun Q => screenTransport (boostTo Q) p a d) P :=
      (PiLp.continuous_apply 2 _ d).continuousAt.comp (continuousAt_screenTransport_boost p hp a hP)
    exact Complex.continuous_ofReal.continuousAt.comp ((hs a d).mul (hs b e))
  all_goals exact continuousAt_const

/-- Extend the rest wave to the ambient total variable to state continuity
at each point where the physical fibre exists. -/
def fixedTotalRestWaveAt (u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (n : ℕ) (q : Shell (2+n)) (i : Spins (2+n)) (P : Four) : ℂ :=
  (((invariantMass P ^ n)⁻¹ : ℝ) : ℂ) *
    transport (boostTo P) q (fixedTotalOccupationSumWave u n q) i

theorem fixedTotalRestWaveAt_eq (u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (n : ℕ) (q : Shell (2+n)) (i : Spins (2+n)) {P : Four} (hP : P ∈ futureCone) :
    fixedTotalRestWaveAt u n q i P = fixedTotalRestWave P hP u n q i := rfl

/-- The pointwise screen transport is continuous at positive timelike totals
for every nonzero-leg rest shape and every spin. -/
theorem continuousAt_fixedTotalRestWaveAt
    (u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future) (n : ℕ)
    (q : Shell (2+n)) (hq : ∀ l, q l ≠ 0) (i : Spins (2+n)) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fixedTotalRestWaveAt u n q i) P := by
  have hm : 0 < invariantMass P := invariantMass_pos_of_future P hP
  have cM : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have cρ : ContinuousAt (fun Q => (((invariantMass Q ^ n)⁻¹ : ℝ) : ℂ)) P :=
    Complex.continuous_ofReal.continuousAt.comp
      ((cM.continuousAt.pow n).inv₀ (pow_ne_zero _ hm.ne'))
  unfold fixedTotalRestWaveAt transport
  refine cρ.mul (tendsto_finsetSum _ fun j _ => ?_)
  refine (tendsto_finsetProd _ fun l _ => ?_).mul tendsto_const_nhds
  exact continuousAt_componentTransport_boost (q l) (hq l) (j l) (i l) hP

/-- The wave continuity holds simultaneously for all spin entries almost
everywhere in the invariant unit-rest occupation measure. -/
theorem ae_continuousAt_fixedTotalRestWaveAt
    (u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future) (n : ℕ) :
    ∀ᵐ q ∂occupationFibreMeasure n (1,0), ∀ i : Spins (2+n),
      ∀ P ∈ futureCone, ContinuousAt (fixedTotalRestWaveAt u n q i) P :=
  (ae_occupationFibreMeasure_legs_ne_zero n (1,0)).mono fun q hq i P hP =>
    continuousAt_fixedTotalRestWaveAt u n q hq i (P := P) hP

end QG.Scalar.Scattering
