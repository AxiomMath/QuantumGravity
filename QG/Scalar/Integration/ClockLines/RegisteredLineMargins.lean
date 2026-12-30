import QG.Scalar.Integration.ClockLines.RegisteredLinePaidLaunch
import QG.Scalar.Integration.ClockLines.RegisteredLineAperture
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceHighEnergyRead

/-! Active aperture and exterior bounds on the same high-band representatives. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open Fields QG.Scalar.Geometry
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_add
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

variable (L : LineLaunch D N)

/-- Leave strict space between the floor and the actual aperture. -/
def LineLaunch.δ (j : ℕ) : ℝ :=
  (4 * (L.bank ((D.schedule N).m j)).l⁻¹ + 1)⁻¹

theorem LineLaunch.δ_bounds (j : ℕ) :
    0 < L.δ j ∧ L.δ j ≤ 1 ∧ 2 * L.δ j < (L.bank ((D.schedule N).m j)).l := by
  let l := (L.bank ((D.schedule N).m j)).l
  have hl : 0 < l := (L.bank _).lPositive
  have h : 1 ≤ 4 * l⁻¹ + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h, ?_⟩
  change 2 * (4 * l⁻¹ + 1)⁻¹ < l
  rw [← div_eq_mul_inv, div_lt_iff₀ (zero_lt_one.trans_le h), mul_add, ← mul_assoc,
    mul_comm l (4 : ℝ), mul_assoc, mul_inv_cancel₀ hl.ne']
  linarith

theorem LineLaunch.δ_slow : subpower atTop r (fun j => (L.δ j)⁻¹) 0 := by
  simp only [LineLaunch.δ, inv_inv]
  exact tubeRatio_subpower_add (tubeRatio_subpower_mul (tubeRatio_subpower_const 4)
    (lineAperture_reciprocal_subpower L.bank L.outer)) (tubeRatio_subpower_const 1)

theorem LineLaunch.edge_slow : subpower atTop r (fun j => (L.V.stage j).edge⁻¹) 0 := by
  let s := D.schedule N
  have hSlow : subpower atTop r (fun j => 2 * s.band j) 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_const 2) (s.slow s.band (by simp)).2.1
  intro ε hε
  filter_upwards [hSlow ε hε, eventually_ge_atTop s.floor] with j hBand hj
  have hMatch := regularEnergyGate_probeMatch_of_stageMatches _ (L.matchesStage j)
  rw [abs_of_nonneg (inv_nonneg.mpr (L.V.stage j).edgePositive.le), hMatch.edge]
  exact (L.bank (s.m j)).fixedCost_bounds.2.2.2.2.2.2.1.trans
    ((L.outer j hj).trans ((le_abs_self _).trans hBand))

theorem LineLaunch.support (j : ℕ) (hj : (D.schedule N).floor ≤ j) :
    ∀ i k, ((D.schedule N).band j)^2 < ‖k‖ → (L.V.stage j).probe i k = 0 := by
  let s := D.schedule N
  let B := L.bank (s.m j)
  have hb : 1 ≤ s.band j := by
    linarith [s.aperture j, Real.log_nonneg (show 1 ≤ r j from one_le_pow₀ (by norm_num))]
  have hOut : B.outer ≤ (s.band j)^2 := by
    nlinarith only [B.fixedCost_bounds.2.1.trans (L.outer j hj), hb, sq_nonneg (s.band j - 1)]
  intro i k hk
  rw [(regularEnergyGate_probeMatch_of_stageMatches _ (L.matchesStage j)).probe i]
  exact B.outerSupport _ k (hOut.trans_lt hk)

/-- The branch may be either the reference or the fitted path. On
every active dyad the aperture is strictly above the floor and both
translated powers are below threshold off one common ball. -/
theorem LineLaunch.margins (P : FittedPath (D.schedule N) a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F) :
    let s := D.schedule N
    ∀ i, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, active R j → ∀ f : Bool,
      let S := L.V.stage j
      let u := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      s.floor ≤ j ∧ Amplitude u ∧
      (∀ x : screenSpace, frameRep x =ᵐ[volume] u →
        2 * L.δ j < physicalTraceNativeNormalizer (nativeRadialScalarStage S)
          (signedFreeNativeHighEnergy (s.band j) x)) ∧
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        probePower S.probe (S.project (DS.translate y u)) ≤ S.edge / 2 ∧
        probePower S.probe (DS.translate y u) ≤ S.edge / 2 := by
  intro s i
  have hMatch (i : Bool) : ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹ :=
    (L.mismatch P hP i).mono fun _ h t ht => (h t ht).2
  have hA := lineAperture_floor D N L.V L.bank L.matchesStage L.outer P hMatch i
  have hBand : ∀ᶠ j in atTop, s.band j ≤ r j := by
    filter_upwards [(s.slow s.band (by simp)).2.1 1 one_pos] with j hj
    simpa only [zero_add, Real.rpow_one] using (le_abs_self _).trans hj
  have hLate := eventually_active_stage_of_eventually
    ((((eventually_ge_atTop s.floor).and hBand).and L.V.reference).mono fun _ hj _ _ => hj)
  filter_upwards [hA, hLate, regularHeatScheduledTube_mismatch_quarter P one_pos hMatch,
    P.follows i] with R hAperture hClock hMismatch hFollows t ht j hj f S u
  obtain ⟨⟨hLive, hSmall⟩, hRef⟩ := hClock j hj
  have hu : Amplitude u := by
    apply NativePlaneLocality.amplitude_native (active_real_pos hj)
    cases f
    · exact ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.2.1
    · exact (hFollows t ht).2.1
  refine ⟨hLive, hu, ?_, ?_⟩
  · intro x hx
    have hHigh : frameRep (signedFreeNativeHighBand (s.band j) x) =ᵐ[volume]
        registeredTrace_highBand (s.band j) u := by
      refine (signedFreeNativeHighBand_read (s.band j) x).trans ?_
      filter_upwards [hx] with k hk
      by_cases h : ‖k‖ ≤ (s.band j)^2 <;> simp [registeredTrace_highBand, hk, h]
    exact (L.δ_bounds j).2.2.trans_le ((hAperture t ht j hj f).2 _ hHigh)
  · let T := (L.bank (s.m j)).template
    have h := regularEnergyGate_probeMatch_of_stageMatches _ (L.matchesStage j)
    have hFee := L.exterior j hLive
    refine (lineExterior_price a T).choose_spec.2 S h.count h.probe h.edge
      ((by decide : 1 ≤ 2).trans (L.V.depth j hLive)) hFee (hFee.trans hSmall)
      (fun z _ => by rw [show S.project = _ from L.V.project j])
      (referenceActivationCost_mono hRef (min_le_right _ _)) hj i hu t ht ?_
    have hb : 1 ≤ s.band j := by
      linarith [s.aperture j, Real.log_nonneg (show 1 ≤ r j from one_le_pow₀ (by norm_num))]
    exact (hMismatch j hj i f t ht).le.trans
      ((div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans
        (div_le_div_of_nonneg_left one_pos.le (zero_lt_one.trans_le hb) (le_self_pow₀ hb (by decide))))

end QG.Scalar.Integration.RegisteredClockBlocks
