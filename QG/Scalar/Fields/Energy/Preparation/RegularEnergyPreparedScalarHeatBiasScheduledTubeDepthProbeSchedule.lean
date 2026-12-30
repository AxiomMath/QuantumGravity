import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeProbeBudget
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost

/-! Select and pay native annular tests before each activation plateau. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry
open QG.Scalar.Integration
open private scalar_annular_bound from QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually from QG.Scalar.Integration.Operations.DyadicClockMesh
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option maxHeartbeats 1400000

private theorem probePower_translation_integral_le {n : ℕ} (p : Fin n → Amp)
    (hp : ∀ q, Annular (p q)) (N : Fin n → ℝ)
    (hBound : ∀ q k, ‖p q k sc‖ ≤ N q) {z : Amp} (hz : Amplitude z) :
    Integrable (fun y => probePower p (DS.translate y z)) ∧
      (∫ y, probePower p (DS.translate y z)) ≤
        ((2 * Real.pi) ^ (3 : ℕ) * ∑ q, (N q) ^ 2) * lpNorm (fun k => z k sc) 2 volume ^ 2 := by
  have hSq := (memLp_two_iff_integrable_sq_norm (hz.1 sc).aestronglyMeasurable).mp (hz.1 sc)
  have h (q : Fin n) := scalar_probe_translation_power_integral (hp q) hz
  refine ⟨integrable_finsetSum _ (fun q _ => (h q).1), ?_⟩
  simp only [probePower]
  rw [integral_finsetSum _ (fun q _ => (h q).1)]
  have hEq (q : Fin n) : (∫ y, ‖pairAmp (p q) (scalar (DS.translate y z))‖ ^ 2) =
      (2 * Real.pi) ^ (3 : ℕ) * ∫ k, ‖p q k sc‖ ^ 2 * ‖z k sc‖ ^ 2 := (h q).2
  simp_rw [hEq]
  rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro q _
  simp only [lpNorm_two_sq_complex (hz.1 sc).aestronglyMeasurable, ← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => by positivity) (hSq.const_mul ((N q) ^ 2))
  exact .of_forall fun k => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hBound q k) _) (sq_nonneg _)

/-- Test bank and perturbation constants chosen from both radial reference
branches on one enlarged compact depth slab. -/
structure RegularHeatScheduledTubeDepthProbeBudget {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {σ : Schedule} {j₀ : ℕ} (T : Stage σ j₀) (m : ℕ) where
  count : ℕ
  probe : Fin count → Amp
  probes : ∀ q, Annular (probe q) ∧ scalar (probe q) = probe q ∧ radialScalar (probe q)
  edge : ℝ
  edgePositive : 0 < edge
  outer : ℝ
  outerNonneg : 0 ≤ outer
  outerSupport : ∀ q k, outer < ‖k‖ → probe q k = 0
  integralPrice : ℝ
  integralPriceNonneg : 0 ≤ integralPrice
  integralBound : ∀ z : Amp, Amplitude z →
    Integrable (fun y => probePower probe (DS.translate y z)) ∧
    (∫ y, probePower probe (DS.translate y z)) ≤
      integralPrice * lpNorm (fun k => z k sc) 2 volume ^ 2
  d : ℝ
  dPositive : 0 < d
  H : ℝ
  HPositive : 0 < H
  l : ℝ
  lPositive : 0 < l
  K : ℝ
  KNonneg : 0 ≤ K
  power : ∀ i : Bool, ∀ t ∈ regularHeatScheduledTubeSlab a m i, ∀ L ∈ Icc (1 / 4 : ℝ) 4,
    4 * edge ≤ probePower probe (L • dilate L (toAmp units ((a.ref i).evolution.y t)))
  margin : ∀ i : Bool, ∀ t ∈ regularHeatScheduledTubeSlab a m i, ∀ L ∈ Icc (1 / 4 : ℝ) 4,
    ∀ u : Amp, Amplitude u →
    let v := L • dilate L (toAmp units ((a.ref i).evolution.y t))
    lpNorm (fun k => u k sc - v k sc) 2 volume < d →
      regularHeatScheduledTubeProbeRow probe (fun x => T.cutoff (T.edge / edge * x)) u v H l K

namespace RegularHeatScheduledTubeDepthProbeBudget

variable {J : ℝ} {a : QG.Canonical.BH.Pair J} {σ : Schedule} {j₀ : ℕ}
  {T : Stage σ j₀} {m : ℕ}

/-- The template cutoff rescaled to the bank's selected positive edge. -/
def cutoff (P : RegularHeatScheduledTubeDepthProbeBudget a T m) (x : ℝ) : ℝ :=
  T.cutoff (T.edge / P.edge * x)

open private probe_cutoff_rescale from QG.Scalar.Geometry.Radial.Mesh.RadialNativeProbeInstall

theorem cutoffStep (P : RegularHeatScheduledTubeDepthProbeBudget a T m) :
    step P.cutoff P.edge (2 * P.edge) :=
  probe_cutoff_rescale T.cutoffStep T.edgePositive P.edgePositive

/-- Costs of support, aperture, perturbation and probe norms, in the
native units at the selected depth. -/
def fixedCost (P : RegularHeatScheduledTubeDepthProbeBudget a T m) : ℝ :=
  4 * P.outer + P.d⁻¹ + P.H + P.l⁻¹ + P.K + P.edge⁻¹ + P.integralPrice +
    P.count + (∑ q, normAmp (P.probe q)) + ∑ q, normAmp (toAmp units (P.probe q)) ^ 2

theorem fixedCost_bounds (P : RegularHeatScheduledTubeDepthProbeBudget a T m) :
    0 ≤ P.fixedCost ∧ 4 * P.outer ≤ P.fixedCost ∧ P.d⁻¹ ≤ P.fixedCost ∧
      P.H ≤ P.fixedCost ∧ P.l⁻¹ ≤ P.fixedCost ∧ P.K ≤ P.fixedCost ∧
      P.edge⁻¹ ≤ P.fixedCost ∧ P.integralPrice ≤ P.fixedCost ∧ (P.count : ℝ) ≤ P.fixedCost ∧
      (∑ q, normAmp (P.probe q)) ≤ P.fixedCost ∧
      (∑ q, normAmp (toAmp units (P.probe q)) ^ 2) ≤ P.fixedCost := by
  have hd := inv_nonneg.mpr P.dPositive.le
  have hH := P.HPositive.le
  have hl := inv_nonneg.mpr P.lPositive.le
  have he := inv_nonneg.mpr P.edgePositive.le
  have hn : (0 : ℝ) ≤ P.count := Nat.cast_nonneg _
  have hNorm : 0 ≤ ∑ q, normAmp (P.probe q) := by unfold normAmp; positivity
  have hEnergy : 0 ≤ ∑ q, normAmp (toAmp units (P.probe q)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hOuter := P.outerNonneg
  have hK := P.KNonneg
  have hI := P.integralPriceNonneg
  dsimp only [fixedCost]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- If the outer support price is within twice the bandwidth, the high
taper equals one wherever any selected annular probe is nonzero. -/
theorem power_taper_eq (P : RegularHeatScheduledTubeDepthProbeBudget a T m)
    {s : Schedule} {j : ℕ} (S : Stage s j) (hPay : 4 * P.outer ≤ 2 * s.band j) (z : Amp) :
    probePower P.probe (weightedAmp z (fun k => S.taper ‖k‖)) = probePower P.probe z := by
  have hPair (q : Fin P.count) :
      pairAmp (P.probe q) (scalar (weightedAmp z (fun k => S.taper ‖k‖))) =
        pairAmp (P.probe q) (scalar z) := by
    unfold pairAmp
    apply integral_congr_ae
    exact .of_forall fun k => by
      by_cases h : P.outer < ‖k‖
      · simp [P.outerSupport q k h]
      · have hk : ‖k‖ ≤ s.band j / 2 := by linarith only [le_of_not_gt h, hPay]
        have ht : S.taper ‖k‖ = 1 := by linarith [S.taperStep.2.2.2.1 _ hk]
        exact Finset.sum_congr rfl fun i _ => by
          cases i <;> simp [scalar, weightedAmp, ht]
  unfold probePower
  simp only [hPair]

end RegularHeatScheduledTubeDepthProbeBudget

/-- Select the bank and prove the original aperture, plateau and Lebesgue
probe bounds on the entire compact native slab, before the clock starts. -/
theorem regularHeatScheduledTube_exists_depth_probes {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} (T : Stage s 0) (m : ℕ) :
    Nonempty (RegularHeatScheduledTubeDepthProbeBudget a T m) := by
  obtain ⟨n, p, e, he, hp, hPower⟩ := regularHeatScheduledTube_select_probes_at_depth a m
  let U := stageWithNativeProbes T T p he hp
  have hHit (i : Bool) (t : ℝ) (ht : t ∈ regularHeatScheduledTubeSlab a m i)
      (L : ℝ) (hL : L ∈ Icc (1 / 4 : ℝ) 4) :
      ∃ y : Space3, 0 < weight U.probe U.cutoff
        (L • dilate L (toAmp units ((a.ref i).evolution.y t))) y := by
    refine ⟨0, ?_⟩
    rw [stage_weight_one_at_placed_origin U]
    · exact zero_lt_one
    · exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) he.le).trans
        (hPower i t ht L hL)
  obtain ⟨d, hd, H, hH, l, hl, K, hK, hMargin⟩ :=
    regularHeatScheduledTube_exists_depth_probe_budget a U m hHit
  choose lo hi hlo hHi hSupp using fun q => (hp q).1.2.2
  let outer := ∑ q, hi q
  have hHi₀ (q : Fin n) : 0 ≤ hi q := ((hlo q).trans (hHi q)).le
  have hOuter (q : Fin n) (k : Space3) (hk : outer < ‖k‖) : p q k = 0 := by
    apply hSupp q k
    intro h
    exact (hk.trans_le h.2).not_ge (Finset.single_le_sum (fun i _ => hHi₀ i) (Finset.mem_univ q))
  choose N _ hBound using fun q => scalar_annular_bound (hp q).1
  exact ⟨{
    count := n
    probe := p
    probes := hp
    edge := e
    edgePositive := he
    outer := outer
    outerNonneg := Finset.sum_nonneg fun q _ => hHi₀ q
    outerSupport := hOuter
    integralPrice := (2 * Real.pi) ^ (3 : ℕ) * ∑ q, (N q) ^ 2
    integralPriceNonneg := by positivity
    integralBound := fun z hz => probePower_translation_integral_le p (fun q => (hp q).1) N hBound hz
    d := d
    dPositive := hd
    H := H
    HPositive := hH
    l := l
    lPositive := hl
    K := K
    KNonneg := hK
    power := hPower
    margin := hMargin
  }⟩

end QG.Scalar.Fields
