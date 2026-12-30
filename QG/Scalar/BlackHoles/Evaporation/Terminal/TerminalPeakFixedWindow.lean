import QG.Scalar.BlackHoles.Barriers.Apertures.MonopoleTail
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPeakOrbit

/-! Score windows at fixed width in fluctuation units, on the actual cofinal visits. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Witness
open QG.Canonical.BH (origin sourceEnd startTime)
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table arrive oneCollection translatedOrbit)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical Topology

namespace QG.Scalar.Evaporation.TerminalPeakFixedWindow

open QG.Scalar.Microscopic PhysicalStationaryOpening PhysicalCutCenter PhysicalShiftedWindow
open QG.Scalar.Records (thermalPeakGaussianDensityBound)
open AutonomousMomentTransport (StationaryDomain)
open TerminalOldScore (bareEigenvalue scores)
open TerminalPeakOrbit TerminalRetainedPeak TerminalWalkCalibration
open private oldColumnLaw oldAverage_mono walkScoreMeasure_apply
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

open private oldAverage_keyConstant from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedScore

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {P : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L}

private theorem fittedVisit_columnWindow (Z : Sorted N Occ i h) (y : ℝ)
    (k : Live B) (j : Fin (T.atKey k).orient) (hk : k ∈ Z.settings)
    (hR : 0 < R) {S : CompactDesign} {domain : StationaryDomain (T.atKey k).d} {error : ℝ}
    (V : FittedGaussianVisit S (T.atKey k) R (origin B.Y i R) y domain error)
    {floor : ℝ} (hfloor : 0 < floor) (hvariance : floor ≤ V.cut.variance)
    (z : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (oldColumnLaw Z y k j : Measure ℝ).real (Icc (z - w) (z + w)) ≤
      20 * (Real.sqrt (2 * Real.pi * floor))⁻¹ * w + 2 * error := by
  let scale := k.val.2.1 / R
  let shift := Real.log (bareEigenvalue Z k j) / k.val.2.1 - V.cut.center
  let variance := Real.toNNReal V.cut.variance
  have hs : 0 < scale := div_pos V.mass_pos hR
  have hsmin : 1 / 10 ≤ scale := (le_div_iff₀ hR).mpr (by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using sorted_settingMass_lower Z hk)
  have hv : (variance : ℝ) = V.cut.variance := Real.coe_toNNReal _ (hfloor.le.trans hvariance)
  have hv₀ : variance ≠ 0 := by
    intro hvzero
    rw [hvzero, NNReal.coe_zero] at hv
    linarith only [hv, hfloor, hvariance]
  have hdensity : thermalPeakGaussianDensityBound variance ≤
      (Real.sqrt (2 * Real.pi * floor))⁻¹ := by
    unfold thermalPeakGaussianDensityBound
    apply inv_anti₀ (by positivity)
    rw [hv]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvariance (by positivity))
  have hwindow := visitCut_oldColumnLaw_apply Z y k j V.cut.center domain
    V.initial_mem V.mass_pos V.length_pos V.lower_pos V.flight hR
    (S := Icc (z - w) (z + w)) measurableSet_Icc
  change (oldColumnLaw Z y k j : Measure ℝ).real (Icc (z - w) (z + w)) =
    (V.cut.law : Measure ℝ).real
      ((fun t : ℝ => scale * (t + V.cut.center - Real.log (bareEigenvalue Z k j) / k.val.2.1))
        ⁻¹' Icc (z - w) (z + w)) at hwindow
  rw [hwindow, show (fun t : ℝ => scale *
      (t + V.cut.center - Real.log (bareEigenvalue Z k j) / k.val.2.1)) ⁻¹' Icc (z - w) (z + w) =
      Icc ((z - w) / scale + shift) ((z + w) / scale + shift) by
    ext t
    simp only [mem_preimage, mem_Icc, ← div_le_iff₀ hs, ← le_div_iff₀ hs, mul_comm scale]
    dsimp only [shift]
    constructor <;> intro ht <;> exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩]
  have hspan : (z + w) / scale + shift - ((z - w) / scale + shift) = 2 * w / scale := by ring
  have hspan₀ : 0 ≤ 2 * w / scale := div_nonneg (by positivity) hs.le
  have hspan₁ : 2 * w / scale ≤ 20 * w := (div_le_iff₀ hs).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hsmin hw])
  have hgauss := gaussian_window_le hv₀ V.comparison (sub_nonneg.mp (hspan.symm ▸ hspan₀))
  rw [hspan] at hgauss
  refine hgauss.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * floor))⁻¹ * (20 * w) :=
      mul_le_mul hdensity hspan₁ hspan₀ (by positivity)
    _ = _ := by ring

/-- The Gaussian window and the excluded columns are charged in the
original bare mixture. Width zero counts the actual atom. -/
theorem walkScoreMeasure_retainedVisit_window (Z : Sorted N Occ i h) (y : ℝ)
    (S : ℕ → CompactDesign) (radius b m cap : ℝ) (hR : 0 < R)
    {floor ε : ℝ} (hfloor : 0 < floor) (hε : 0 ≤ ε)
    (hvisit : ∀ k ∈ dyadVisitRetainedKeys Z S radius b m cap, 0 < Z.bareWeight k →
      ∃ (domain : StationaryDomain (T.atKey k).d) (error : ℝ)
        (V : FittedGaussianVisit (S k.val.1) (T.atKey k) R (origin B.Y i R) y domain error),
        floor ≤ V.cut.variance ∧ error ≤ ε)
    (z : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (walkScoreMeasure Z y).real (Icc (z - w) (z + w)) ≤
      20 * (Real.sqrt (2 * Real.pi * floor))⁻¹ * w + 2 * ε +
        ∑ k ∈ Z.settings \ dyadVisitRetainedKeys Z S radius b m cap, Z.bareWeight k := by
  let fitted (k : Live B) := VisitRetained T i R (S k.val.1) radius b m cap k
  let bound := 20 * (Real.sqrt (2 * Real.pi * floor))⁻¹ * w + 2 * ε
  rw [walkScoreMeasure_apply, ← oldColumnTail_visitRetained_eq]
  calc
    _ ≤ oldAverage Z (fun k _ => if fitted k then bound else 1) := by
      apply oldAverage_mono
      intro k hk hwgt j
      by_cases hf : fitted k
      · rw [ite_eq_left hf]
        have hk' := (mem_dyadVisitRetainedKeys Z S radius b m cap k).mpr ⟨hk, hf⟩
        obtain ⟨domain, error, V, hv, he⟩ := hvisit k hk' hwgt
        exact (fittedVisit_columnWindow Z y k j hk hR V hfloor hv z hw).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num)))
      · rw [ite_eq_right hf]
        exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
    _ = bound * oldColumnMass Z (fun k _ => fitted k) +
        oldColumnTail Z (fun k _ => fitted k) := by
      rw [oldColumnMass, oldColumnTail]
      simp only [oldAverage_keyConstant]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hf : fitted k <;> simp [hf, mul_comm]
    _ ≤ _ := by
      have hmass := (oldColumnMass_le_total Z (fun k _ => fitted k)).trans
        (retained_bareWeight_sum_le_one Z Z.settings)
      have hb : 0 ≤ bound := by dsimp only [bound]; positivity
      exact add_le_add (mul_le_of_le_one_right hb hmass) le_rfl

section Cofinal

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}
  {C : CofinalVisitParameters B i} {A : RoundedTail D accept}
  {maxTime : ℝ} {hmax₀ : 0 < maxTime}

/-- A fixed positive variance floor on the retained Gaussian visits
gives a fixed-width window and the slope estimate on the selected read. -/
theorem eventually_sorted_fixedWindow (ready : CofinalVisitReady C A maxTime hmax₀)
    {floor ε : ℝ} (hfloor₀ : 0 < floor) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (defaults : EarlyRoundedDefaults A)
      {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
      (hfloor : charts.floor ≤ B.clock.s.floor),
      let T := (A.family defaults charts copy hfloor).table
      let S := fun j => fixedStageCompactDesign (A.stage j) maxTime hmax₀
      ∀ {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
        {P : Placement Y T} {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
        {L : Chart P} {N : Link P L} (Z : Sorted N Occ i h) (y : ℝ),
      |y - pageDate B.pair F i| ≤ C.radius →
      (∀ k ∈ dyadVisitRetainedKeys Z S C.radius C.b C.m C.cap, 0 < Z.bareWeight k →
        ∀ (domain : StationaryDomain (T.atKey k).d)
          (V : FittedGaussianVisit (S k.val.1) (T.atKey k) R (origin B.Y i R) y domain
            (visitStageGaussianError (A.stage k.val.1))), floor ≤ V.cut.variance) →
      ∀ {sourceLoss arrivalLoss orbitError : ℝ},
        arrive (T := T) Occ i h arrivalLoss C.arrivalTolerance →
        1 - sourceLoss ≤ (B.Y.μ (startTime B R) (visitBareLaunch Occ i h)).real
          (PhysicalArrival.sourceLabels B i R C.totalTolerance) →
        0 ≤ orbitError → startTime B R ≤ Z.col →
        translatedOrbit P Occ i h Z.col orbitError 0 (ket 0) →
      let tail := (Real.sqrt (sourceLoss + arrivalLoss) + orbitError) ^ 2
      let price := fun w : ℝ => 20 * (Real.sqrt (2 * Real.pi * floor))⁻¹ * w + 2 * ε + tail
      (∀ z w : ℝ, 0 ≤ w → (walkScoreMeasure Z y).real (Icc (z - w) (z + w)) ≤ price w) ∧
      (∀ {εcol δ Ccol : ℝ}, oneCollection Z εcol δ Ccol →
        ∀ {a b u loss : ℝ}, 0 < u → 0 < a + b →
        (-a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * u) -
          clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
        (a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * (-u)) -
          clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
        |(scores Z).prob y - b / (a + b)| ≤ loss / (u * (a + b)) + 2 * price ((a + b) * u) + 3 * δ) := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((visitStageGaussianError_tendsto.comp A.cofinal).eventually_le_const hε)
  filter_upwards [eventually_ge_atTop (4 * r (max ready.dyadFloor j₀)), C.calendar]
    with R hRfloor hcalendar
  intro defaults copies charts copy hfloor T S r₀ p Y P Occ h L N Z y hy hvariance
    sourceLoss arrivalLoss orbitError harrive hsource herr htime horbit tail price
  let W := A.family defaults charts copy hfloor
  let K := dyadVisitRetainedKeys Z S C.radius C.b C.m C.cap
  have hR : 0 < R := (zero_lt_one.trans Occ.floor).trans_le h
  have hdyad (k : Live B) (hk : k ∈ Z.settings) : max ready.dyadFloor j₀ ≤ k.val.1 := by
    by_contra! hlt
    have hactive : R / 4 ≤ r k.val.1 := (Z.active k hk).2.1.1
    have hsmall : r k.val.1 < r (max ready.dyadFloor j₀) := pow_lt_pow_right₀ (by norm_num) hlt
    linarith only [hactive, hsmall, hRfloor]
  have hready (k : Live B) (hk : k ∈ Z.settings) : ready.dyadFloor ≤ k.val.1 :=
    (le_max_left _ _).trans (hdyad k hk)
  have hlaunch : visitLaunchWeight L Occ i h (Z.settings \ K) ≤ sourceLoss + arrivalLoss := by
    refine dyadVisitLaunchWeight_excluded_le_of_arrive Z S C.radius C.b C.m C.cap
      harrive hsource C.totalTolerance_le (C.b_pos.le.trans C.b_lt_m.le)
      hcalendar C.clock_margin C.upper_entry C.lower_entry ?_
    intro k hk htotal hentry
    have hm : (T.atKey k).d = (A.inputs k (ready.tail_floor.trans (hready k hk))).d := by
      change (W.atKey k).d = _
      rw [A.family_atKey defaults charts copy hfloor k (ready.tail_floor.trans (hready k hk))]
    exact ready.measuredDesign k (hready k hk) T hR htotal hentry hm
  have htail : (∑ k ∈ Z.settings \ K, Z.bareWeight k) ≤ tail :=
    dyadVisitRetained_bareWeight_le Z S C.radius C.b C.m C.cap herr htime horbit hlaunch
  have hwindow (z w : ℝ) (hw : 0 ≤ w) :
      (walkScoreMeasure Z y).real (Icc (z - w) (z + w)) ≤ price w := by
    refine (walkScoreMeasure_retainedVisit_window Z y S C.radius C.b C.m C.cap
      hR hfloor₀ hε.le (fun k hk hwgt => ?_) z hw).trans (add_le_add le_rfl htail)
    obtain ⟨hk', hfit⟩ := (mem_dyadVisitRetainedKeys Z S C.radius C.b C.m C.cap k).mp hk
    let domain := stationaryOpening_domain W k
      ((div_nonneg hR.le (by norm_num)).trans (sorted_settingMass_lower Z hk'))
    obtain ⟨_, _, ⟨V⟩⟩ := ready.fittedVisit k (hready k hk') T hR hy hfit domain
    exact ⟨domain, _, V, hvariance k hk hwgt domain V,
      hj₀ k.val.1 ((le_max_right _ _).trans (hdyad k hk'))⟩
  refine ⟨hwindow, ?_⟩
  intro εcol δ Ccol hcollection a b u loss hu hab hplus hminus
  have hXi : Integrable id (walkScoreMeasure Z y) :=
    walkScoreMeasure_integrable Z y fun k _ _ =>
      ⟨(W.atKey k).thresholdGap, Or.inr (Or.inl (W.atKey k).entryBand)⟩
  have htie : (walkScoreMeasure Z y).real (Icc (-((a + b) * u)) ((a + b) * u)) ≤
      price ((a + b) * u) := by
    simpa only [zero_sub, zero_add] using hwindow 0 _ (mul_pos hab hu).le
  exact (originalScore_nearPeak_error_of_retained_window Z y hR hXi hu hab le_rfl htie hplus hminus).trans
    (add_le_add_right (TerminalPeakDeficit.bareWeight_deficit_le_of_collection Z hcollection) _)

end Cofinal

section Variance

open MainMassReference MainWordRelative PhysicalScoreCovariance PhysicalVarianceQuadrature
open AutonomousScoreLimit (Cut)
open AutonomousScoreTransport (rowPair terminalScoreRow)
open AutonomousScoreVariance
open private spacing_mul_mass from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
open private stationaryBinGrid stationaryBinGrid_bounds stationaryBinGrid_card
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace
open private modeMean_pos from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance

open QG.Scalar.Barriers (gamma_monopole_low_le)

private theorem exists_monopoleBand (F : Barrier) {massFloor a H : ℝ}
    (hmass : 0 < massFloor) (ha : 0 < a) (haH : a < H) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 0 < length₂ s →
      d.low ≤ a → H ≤ d.high → 2 * (2 * Real.pi / length₂ s) ≤ H - a →
      ∃ J : Finset Bin, J ⊆ mainBins d ∧ (H - a) / (4 * Real.pi) * length₂ s ≤ (J.card : ℝ) ∧
        ∀ b ∈ J, b.1 = monopole ∧ scaledFrequency s b.2 ∈ Icc a H ∧
          ∀ q ∈ Icc massFloor 2, μ ≤ modeMean d F b q := by
  obtain ⟨τ, hτ, htrans⟩ :=
    compact_transmission_floor F {monopole} (q := 2 * H) (mul_pos hmass ha)
  let den := Real.exp (16 * Real.pi * H) - 1
  have hH := ha.trans haH
  have hden : 0 < den := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  refine ⟨τ / den, div_pos hτ hden, ?_⟩
  intro s d hM hL hlo hhi hgrid
  let ω := s.2.1 * spacing s
  let G := stationaryBinGrid ω a H
  let J := G.image (fun j => (monopole, j))
  have hωeq : ω = 2 * Real.pi / length₂ s := spacing_mul_mass hM hL
  have hω : 0 < ω := hωeq ▸ div_pos (by positivity) hL
  have hcount : (H - a) / (4 * Real.pi) * length₂ s ≤ (J.card : ℝ) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    have hgrid' : 2 * ω ≤ H - a := hωeq.symm ▸ hgrid
    refine le_trans (le_of_eq ?_) (stationaryBinGrid_card hω ha hgrid')
    rw [hωeq]
    field_simp
    ring
  have hbin {b : Bin} (hb : b ∈ J) :
      b.1 = monopole ∧ scaledFrequency s b.2 ∈ Icc a H := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have he : (j : ℝ) * ω = scaledFrequency s j := by unfold ω scaledFrequency IdleLaw.mass; ring
    exact ⟨rfl, he ▸ (stationaryBinGrid_bounds hω ha haH.le hj).2⟩
  refine ⟨J, ?_, hcount, ?_⟩
  · intro b hb
    obtain ⟨hm, hf⟩ := hbin hb
    exact (mem_mainBins_iff d hM hL b).mpr
      ⟨hm.symm ▸ d.allowed.1.1, hlo.trans hf.1, hf.2.trans hhi⟩
  intro b hb
  obtain ⟨hm, hf⟩ := hbin hb
  refine ⟨hm, hf, fun q hq => ?_⟩
  let z := q * scaledFrequency s b.2
  have hq₀ := hmass.trans_le hq.1
  have hz : z ∈ Icc (massFloor * a) (2 * H) :=
    ⟨mul_le_mul hq.1 hf.1 ha.le hq₀.le,
      mul_le_mul hq.2 hf.2 (ha.le.trans hf.1) (by norm_num)⟩
  have hz₀ := (mul_pos hmass ha).trans_le hz.1
  have hr := d.allowed.2.2.2.2.1
  change τ / den ≤ Γ F b.1.type b.1.degree z / (Real.exp (2 * d.rate * z) - 1)
  rw [hm]
  have hΓ := htrans monopole (Finset.mem_singleton_self monopole) z hz
  have hd : 0 < Real.exp (2 * d.rate * z) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) hr.1) hz₀))
  refine div_le_div₀ (hτ.le.trans hΓ) hΓ hd ?_
  unfold den
  apply sub_le_sub_right (Real.exp_le_exp.mpr ?_)
  have hmul := mul_le_mul hr.2.le hz.2 hz₀.le (by positivity : 0 ≤ 4 * Real.pi)
  linarith only [hmul]

private theorem binAverage_le_of_subBand {s : IdleLaw.Setting} {d : Mesh s}
    {J : Finset Bin} (hsub : J ⊆ mainBins d) {band : ℝ} (hL : 0 < length₂ s)
    (hcount : band * length₂ s ≤ (J.card : ℝ)) (f : Bin → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ b ∈ J, k ≤ f b) (hn : ∀ b ∈ mainBins d, 0 ≤ f b) :
    band * k ≤ (∑ b ∈ mainBins d, f b) / length₂ s := by
  apply (le_div_iff₀ hL).mpr
  calc
    _ = (band * length₂ s) * k := by ring
    _ ≤ (J.card : ℝ) * k := mul_le_mul_of_nonneg_right hcount hk
    _ = ∑ b ∈ J, k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ J, f b := Finset.sum_le_sum hb
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hn b hb

/-- Use just the monopole bins in the fixed interior band `[1, 2]`.
The lower bounds survive enlargement of the actual angular and frequency lists. -/
theorem exists_fixedMonopoleBand_floor (F : Barrier) {massFloor κ : ℝ}
    (hmass : 0 < massFloor) (hκ : 0 < κ) :
    ∃ rateFloor covFloor : ℝ, 0 < rateFloor ∧ 0 < covFloor ∧
      ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 0 < length₂ s →
        d.low ≤ 1 → 2 ≤ d.high → 2 * (2 * Real.pi / length₂ s) ≤ 1 →
        ∀ q ∈ Icc massFloor 2, rateFloor ≤ mainMassRate d F q ∧
          ∀ row : Fin 2 → ℝ, row 0 ≤ -κ → 0 ≤ row 1 →
            covFloor ≤ covarianceForm row (mainCovariance d F q) := by
  obtain ⟨μ, hμ, hb⟩ := exists_monopoleBand F hmass (a := 1) (H := 2) (by norm_num) (by norm_num)
  refine ⟨(1 / (4 * Real.pi)) * μ, (1 / (4 * Real.pi)) * (μ * κ ^ 2),
    by positivity, by positivity, ?_⟩
  intro s d hM hL hlo hhi hgrid q hq
  obtain ⟨J, hsub, hcount, hbin⟩ := hb d hM hL hlo hhi (by linarith only [hgrid])
  have hcount' : (1 / (4 * Real.pi)) * length₂ s ≤ (J.card : ℝ) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using hcount
  have hq₀ := hmass.trans_le hq.1
  constructor
  · apply binAverage_le_of_subBand hsub hL hcount' (mainBinRate d F · q) hμ.le
    · intro b hb
      exact ((hbin b hb).2.2 q hq).trans (le_mul_of_one_le_left
        (modeMean_pos d F hM hL (hsub hb) hq₀).le (hbin b hb).2.1.1)
    · intro b hb
      have hf := d.allowed.2.1.le.trans ((mem_mainBins_iff d hM hL b).mp hb).2.1
      exact mul_nonneg hf (modeMean_pos d F hM hL hb hq₀).le
  · intro row hrow₀ hrow₁
    rw [mainCovariance_form]
    apply binAverage_le_of_subBand hsub hL hcount' _ (mul_nonneg hμ.le (sq_nonneg κ))
    · intro b hb
      let m := modeMean d F b q
      let p := rowPair row (modeVector d F b q)
      have hm := modeMean_pos d F hM hL (hsub hb) hq₀
      have hp : κ ≤ p := by
        change κ ≤ row 0 * -scaledFrequency s b.2 + row 1 * Real.log (1 + m⁻¹)
        have hf := (hbin b hb).2.1.1
        have hr := mul_le_mul_of_nonpos_right hrow₀ (neg_nonpos.mpr (zero_le_one.trans hf))
        have hs := mul_le_mul_of_nonneg_left hf hκ.le
        have hl : 0 ≤ Real.log (1 + m⁻¹) := Real.log_nonneg (by
          have : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
          linarith)
        nlinarith only [hr, hs, mul_nonneg hrow₁ hl]
      calc
        _ ≤ m * p ^ 2 := mul_le_mul ((hbin b hb).2.2 q hq) (pow_le_pow_left₀ hκ.le hp 2)
          (sq_nonneg _) hm.le
        _ ≤ m * (1 + m) * p ^ 2 := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hm.le (by linarith only [hm])) (sq_nonneg _)
    · intro b hb
      have := modeMean_pos d F hM hL hb hq₀
      positivity

private theorem covarianceForm_lower_of_subBand {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}
    {J : Finset Bin} (hsub : J ⊆ mainBins d) {q band μ κ : ℝ}
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hq : 0 < q) (hμ : 0 ≤ μ) (hκ : 0 ≤ κ)
    (hcount : band * length₂ s ≤ (J.card : ℝ)) (row : Fin 2 → ℝ)
    (hbin : ∀ b ∈ J, μ ≤ modeMean d F b q ∧ κ ≤ |rowPair row (modeVector d F b q)|) :
    band * (μ * κ ^ 2) ≤ covarianceForm row (mainCovariance d F q) := by
  rw [mainCovariance_form]
  apply binAverage_le_of_subBand hsub hL hcount _ (mul_nonneg hμ (sq_nonneg κ))
  · intro b hb
    let m := modeMean d F b q
    let p := rowPair row (modeVector d F b q)
    have hm := modeMean_pos d F hM hL (hsub hb) hq
    obtain ⟨hmean, hrow⟩ := hbin b hb
    have hp : κ ^ 2 ≤ p ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hκ hrow 2
    calc
      _ ≤ m * p ^ 2 := mul_le_mul hmean hp (sq_nonneg _) hm.le
      _ ≤ m * (1 + m) * p ^ 2 := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hm.le (by linarith only [hm])) (sq_nonneg _)
  · intro b hb
    have := modeMean_pos d F hM hL hb hq
    positivity

/-- Two fixed bands give a covariance floor for every transported row
whose surprisal component is one. At a large positive mass coefficient
the debit dominates in the high band. Below that coefficient the
surprisal dominates in the low band. -/
theorem exists_twoMonopoleBands_covariance_floor (F : Barrier) {massFloor ρ : ℝ}
    (hmass : 0 < massFloor) (hρ : 0 < ρ) :
    ∃ a covFloor : ℝ, 0 < a ∧ 0 < covFloor ∧
      ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 0 < length₂ s →
        ρ ≤ d.rate → d.low ≤ a → 2 ≤ d.high → 2 * (2 * Real.pi / length₂ s) ≤ a →
        ∀ q ∈ Icc massFloor 2, ∀ row : Fin 2 → ℝ, row 1 = 1 →
          covFloor ≤ covarianceForm row (mainCovariance d F q) := by
  obtain ⟨μhigh, hμhigh, hhigh⟩ :=
    exists_monopoleBand F hmass (a := 1) (H := 2) (by norm_num) (by norm_num)
  let C := 1 + Real.log (1 + μhigh⁻¹)
  have hC : 0 < C := by
    have hlog := Real.log_nonneg (show 1 ≤ 1 + μhigh⁻¹ by
      exact le_add_of_nonneg_right (inv_nonneg.mpr hμhigh.le))
    unfold C
    linarith only [hlog]
  let den := Real.exp 1 - 1
  have hden : 0 < den := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  let a := min (1 / 64000 : ℝ) (min (ρ / (80 * den)) (1 / (4 * C)))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (div_pos hρ (by positivity)) (by positivity))
  have ha' : a ≤ 1 / 64000 := min_le_left _ _
  have har : 80 * a * den ≤ ρ := by
    have h := (le_div_iff₀ (show 0 < 80 * den by positivity)).mp
      ((min_le_right _ _).trans (min_le_left _ _) : a ≤ ρ / (80 * den))
    linarith only [h]
  have haC : C * (2 * a) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp
      ((min_le_right _ _).trans (min_le_right _ _) : a ≤ 1 / (4 * C))
    nlinarith only [h]
  obtain ⟨μlow, hμlow, hlow⟩ := exists_monopoleBand F hmass (a := a) (H := 2 * a) ha
    (by linarith only [ha])
  let highFloor := (1 / (4 * Real.pi)) * (μhigh * 1 ^ 2)
  let lowFloor := (a / (4 * Real.pi)) * (μlow * (1 / 2) ^ 2)
  refine ⟨a, min highFloor lowFloor, ha, lt_min (by dsimp only [highFloor]; positivity)
    (by dsimp only [lowFloor]; positivity), ?_⟩
  intro s d hM hL hr hlo hhi hgrid q hq row hr₁
  have hq₀ := hmass.trans_le hq.1
  by_cases hrow : C ≤ row 0
  · obtain ⟨J, hsub, hcount, hbin⟩ := hhigh d hM hL (hlo.trans (by linarith only [ha'])) hhi
      (by linarith only [hgrid, ha'])
    have hcount' : (1 / (4 * Real.pi)) * length₂ s ≤ (J.card : ℝ) := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using hcount
    refine (min_le_left _ _).trans (covarianceForm_lower_of_subBand hsub hM hL hq₀
      hμhigh.le zero_le_one hcount' row fun b hb => ?_)
    let m := modeMean d F b q
    let k := scaledFrequency s b.2
    have hm : μhigh ≤ m := (hbin b hb).2.2 q hq
    refine ⟨hm, ?_⟩
    have hk : 1 ≤ k := (hbin b hb).2.1.1
    have hlog := Real.log_le_log (show 0 < 1 + m⁻¹ by
      have := inv_nonneg.mpr (hμhigh.le.trans hm)
      positivity) (add_le_add le_rfl (inv_anti₀ hμhigh hm))
    have hDebit : C ≤ row 0 * k :=
      hrow.trans (le_mul_of_one_le_right (hC.le.trans hrow) hk)
    apply le_abs.mpr
    right
    change 1 ≤ -(row 0 * -k + row 1 * Real.log (1 + m⁻¹))
    rw [hr₁, one_mul]
    dsimp only [C] at hDebit
    linarith only [hDebit, hlog]
  have hbound : 2 * a ≤ d.high := le_trans (by linarith only [ha']) hhi
  obtain ⟨J, hsub, hcount, hbin⟩ := hlow d hM hL hlo hbound (by linarith only [hgrid])
  have hcount' : (a / (4 * Real.pi)) * length₂ s ≤ (J.card : ℝ) := by
    simpa only [two_mul, add_sub_cancel_right] using hcount
  refine (min_le_right _ _).trans (covarianceForm_lower_of_subBand hsub hM hL hq₀
    hμlow.le (by norm_num : 0 ≤ (1 / 2 : ℝ)) hcount' row fun b hb => ?_)
  let k := scaledFrequency s b.2
  let z := q * k
  let m := modeMean d F b q
  obtain ⟨hmono, hk, hmean⟩ := hbin b hb
  refine ⟨hmean q hq, ?_⟩
  have hk₀ : 0 < k := ha.trans_le hk.1
  have hz₀ : 0 < z := mul_pos hq₀ hk₀
  have hz : z ≤ 4 * a := by
    have h := mul_le_mul hq.2 hk.2 hk₀.le (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination h
  have hm : 0 < m := hμlow.trans_le (hmean q hq)
  have hdim : 2 * ρ * z ≤ Real.exp (2 * d.rate * z) - 1 := by
    have he := Real.add_one_le_exp (2 * d.rate * z)
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)) hz₀.le
    linarith only [he, hh]
  have hupper : m ≤ 20 * z / ρ := by
    change Γ F b.1.type b.1.degree z / (Real.exp (2 * d.rate * z) - 1) ≤ _
    rw [hmono]
    have hlim : z ≤ 1 / 16000 := by linarith only [hz, ha']
    calc
      _ ≤ (40 * z ^ 2) / (2 * ρ * z) :=
        div_le_div₀ (by positivity) (gamma_monopole_low_le F hz₀ hlim) (by positivity) hdim
      _ = _ := by field_simp; ring
  have hsmall : m ≤ den⁻¹ := hupper.trans ((div_le_iff₀ hρ).mpr (by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hden).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ 20 * den by positivity), har]))
  have hinv : den ≤ m⁻¹ := by
    have h := inv_anti₀ hm hsmall
    rwa [inv_inv] at h
  have hlog : 1 ≤ Real.log (1 + m⁻¹) := by
    have he : Real.exp 1 ≤ 1 + m⁻¹ := by dsimp only [den] at hinv; linarith only [hinv]
    exact (Real.log_exp (1 : ℝ)).symm.le.trans (Real.log_le_log (Real.exp_pos _) he)
  apply le_abs.mpr
  left
  change 1 / 2 ≤ row 0 * -k + row 1 * Real.log (1 + m⁻¹)
  rw [hr₁, one_mul]
  have hlowRow := mul_le_mul_of_nonpos_right (le_of_not_ge hrow) (neg_nonpos.mpr hk₀.le)
  have hsmallDebit := (mul_le_mul_of_nonneg_left hk.2 hC.le).trans haC
  linarith only [hlowRow, hlog, hsmallDebit]

private theorem cutVariance_lower_of_terminalSlice (W : Cut F) {duration covFloor : ℝ}
    (hduration : 0 < duration) (hM : 0 < W.setting.2.1) (hL : 0 < length₂ W.setting)
    (hcov : W.covariance = mainCovariance W.mesh F) :
    let finish := gridDate W.startDate (W.contactLength / W.radius ^ 2) W.steps
    let terminal := W.flow finish
    let row := fun t => continuousScoreRow W.drift (terminalScoreRow W.mesh terminal) terminal (W.flow t)
    let integrand := fun t => covarianceForm (row t) (W.covariance (W.flow t))
    W.startDate ≤ finish - duration →
    (∀ t ∈ Icc W.startDate finish, 0 < W.flow t) →
    (∀ t ∈ Icc (finish - duration) finish, covFloor ≤ integrand t) →
    IntervalIntegrable integrand volume W.startDate finish →
    duration * covFloor ≤ W.variance := by
  intro finish terminal row integrand hstart hpositive hfloor hint
  have hfinish : finish - duration ≤ finish := by linarith only [hduration]
  have hfirst := hint.mono_set (show uIcc W.startDate (finish - duration) ⊆ uIcc W.startDate finish by
    rw [uIcc_of_le hstart, uIcc_of_le (hstart.trans hfinish)]
    exact Icc_subset_Icc_right hfinish)
  have hlast := hint.mono_set (show uIcc (finish - duration) finish ⊆ uIcc W.startDate finish by
    rw [uIcc_of_le hfinish, uIcc_of_le (hstart.trans hfinish)]
    exact Icc_subset_Icc_left hstart)
  have hnonneg : 0 ≤ ∫ t in W.startDate..(finish - duration), integrand t := by
    apply intervalIntegral.integral_nonneg hstart
    intro t ht
    change 0 ≤ covarianceForm (row t) (W.covariance (W.flow t))
    rw [hcov]
    exact mainCovariance_nonneg W.mesh F hM hL
      (hpositive t ⟨ht.1, ht.2.trans hfinish⟩) (row t)
  have hlastFloor : duration * covFloor ≤ ∫ t in (finish - duration)..finish, integrand t := by
    rw [show duration * covFloor = ∫ _ : ℝ in (finish - duration)..finish, covFloor by
      rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; ring]
    exact intervalIntegral.integral_mono_on hfinish intervalIntegrable_const hlast hfloor
  change duration * covFloor ≤ ∫ t in W.startDate..finish, integrand t
  rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hlast]
  linarith only [hnonneg, hlastFloor]

/-- On a fixed terminal interval, the two resolved monopole bands give
a common variance floor even when the first component of the row varies
with the stage. -/
theorem exists_twoBand_terminalSlice_variance_floor (F : Barrier) {massFloor ρ duration : ℝ}
    (hmass : 0 < massFloor) (hρ : 0 < ρ) (hduration : 0 < duration) :
    ∃ a vmin : ℝ, 0 < a ∧ 0 < vmin ∧ ∀ (W : Cut F),
      0 < W.setting.2.1 → 0 < length₂ W.setting → ρ ≤ W.mesh.rate →
      W.mesh.low ≤ a → 2 ≤ W.mesh.high → 2 * (2 * Real.pi / length₂ W.setting) ≤ a →
      W.covariance = mainCovariance W.mesh F →
      let finish := gridDate W.startDate (W.contactLength / W.radius ^ 2) W.steps
      let terminal := W.flow finish
      let row := fun t => continuousScoreRow W.drift (terminalScoreRow W.mesh terminal) terminal (W.flow t)
      let integrand := fun t => covarianceForm (row t) (W.covariance (W.flow t))
      W.startDate ≤ finish - duration →
      (∀ t ∈ Icc W.startDate finish, 0 < W.flow t) →
      (∀ t ∈ Icc (finish - duration) finish, W.flow t ∈ Icc massFloor 2) →
      IntervalIntegrable integrand volume W.startDate finish →
      vmin ≤ W.variance := by
  obtain ⟨a, covFloor, ha, hcovFloor, hmono⟩ := exists_twoMonopoleBands_covariance_floor F hmass hρ
  refine ⟨a, duration * covFloor, ha, mul_pos hduration hcovFloor, ?_⟩
  intro W hM hL hr hlo hhi hgrid hcov finish terminal row integrand hstart hpositive hband hint
  refine cutVariance_lower_of_terminalSlice W hduration hM hL hcov hstart hpositive
    (fun t ht => ?_) hint
  change covFloor ≤ covarianceForm (row t) (W.covariance (W.flow t))
  rw [hcov]
  exact hmono W.mesh hM hL hr hlo hhi hgrid (W.flow t) (hband t ht) (row t) rfl

open MainMassFlight MainMassReference PhysicalCompactRate
open QG.Canonical.BH.IdleLaw (Opening stepAt)

/-- The opening-relative age bound from the Page flight calculation
keeps the actual fitted flow in the fixed positive mass band through
the registered cut. The slot rounding is one-sided in this estimate. -/
theorem fittedVisit_flow_mem_of_cubic_age {s : IdleLaw.Setting} {P : Opening B s}
    {S : CompactDesign} {R u y : ℝ} {domain : StationaryDomain P.d} {ε : ℝ}
    (V : FittedGaussianVisit S P R u y domain ε) {b m cap : ℝ}
    (hbuffer : P.d.x₀ + 2 * S.margin ≤ b) (hbm : b ≤ m)
    (hentry : m ≤ IdleLaw.mass s P.initial / s.2.1)
    (hentryUpper : IdleLaw.mass s P.initial / s.2.1 ≤ 2) (hcap : 0 < cap)
    (hrate : ∀ q ∈ Icc b m, q ^ 2 * mainMassRate P.d F q ≤ cap)
    (hage : visitElapsed P R u y ≤ (m ^ 3 - b ^ 3) / (3 * cap)) :
    let W := V.cut
    let finish := gridDate W.startDate (W.contactLength / W.radius ^ 2) W.steps
    ∀ t ∈ Icc W.startDate finish, W.flow t ∈ Icc b 2 := by
  intro W finish t ht
  let start := IdleLaw.mass s P.initial / s.2.1
  have hlo : P.d.x₀ + S.margin ≤ b := by linarith only [hbuffer, S.margin_pos]
  have hcut := V.flight.travelTime_cubic_lower (cutoff := b) hlo le_rfl hbm hentry hcap hrate
  have hclock := (stepAt_time_bounds P R u y V.mass_pos V.length_pos).2.trans (hage.trans hcut)
  have htime : t - W.startDate ≤ travelTime (mainMassRate P.d F) start b := by
    have ht' := ht.2
    change t ≤ W.startDate + (stepAt P R u y : ℝ) * physicalStep s at ht'
    linarith only [hclock, ht']
  have hhit := V.flight.position_travelTime (x := b) ⟨hlo, hbm.trans hentry⟩
  change V.flight.position (t - W.startDate) ∈ Icc b 2
  exact ⟨hhit.symm.le.trans (V.flight.position_antitone htime),
    (V.flight.position_mem _).2.trans hentryUpper⟩

open PhysicalThird (mainEntropyRate mainEntropyRate_continuousOn)
open QG.Scalar.Barriers (gamma_smooth)

/-- The continuous covariance on an installed finite flight is integrable
on the actual time interval. Only pointwise positivity of its mass rate
on the traversed mass band is needed for the row denominator. -/
private theorem fittedVisit_variance_integrable {s : IdleLaw.Setting} {P : Opening B s}
    {S : CompactDesign} {R u y : ℝ} {domain : StationaryDomain P.d} {ε : ℝ}
    (V : FittedGaussianVisit S P R u y domain ε) {b : ℝ} (hb : 0 < b)
    (hRatePos : ∀ q ∈ Icc b 2, 0 < mainMassRate P.d F q) :
    let W := V.cut
    let finish := gridDate W.startDate (W.contactLength / W.radius ^ 2) W.steps
    let terminal := W.flow finish
    let row := fun t => continuousScoreRow W.drift (terminalScoreRow W.mesh terminal) terminal (W.flow t)
    (∀ t ∈ Icc W.startDate finish, W.flow t ∈ Icc b 2) →
    IntervalIntegrable (fun t => covarianceForm (row t) (W.covariance (W.flow t)))
      volume W.startDate finish := by
  intro W finish terminal row hband
  have hstart : W.startDate ≤ finish := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg W.contactLength_nonneg (sq_nonneg _)))
  refine ContinuousOn.intervalIntegrable_of_Icc hstart ?_
  let band := Icc b (2 : ℝ)
  let r (q : ℝ) := continuousScoreRow (physicalDrift P.d F)
    (terminalScoreRow P.d terminal) terminal q
  have hflow : Continuous W.flow :=
    V.flight.position_continuous.comp (continuous_id.sub continuous_const)
  have hm (j : Bin) (hj : j ∈ mainBins P.d) : ContinuousOn (modeMean P.d F j) band := by
    let k := scaledFrequency s j.2
    have hk : 0 < k := P.d.allowed.2.1.trans_le
      ((mem_mainBins_iff P.d V.mass_pos V.length_pos j).mp hj).2.1
    have hΓ : ContinuousOn (Γ F j.1.type j.1.degree) (Ioi (0 : ℝ)) :=
      (gamma_smooth F j.1.high 0).continuousOn
    have harg : Continuous (fun q : ℝ => q * k) := continuous_id.mul_const _
    have hΓ' := hΓ.comp (s := band) harg.continuousOn
      (fun q hq => show 0 < q * k from mul_pos (hb.trans_le hq.1) hk)
    have hden : Continuous (fun q : ℝ => Real.exp (2 * P.d.rate * (q * k)) - 1) := by fun_prop
    have hρ := P.d.allowed.2.2.2.2.1.1
    exact hΓ'.div hden.continuousOn fun q hq => (sub_pos.mpr
      (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) hρ) (mul_pos (hb.trans_le hq.1) hk)))).ne'
  have hflowRate : ContinuousOn (mainMassRate P.d F) band := by
    unfold mainMassRate
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro j hj
    exact (hm j hj).const_mul (scaledFrequency s j.2)
  have hEntropy : ContinuousOn (mainEntropyRate P.d F) band :=
    (mainEntropyRate_continuousOn P.d F V.mass_pos V.length_pos).mono (fun q hq => hb.trans_le hq.1)
  have hrow₀ : ContinuousOn (fun q => r q 0) band := by
    change ContinuousOn (fun q =>
      ((terminalScoreRow P.d terminal 0) * (-mainMassRate P.d F terminal) +
        1 * (mainEntropyRate P.d F terminal - mainEntropyRate P.d F q)) / (-mainMassRate P.d F q)) band
    simp only [one_mul]
    exact (continuousOn_const.add (continuousOn_const.sub hEntropy)).div hflowRate.neg
      (fun q hq => (neg_ne_zero.mpr (hRatePos q hq).ne'))
  have hcov : ContinuousOn (fun q => covarianceForm (r q) (mainCovariance P.d F q)) band := by
    simp_rw [mainCovariance_form]
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro j hj
    have hmode := hm j hj
    have hlog : ContinuousOn (fun q => Real.log (1 + (modeMean P.d F j q)⁻¹)) band := by
      have hinv : ContinuousOn (fun q => (modeMean P.d F j q)⁻¹) band :=
        hmode.inv₀ (fun q hq => (modeMean_pos P.d F V.mass_pos V.length_pos hj (hb.trans_le hq.1)).ne')
      exact (continuousOn_const.add hinv).log fun q hq => (by
        have := (modeMean_pos P.d F V.mass_pos V.length_pos hj (hb.trans_le hq.1)).le
        positivity : 0 < 1 + (modeMean P.d F j q)⁻¹).ne'
    have hprojection : ContinuousOn (fun q => rowPair (r q) (modeVector P.d F j q)) band := by
      change ContinuousOn (fun q =>
        r q 0 * -scaledFrequency s j.2 + 1 * Real.log (1 + (modeMean P.d F j q)⁻¹)) band
      exact (hrow₀.mul_const _).add (hlog.const_mul 1)
    exact (hmode.mul (continuousOn_const.add hmode)).mul (hprojection.pow 2)
  exact hcov.comp hflow.continuousOn hband

end Variance

section Selection

open MainMassFlight MainMassReference PhysicalCompactRate
open QG.Canonical.BH (atExhaustion)
open QG.Canonical.BH.IdleLaw (Opening stepAt)
open QG.Scalar.Barriers (alpha_pos sigmaRate_pos)
open QG.Scalar.Records (peak_localized)
open private meshReciprocal meshReciprocal_tendsto from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private exists_visit_rateBand from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalPeakCoverage

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}

/-- The Page radius controls the literal unrounded age for all retained
visits, before fitting or rounding. -/
def PageVisitAgeBound (C : CofinalVisitParameters B i) : Prop :=
  ∀ (T : Table B) {R y : ℝ}, 0 < R → |y - pageDate B.pair F i| ≤ C.radius →
    ∀ (k : Live B) (S : CompactDesign), VisitRetained T i R S C.radius C.b C.m C.cap k →
      visitElapsed (T.atKey k) R (origin B.Y i R) y ≤ (C.m ^ 3 - C.b ^ 3) / (3 * C.cap)

/-- Pay one pulse's Page, rate and Gaussian thresholds before drawing
the jointly accepted dyad. The witness predicate can be conjoined
with the tests for a second pulse or another part of the selection. -/
theorem exists_cofinalVisitReady_stageSupply (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime) :
    ∃ (C : CofinalVisitParameters B i) (paid : ℕ → ℕ → Prop),
      PageVisitAgeBound C ∧ (∀ k, ∀ᶠ j in atTop, paid k j) ∧
      ∀ A : RoundedTail D accept,
        (∀ j, A.floor ≤ j → paid (A.stage j) j) →
        Nonempty (CofinalVisitReady C A maxTime hmax₀) := by
  obtain ⟨he, hp, hbefore⟩ := pageElapsed_interior B.pair F i
  have hα := alpha_pos F
  obtain ⟨b, m, cap, hb, hbm, hm, hc, hflight⟩ := exists_cubic_flight_margin he hα hbefore
  let upper := min maxTime ((m ^ 3 - b ^ 3) / (3 * cap))
  obtain ⟨floor, hf, radius, hr, hwindow⟩ :=
    exists_visitElapsed_window (F := F) (v := v) (f := f) (J := J)
      (sub_pos.mp hp) (lt_min hmax hflight)
  obtain ⟨Mstep, hstep⟩ := eventually_small_visit_blocks hf
  obtain ⟨η, hη, ε, hε, τ, hτ, hη₁, hclock, hupper, hlower, hcalendar⟩ :=
    exists_fixedStage_arrival_margins (B := B) i (hb.trans hbm) hm hr
  obtain ⟨gap, hg, hlocalize⟩ := peak_localized B.pair F i hα (sigmaRate_pos F) hr
  let C : CofinalVisitParameters B i :=
    ⟨floor, radius, gap, b, m, cap, η, ε, τ, hf, hr, hg, hb, hbm, hm, hc,
      hη, hε, hτ, hη₁, hclock, hupper, hlower, hcalendar, hlocalize⟩
  have hage : PageVisitAgeBound C := by
    intro T R y hR hy k S hret
    exact (hwindow (T.atKey k) hR hy hret.1 hret.2.1).2.trans (min_le_right _ _)
  choose Mband hband using fun k : ℕ =>
    exists_visit_rateBand (v := v) (f := f) (J := J) (fixedStageCompactDesign k maxTime hmax₀) F
  choose Mscore hscore using fun k : ℕ =>
    exists_fittedVisit_gaussian_uniform (B := B) (fixedStageCompactDesign k maxTime hmax₀) hf
      (show 0 < visitStageGaussianError k by unfold visitStageGaussianError; positivity)
  have hStage : ∀ᶠ k : ℕ in atTop,
      (∃ Mmin : ℝ, ∀ {S : Schedule} {s : IdleLaw.Setting},
        ∀ (L : LivePartnerLayout S s) (d : StageDesign), Mmin ≤ s.2.1 →
          ∀ z ∈ Icc b m, z ^ 2 * mainMassRate (d.mesh L k) F z ≤ cap) ∧
      meshReciprocal k ≤ b ∧ meshReciprocal k / 4 ≤ τ :=
    (eventually_fixedStage_mainMassRate_cap F hb (hb.trans hbm) hc).and
      ((meshReciprocal_tendsto.eventually_le_const hb).and
        ((meshReciprocal_tendsto.div_const (4 : ℝ)).eventually_le_const
          (by simpa only [zero_div] using hτ)))
  obtain ⟨K, hk₀⟩ := eventually_atTop.mp hStage
  choose MRate hrate using fun k (hk : K ≤ k) => (hk₀ k hk).1
  let threshold (k : ℕ) (hk : K ≤ k) := max (MRate k hk) (max Mstep (max (Mband k) (Mscore k)))
  let paid (k j : ℕ) : Prop := ∀ hk : K ≤ k, threshold k hk ≤ 0.45 * r j
  have hpaid (k : ℕ) : ∀ᶠ j : ℕ in atTop, paid k j := by
    have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    by_cases hk : K ≤ k
    · filter_upwards [ht.eventually_ge_atTop (threshold k hk / 0.45)] with j hj hk'
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.45)).mp hj |>.trans_eq (mul_comm _ _)
    · exact Eventually.of_forall fun _ hk' => (hk hk').elim
  refine ⟨C, paid, hage, hpaid, fun A hA => ?_⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (tendsto_atTop.mp A.cofinal K)
  let jmin := max A.floor j₀
  have hf₀ : A.floor ≤ jmin := le_max_left _ _
  have hstage (a : Live B) (ha : jmin ≤ a.val.1) : K ≤ A.stage a.val.1 :=
    hj₀ a.val.1 ((le_max_right _ _).trans ha)
  have hmass (a : Live B) (ha : jmin ≤ a.val.1) :
      threshold (A.stage a.val.1) (hstage a ha) ≤ a.val.2.1 :=
    (hA a.val.1 (hf₀.trans ha) (hstage a ha)).trans a.property.2.1.1
  refine ⟨⟨jmin, hf₀, ?_, ?_⟩⟩
  · intro a ha T R hR htotal hentry hmesh
    let k := A.stage a.val.1
    let L := A.layout a (hf₀.trans ha)
    have hk : K ≤ k := hstage a ha
    have hmesh' : (T.atKey a).d = (D k).mesh L k := hmesh.trans (A.inputs_mesh a (hf₀.trans ha))
    have hnorm := measured_visit_entry_lower T a i hR (hb.trans hbm).le htotal hentry hlower
    obtain ⟨hδ, hx⟩ := fixedStage_mesh_visit_margins hmax₀ L (D k)
    have hfit := fixedStage_visitDesignFit hmax₀ (T.atKey a) L (D k) hmesh'
      ((hk₀ k hk).2.1.trans (hbm.le.trans hnorm))
    refine ⟨?_, hfit, ?_, ?_⟩
    · rw [hmesh', hδ]
      exact (hk₀ k hk).2.2
    · rw [hmesh', hx]
      exact (hk₀ k hk).2.1
    · rw [hmesh']
      exact hrate k hk L (D k) ((le_max_left _ _).trans (hmass a ha))
  · intro a ha T R y hR hy S hret domain
    let k := A.stage a.val.1
    let P := T.atKey a
    have hbudget := (le_max_right (MRate k (hstage a ha)) _).trans (hmass a ha)
    obtain ⟨hopen, hscale, hdesign, hentry, hcut, hstart, hcap⟩ := hret
    obtain ⟨hM, hL, hstep', hblock⟩ := hstep a.val ((le_max_left _ _).trans hbudget)
    have hrest := (le_max_right Mstep _).trans hbudget
    obtain ⟨flight⟩ := hband k P ((le_max_left _ _).trans hrest) hdesign hentry
    have ht := flight.travelTime_cubic_lower (by linarith only [S.margin_pos])
      hcut hbm.le hstart (hα.trans hc) hcap
    obtain ⟨hlo, hup⟩ := hwindow P hR hy hopen hscale
    obtain ⟨hfit, htime⟩ := cutFit_of_visitElapsed P R (origin B.Y i R) y hf hM hL hstep' hblock
      hdesign hlo (hup.trans (min_le_min le_rfl ht))
    exact ⟨hfit, htime, hscore k P R (origin B.Y i R) y ((le_max_right _ _).trans hrest)
      hentry hfit htime domain⟩

/-- Choose the original joint rounded dyad once, retaining the
opening-relative age bound that is used in the Page fit. -/
theorem exists_roundedTail_cofinalVisitReady_withAge (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s) (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept)
      (_ : CofinalVisitReady C A maxTime hmax₀),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      PageVisitAgeBound C := by
  obtain ⟨C, paid, hage, hpaid, hready⟩ :=
    exists_cofinalVisitReady_stageSupply (D := D) (accept := accept) i hmax₀ hmax
  let jointPaid (k j : ℕ) (E : RoundedDyad D accept k j) := joint k j E ∧ paid k j
  have hsupply (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, jointPaid k j E := by
    filter_upwards [supply k, hpaid k] with j hj hpay
    obtain ⟨E, hE⟩ := hj
    exact ⟨E, hE, hpay⟩
  obtain ⟨A, hA⟩ := exists_roundedTail_joint D accept hmesh jointPaid hsupply
  obtain ⟨ready⟩ := hready A fun j hj => (hA j hj).2
  exact ⟨C, A, ready, fun j hj => (hA j hj).1, hage⟩

open MainMassReference MainMassFlight
open AutonomousScoreLimit (Cut)
open AutonomousScoreVariance (gridDate)

/-- The Page age and the fixed duration carried by the same cofinal
selection give a common lower variance bound at all its retained
visits, uniformly in the observation radius and registered date. -/
theorem eventually_fittedVisit_variance_floor {C : CofinalVisitParameters B i}
    {A : RoundedTail D accept} {maxTime : ℝ} {hmax₀ : 0 < maxTime}
    (ready : CofinalVisitReady C A maxTime hmax₀) (hage : PageVisitAgeBound C) :
    ∃ floor > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ (defaults : EarlyRoundedDefaults A)
      {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
      (hfloor : charts.floor ≤ B.clock.s.floor),
      let T := (A.family defaults charts copy hfloor).table
      let S := fun j => fixedStageCompactDesign (A.stage j) maxTime hmax₀
      ∀ {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
        {P : Placement Y T} {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
        {L : Chart P} {N : Link P L} (Z : Sorted N Occ i h) (y : ℝ),
      |y - pageDate B.pair F i| ≤ C.radius →
      ∀ k ∈ dyadVisitRetainedKeys Z S C.radius C.b C.m C.cap, 0 < Z.bareWeight k →
        ∀ (domain : StationaryDomain (T.atKey k).d)
          (V : FittedGaussianVisit (S k.val.1) (T.atKey k) R (origin B.Y i R) y domain
            (visitStageGaussianError (A.stage k.val.1))), floor ≤ V.cut.variance := by
  obtain ⟨a, floor, ha, hfloor₀, hbound⟩ := exists_twoBand_terminalSlice_variance_floor F
    (ρ := 1) C.b_pos zero_lt_one C.duration_pos
  obtain ⟨rateFloor, _, hrateFloor, _, hrate⟩ :=
    exists_fixedMonopoleBand_floor F C.b_pos (κ := 1) zero_lt_one
  let tol := min a (1 / 2)
  have htol : 0 < tol := lt_min ha (by norm_num)
  obtain ⟨jmin, hjmin⟩ := eventually_atTop.mp (stagedStationaryMesh_eventually_dense A.cofinal monopole tol htol)
  obtain ⟨Mmin, hMmin⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (4 * Real.pi / tol)))
  refine ⟨floor, hfloor₀, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * r (max ready.dyadFloor jmin)),
    eventually_ge_atTop (10 * Mmin)] with R hRdyad hRmass
  intro defaults copies charts copy hfloor T S r₀ p Y P Occ h L N Z y hy k hk _ domain V
  obtain ⟨hk', hfit⟩ := (mem_dyadVisitRetainedKeys Z S C.radius C.b C.m C.cap k).mp hk
  have hR : 0 < R := (zero_lt_one.trans Occ.floor).trans_le h
  have hdyad : max ready.dyadFloor jmin ≤ k.val.1 := by
    by_contra! hlt
    have hactive : R / 4 ≤ r k.val.1 := (Z.active k hk').2.1.1
    have hsmall : r k.val.1 < r (max ready.dyadFloor jmin) := pow_lt_pow_right₀ (by norm_num) hlt
    linarith only [hactive, hsmall, hRdyad]
  have hkready : ready.dyadFloor ≤ k.val.1 := (le_max_left _ _).trans hdyad
  have hkfloor : A.floor ≤ k.val.1 := ready.tail_floor.trans hkready
  have hspec := hjmin k.val.1 ((le_max_right _ _).trans hdyad) (A.layout k hkfloor)
    (D (A.stage k.val.1)).C (D (A.stage k.val.1)).A (D (A.stage k.val.1)).C_gt_one
    (D (A.stage k.val.1)).C_price (D (A.stage k.val.1)).A_large
  have hmesh := roundedFamily_fixedStage_mesh A defaults charts copy hfloor k hkfloor rfl
  let W := V.cut
  have hlo : W.mesh.low ≤ tol := by
    change (T.atKey k).d.low ≤ tol
    rw [hmesh]
    exact hspec.2.1
  have hhi : 2 ≤ W.mesh.high := by
    have hhigh := hspec.2.2.1
    have htol' : tol ≤ 1 / 2 := min_le_right _ _
    have h := one_div_le_one_div_of_le htol htol'
    change 2 ≤ (T.atKey k).d.high
    rw [hmesh]
    exact (by norm_num : (2 : ℝ) ≤ 1 / (1 / 2)).trans (h.trans hhigh)
  have hr : 1 ≤ W.mesh.rate := by
    have hrate' : 4 * Real.pi - ((D (A.stage k.val.1)).mesh
        (A.layout k hkfloor) (A.stage k.val.1)).rate ≤ tol := hspec.2.2.2.2.2.2
    have htol' : tol ≤ 1 / 2 := min_le_right _ _
    have hπ := Real.pi_gt_three
    change 1 ≤ (T.atKey k).d.rate
    rw [hmesh]
    linarith only [hrate', hπ, htol']
  have hlog := hMmin k.val.2.1 (by linarith only [hRmass, sorted_settingMass_lower Z hk'])
  have hL : Real.log k.val.2.1 ≤ length₂ k.val :=
    le_self_pow₀ ((le_max_left _ _).trans hlog) (by decide)
  have hgrid : 2 * (2 * Real.pi / length₂ k.val) ≤ tol := by
    rw [← mul_div_assoc, div_le_iff₀ V.length_pos]
    have hb := ((div_le_iff₀ htol).mp ((le_max_right _ _).trans hlog)).trans
      (mul_le_mul_of_nonneg_right hL htol.le)
    linarith only [hb]
  have htol₁ : tol ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hpos : ∀ q ∈ Icc C.b 2, 0 < mainMassRate (T.atKey k).d F q :=
    fun q hq => hrateFloor.trans_le
      (hrate (T.atKey k).d V.mass_pos V.length_pos (hlo.trans htol₁) hhi (hgrid.trans htol₁) q hq).1
  have hcut := fittedVisit_flow_mem_of_cubic_age V hfit.2.2.2.2.1 C.b_lt_m.le
    hfit.2.2.2.2.2.1 ((div_le_iff₀ V.mass_pos).mpr hfit.2.2.2.1)
    ((alpha_pos F).trans C.cap_gt) hfit.2.2.2.2.2.2
    (hage T hR hy k (S k.val.1) hfit)
  have htime := (ready.fittedVisit k hkready T hR hy hfit domain).2.1
  let finish := gridDate W.startDate (W.contactLength / W.radius ^ 2) W.steps
  have hstart : W.startDate ≤ finish - C.duration := by
    change W.startDate ≤ W.startDate + (stepAt (T.atKey k) R (origin B.Y i R) y : ℝ) *
      physicalStep k.val - C.duration
    linarith only [htime]
  exact hbound W V.mass_pos V.length_pos hr (hlo.trans (min_le_left _ _)) hhi
    (hgrid.trans (min_le_left _ _)) rfl hstart
    (fun t ht => C.b_pos.trans_le (hcut t ht).1)
    (fun t ht => hcut t ⟨hstart.trans ht.1, ht.2⟩)
    (fittedVisit_variance_integrable V C.b_pos hpos hcut)

/-- The joint supply selects one physical family. Its original reached
score has fixed-width windows and the near-peak slope bound at every
sufficiently large radius. The positive variance floor is uniform in
the stage and in the observation date in the selected Page band. -/
theorem exists_roundedTail_cofinalFixedPeak (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s) (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept)
      (_ : CofinalVisitReady C A maxTime hmax₀),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      ∃ floor > (0 : ℝ), ∀ ε > (0 : ℝ),
        ∀ᶠ R : ℝ in atTop, ∀ (defaults : EarlyRoundedDefaults A)
          {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
          (hfloor : charts.floor ≤ B.clock.s.floor),
          let T := (A.family defaults charts copy hfloor).table
          ∀ {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
            {P : Placement Y T} {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
            {L : Chart P} {N : Link P L} (Z : Sorted N Occ i h) (y : ℝ),
          |y - pageDate B.pair F i| ≤ C.radius →
          ∀ {sourceLoss arrivalLoss orbitError : ℝ},
            arrive (T := T) Occ i h arrivalLoss C.arrivalTolerance →
            1 - sourceLoss ≤ (B.Y.μ (startTime B R) (visitBareLaunch Occ i h)).real
              (PhysicalArrival.sourceLabels B i R C.totalTolerance) →
            0 ≤ orbitError → startTime B R ≤ Z.col →
            translatedOrbit P Occ i h Z.col orbitError 0 (ket 0) →
          let tail := (Real.sqrt (sourceLoss + arrivalLoss) + orbitError) ^ 2
          let price := fun w : ℝ => 20 * (Real.sqrt (2 * Real.pi * floor))⁻¹ * w + 2 * ε + tail
          (∀ z w : ℝ, 0 ≤ w → (walkScoreMeasure Z y).real (Icc (z - w) (z + w)) ≤ price w) ∧
          (∀ {εcol δ Ccol : ℝ}, oneCollection Z εcol δ Ccol →
            ∀ {a b u loss : ℝ}, 0 < u → 0 < a + b →
            (-a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * u) -
              clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
            (a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * (-u)) -
              clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
            |(scores Z).prob y - b / (a + b)| ≤ loss / (u * (a + b)) + 2 * price ((a + b) * u) + 3 * δ) := by
  obtain ⟨C, A, ready, hjoint, hage⟩ :=
    exists_roundedTail_cofinalVisitReady_withAge i hmax₀ hmax hmesh joint supply
  obtain ⟨floor, hfloor, hvariance⟩ := eventually_fittedVisit_variance_floor ready hage
  refine ⟨C, A, ready, hjoint, floor, hfloor, fun ε hε => ?_⟩
  filter_upwards [eventually_sorted_fixedWindow ready hfloor hε, hvariance] with R hwindow hv
  intro defaults copies charts copy hfloor' T r₀ p Y P Occ h L N Z y hy
  exact hwindow defaults charts copy hfloor' Z y hy (hv defaults charts copy hfloor' Z y hy)

end Selection

end QG.Scalar.Evaporation.TerminalPeakFixedWindow
