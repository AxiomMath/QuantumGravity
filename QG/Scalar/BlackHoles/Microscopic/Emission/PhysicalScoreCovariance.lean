import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalThird
import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreVariance
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Finite-design covariance at the same physical cut as the third-moment estimate. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal NNReal Topology

namespace QG.Scalar.Microscopic.PhysicalScoreCovariance

open QG.Scalar.Evaporation
open QG.Scalar.Barriers
open AutonomousMomentTransport AutonomousMomentBudget AutonomousScoreTransport AutonomousScoreVariance
open AutonomousScoreLimit (Cut)
open PhysicalThird MainMassFlight MainMassReference MainWordRelative TerminalWalkScore
open private covarianceForm_smul from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreVariance
open private frozenBinRatio_pos_lt_one frozenWordWeight_sum_le_one from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
open private wordOn cavityFrequency cavityTransmission cavityFrequency_pos from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private thermalParameter_ratio from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDrift

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The geometric mean on one bin at continuous normalized mass. -/
def modeMean (d : Mesh s) (F : Barrier) (b : Bin) (x : ℝ) : ℝ :=
  let z := x * scaledFrequency s b.2
  Γ F b.1.type b.1.degree z / (Real.exp (2 * d.rate * z) - 1)

/-- Signed debit and geometric surprisal removed or added by one occupation. -/
def modeVector (d : Mesh s) (F : Barrier) (b : Bin) (x : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then -scaledFrequency s b.2 else Real.log (1 + (modeMean d F b x)⁻¹)

/-- The finite `S₀` in unscaled debit/surprisal coordinates, per unit
of normalized contact time. The mixed entries retain the sign. -/
def mainCovariance (d : Mesh s) (F : Barrier) (x : ℝ) (i k : Fin 2) : ℝ :=
  (∑ b ∈ mainBins d, modeMean d F b x * (1 + modeMean d F b x) *
    modeVector d F b x i * modeVector d F b x k) / length₂ s

private theorem modeMean_pos (d : Mesh s) (F : Barrier) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {b : Bin} (hb : b ∈ mainBins d) {x : ℝ} (hx : 0 < x) :
    0 < modeMean d F b x := by
  have hfreq := d.allowed.2.1.trans_le ((mem_mainBins_iff d hM hL b).mp hb).2.1
  have hz := mul_pos hx hfreq
  have hr := d.allowed.2.2.2.2.1.1
  exact div_pos (transmission_bounds F b.1.high hz).1
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

theorem mainCovariance_form (d : Mesh s) (F : Barrier) (x : ℝ) (r : Fin 2 → ℝ) :
    covarianceForm r (mainCovariance d F x) =
      (∑ b ∈ mainBins d, modeMean d F b x * (1 + modeMean d F b x) *
        rowPair r (modeVector d F b x) ^ 2) / length₂ s := by
  have he : mainCovariance d F x = fun i k => (length₂ s)⁻¹ *
      ∑ b ∈ mainBins d, modeMean d F b x * (1 + modeMean d F b x) *
        modeVector d F b x i * modeVector d F b x k := by
    funext i k
    rw [mainCovariance, div_eq_inv_mul]
  rw [he, covarianceForm_smul, covarianceForm_modal_sum, div_eq_inv_mul]

theorem mainCovariance_nonneg (d : Mesh s) (F : Barrier) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {x : ℝ} (hx : 0 < x) (r : Fin 2 → ℝ) :
    0 ≤ covarianceForm r (mainCovariance d F x) := by
  rw [mainCovariance_form]
  exact div_nonneg (Finset.sum_nonneg (fun b hb => by
    have := modeMean_pos d F hM hL hb hx
    positivity)) hL.le

/-- At a main source the exact variance in the full frozen occupation
product equals the modal covariance of the same installed main design. -/
theorem frozenProjection_variance_eq_mainCovariance (g : Gates F d) {m : ℕ}
    (hm : main d m) (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hs : 0 < spacing s)
    (hm₀ : 0 < m) (r : Fin 2 → ℝ) :
    let P := frozenOccupationMeasure g hs hm₀
    let X (a : (g.slots.I m) → ℕ) :=
      rawProjection s (fun i => if i = 0 then s.2.1 * r i else r i)
        (frozenWordWeight g m) (wordOn (g.slots.I m) a)
    Var[X; P] = length₂ s * covarianceForm r (mainCovariance d F (mass s m / s.2.1)) := by
  let row : Fin 2 → ℝ := fun i => if i = 0 then s.2.1 * r i else r i
  let x := mass s m / s.2.1
  dsimp only
  change Var[fun a => rawProjection s row (frozenWordWeight g m) (wordOn (g.slots.I m) a);
    frozenOccupationMeasure g hs hm₀] = length₂ s * covarianceForm r (mainCovariance d F x)
  rw [(frozenProjection_product_moments g hs hm₀ row).2.2, mainCovariance_form,
    mul_div_cancel₀ _ hL.ne', mainBins_eq_allocated g.slots hM hL hm]
  rw [← Finset.sum_coe_sort (g.slots.I m) (fun b : Bin =>
    modeMean d F b x * (1 + modeMean d F b x) * rowPair r (modeVector d F b x) ^ 2)]
  apply Finset.sum_congr rfl
  intro b _
  let q := frozenBinRatio g m b
  let μ := q / (1 - q)
  have hq := frozenBinRatio_pos_lt_one g hs hm₀ b
  have hμ : 0 < μ := div_pos hq.1 (sub_pos.mpr hq.2)
  have hfreq := cavityFrequency_pos g.slots hs m b
  have hmass : 0 < mass s m := mul_pos (Nat.cast_pos.mpr hm₀) hs
  have hrate := d.allowed.2.2.2.2.1.1
  have hΓ : 0 ≤ cavityTransmission g.slots F m b := by
    unfold cavityTransmission
    exact (transmission_bounds F b.val.1.high (mul_pos hmass hfreq)).1.le
  have hz : x * scaledFrequency s b.val.2 = mass s m * mass s b.val.2 := by
    unfold x scaledFrequency
    field_simp
  have hμmode : μ = modeMean d F b.val x := by
    unfold μ q frozenBinRatio
    rw [thermalParameter_ratio hfreq hΓ (by positivity)]
    simp only [modeMean, hz, cavityFrequency, cavityTransmission]
    congr 3
    ring
  have hlog : -Real.log q = Real.log (1 + μ⁻¹) := by
    rw [← Real.log_inv]
    congr 1
    unfold μ
    have hq₀ : q ≠ 0 := hq.1.ne'
    field_simp [hq₀]
    ring
  have hcoef : -row 0 * mass s b.val.2 + row 1 * -Real.log q =
      rowPair r (modeVector d F b.val x) := by
    rw [hlog, hμmode]
    simp only [row, rowPair, modeVector, scaledFrequency, ite_true, one_ne_zero, ite_false]
    ring
  change (-row 0 * mass s b.val.2 + row 1 * -Real.log q) ^ 2 * (μ * (1 + μ)) =
    modeMean d F b.val x * (1 + modeMean d F b.val x) * rowPair r (modeVector d F b.val x) ^ 2
  rw [hcoef, hμmode]
  ring

/-- A single bound for all covariance entries on the compact stage,
uniform in the physical mesh and the traversed normalized masses. -/
theorem mainCovariance_uniform_bound (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H xlo K : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H)
    (hx : 0 < xlo) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 1 ≤ length₂ s →
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H →
      (d.list.card : ℝ) ≤ K → d.list ⊆ modes →
      ∀ x ∈ Icc xlo 2, ∀ i k, |mainCovariance d F x i k| ≤ C := by
  obtain ⟨τ, hτ, htrans⟩ := compact_transmission_floor F modes (q := 2 * H) (mul_pos hx ha)
  let p := xlo * a
  let q := 2 * H
  let μlo := τ / (Real.exp (2 * rmax * q) - 1)
  let μhi := 1 / (Real.exp (2 * ρ * p) - 1)
  let V := max H (Real.log (1 + μlo⁻¹))
  let J := K * (H / (2 * Real.pi) + 1)
  let B := μhi * (1 + μhi) * V * V
  have hp : 0 < p := mul_pos hx ha
  have hq : 0 < q := mul_pos (by norm_num) (ha.trans_le haH)
  have hrmax := hρ.trans_le hr
  have hH := ha.trans_le haH
  have hδhi : 0 < Real.exp (2 * rmax * q) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hδlo : 0 < Real.exp (2 * ρ * p) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hμlo : 0 < μlo := div_pos hτ hδhi
  have hμhi : 0 < μhi := div_pos zero_lt_one hδlo
  have hV : 0 ≤ V := hH.le.trans (le_max_left _ _)
  have hB : 0 ≤ B := by unfold B; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨J * B, mul_nonneg hJ hB, ?_⟩
  intro s d hM hL hrlo hrhi hlo hhi hcard hmodes x hxx i k
  have hL₀ : 0 < length₂ s := zero_lt_one.trans_le hL
  have hbnd (b : Bin) (hb : b ∈ mainBins d) :
      |modeMean d F b x * (1 + modeMean d F b x) *
          modeVector d F b x i * modeVector d F b x k| ≤ B := by
    let z := x * scaledFrequency s b.2
    let μ := modeMean d F b x
    have ⟨hbmode, hfreq⟩ := (mem_mainBins_iff d hM hL₀ b).mp hb
    have hklo := hlo.trans hfreq.1
    have hkhi := hfreq.2.trans hhi
    have hz : z ∈ Icc p q :=
      ⟨mul_le_mul hxx.1 hklo ha.le (hx.le.trans hxx.1),
        mul_le_mul hxx.2 hkhi (ha.le.trans hklo) (by norm_num)⟩
    have hzp := hp.trans_le hz.1
    have hrpos := hρ.trans_le hrlo
    have hδ : 0 < Real.exp (2 * d.rate * z) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hlδ : Real.exp (2 * ρ * p) - 1 ≤ Real.exp (2 * d.rate * z) - 1 := by
      apply sub_le_sub_right
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrlo (by norm_num)) hz.1 hp.le (by positivity)
    have hhδ : Real.exp (2 * d.rate * z) - 1 ≤ Real.exp (2 * rmax * q) - 1 := by
      apply sub_le_sub_right
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrhi (by norm_num)) hz.2 hzp.le (by positivity)
    have hμl : μlo ≤ μ :=
      div_le_div₀ (transmission_bounds F b.1.high hzp).1.le
        (htrans b.1 (hmodes hbmode) z hz) hδ hhδ
    have hμh : μ ≤ μhi :=
      div_le_div₀ zero_le_one (transmission_bounds F b.1.high hzp).2 hδlo hlδ
    have hμp := hμlo.trans_le hμl
    have hv (j : Fin 2) : |modeVector d F b x j| ≤ V := by
      unfold modeVector
      split_ifs
      · rw [abs_neg, abs_of_nonneg (ha.le.trans hklo)]
        exact hkhi.trans (le_max_left _ _)
      · have hlog₀ : 0 ≤ Real.log (1 + μ⁻¹) := Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr hμp.le))
        change |Real.log (1 + μ⁻¹)| ≤ V
        rw [abs_of_nonneg hlog₀]
        exact (Real.log_le_log (by positivity) (add_le_add_right (inv_anti₀ hμlo hμl) 1)).trans
          (le_max_right _ _)
    change |μ * (1 + μ) * modeVector d F b x i * modeVector d F b x k| ≤ B
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ μ * (1 + μ))]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul hμh (add_le_add_right hμh 1) (by positivity) hμhi.le) (hv i)
        (abs_nonneg _) (by positivity)) (hv k) (abs_nonneg _) (by positivity)
  unfold mainCovariance
  rw [abs_div, abs_of_pos hL₀]
  apply (div_le_iff₀ hL₀).mpr
  calc
    _ ≤ ∑ b ∈ mainBins d, |modeMean d F b x * (1 + modeMean d F b x) *
          modeVector d F b x i * modeVector d F b x k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ mainBins d, B := Finset.sum_le_sum hbnd
    _ = ((mainBins d).card : ℝ) * B := by simp
    _ ≤ (J * length₂ s) * B := mul_le_mul_of_nonneg_right (mainBins_card_le d hM hL hhi hcard) hB
    _ = _ := by ring

private theorem flight_reference_mem (W : Cut F) {modes : Finset ModeIndex}
    {ρ rmax a H x K Y E margin Dcap : ℝ}
    (fit : FlightFit W modes ρ rmax a H x K Y E margin Dcap) (j : ℕ) (hj : j ≤ W.steps) :
    W.reference j 0 ∈ Icc (W.mesh.x₀ + margin) 2 := by
  obtain ⟨lo, flight, _, hlo, _, href⟩ := fit.fitted
  rw [sampledMass_eq W flight fit.radius_eq (href j hj)]
  have hs := flight.position_mem ((j : ℝ) * physicalStep W.setting)
  have hM := fit.radius_eq ▸ W.radius_pos
  exact ⟨hlo.trans hs.1, hs.2.trans ((div_le_iff₀ hM).mpr fit.entry_upper)⟩

open private fittedRow_bounds from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalThird

private theorem flight_rowNorm_le (W : Cut F) {modes : Finset ModeIndex}
    {ρ rmax a H x K Y E margin Dcap : ℝ} (hx : 0 < x) (hmargin : 0 ≤ margin)
    (hrmax : 0 ≤ rmax) (hDcap : 0 ≤ Dcap)
    (fit : FlightFit W modes ρ rmax a H x K Y E margin Dcap) {j : ℕ} (hj : j < W.steps) :
    rowNorm (backwardRow (W.contactLength / W.radius ^ 2) W.derivative
      (terminalScoreRow W.mesh (W.reference W.steps 0)) W.steps (j + 1)) ≤
      2 * (Real.exp (Y * Dcap) * (4 * rmax + 1)) := by
  let r := backwardRow (W.contactLength / W.radius ^ 2) W.derivative
    (terminalScoreRow W.mesh (W.reference W.steps 0)) W.steps (j + 1)
  have href := flight_reference_mem W fit W.steps le_rfl
  have hterminal : W.reference W.steps 0 ∈ Icc (0 : ℝ) 2 :=
    ⟨(show 0 ≤ W.mesh.x₀ + margin by linarith only [fit.main_lower, hx, hmargin]).trans href.1, href.2⟩
  have hcount : (W.steps : ℝ) * (W.contactLength / W.radius ^ 2) ≤ Y := by
    simpa only [fit.radius_eq, fit.length_eq, physicalStep] using fit.horizon
  obtain ⟨h0, h1⟩ := fittedRow_bounds W hDcap hrmax fit.rate_upper hcount fit.derivative_bound hterminal hj
  have he : W.radius * W.row j 1 = r 1 := by
    change W.radius * (r 1 / W.radius) = r 1
    field_simp [W.radius_pos.ne']
  rw [he] at h1
  change |r 0| ≤ _ at h0
  change |r 0| + |r 1| ≤ _
  linarith only [h0, h1]

/-- The square-variance charge for the fitted original cut and its
finite-mode covariance, with a constant uniform over the compact stage. -/
theorem squareVarianceSteps_flight_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax)
    (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hK : 0 ≤ K)
    (hY : 0 ≤ Y) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Cut F), 1 ≤ length₂ W.setting →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      W.covariance = mainCovariance W.mesh F →
      ∑ j ∈ Finset.range W.steps, (W.varianceStep j) ^ 2 ≤ C * physicalStep W.setting := by
  obtain ⟨C, hC, hcov⟩ := mainCovariance_uniform_bound F modes ρ rmax a H x K hρ hr ha haH hx hK
  let T := 2 * (Real.exp (Y * Dcap) * (4 * rmax + 1))
  refine ⟨Y * (T ^ 2 * C) ^ 2, by positivity, ?_⟩
  intro W hL fit heq
  have hM := fit.radius_eq ▸ W.radius_pos
  have hcount : (W.steps : ℝ) * (W.contactLength / W.radius ^ 2) ≤ Y := by
    simpa only [fit.radius_eq, fit.length_eq, physicalStep] using fit.horizon
  have hS (j : ℕ) (hj : j < W.steps) (i k : Fin 2) : |W.covariance (W.reference j 0) i k| ≤ C := by
    have hm := flight_reference_mem W fit j hj.le
    rw [heq]
    exact hcov W.mesh hM hL fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper fit.mode_count
      fit.modes_subset _ ⟨(show x ≤ W.mesh.x₀ + margin by linarith only [fit.main_lower, hmargin]).trans hm.1, hm.2⟩ i k
  refine (scoreVarianceSteps_squareSum_le W.mesh W.contactLength_nonneg hC W.reference W.derivative
    W.covariance W.steps hcount (fun j hj => flight_rowNorm_le W hx hmargin.le
      (hρ.le.trans hr) hDcap fit hj) hS).trans_eq ?_
  rw [fit.radius_eq, fit.length_eq, physicalStep]
  ring

open OffMainThird MainPrefix
open private words sum_words_one levelAt_stationary sourceLevel expectation_const
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private transitionMean_abs_le from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
open private transition_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private expectation_mono_paths expectation_add from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport
open private expectation_mul from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
open private eventExpectation_le from QG.Scalar.BlackHoles.Microscopic.Emission.OffMainThird
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

def axisRow (i : Fin 2) (k : Fin 2) : ℝ := if k = i then 1 else 0

private theorem centered_eq_axisProjection (g : Gates F d) (m : ℕ) (i : Fin 2) (w : IdleLaw.Word) :
    increment g m w i - AutonomousMomentTransport.drift g m i = projectedInnovation g (axisRow i) m w := by
  rw [projectedInnovation_eq]
  fin_cases i <;> simp [axisRow]

/-- A polynomial valid even on the off-main source levels of the
original walk. This is used only with their rapid exit probability. -/
theorem scaledContactCovariance_abs_le_massPower (g : Gates F d) {m : ℕ}
    (hm : m ∈ stationaryUsed d) {K : ℝ} (hK : (d.list.card : ℝ) ≤ K)
    (hM : 1 ≤ s.2.1) (hL : 1 ≤ length₂ s) (hLM : length₂ s ≤ s.2.1)
    (hmass : IdleLaw.mass s m ≤ 2 * s.2.1) (i k : Fin 2) :
    |scaledContactCovariance g s.2.1 m i k| ≤
      (1 + momentConstant K 1) * s.2.1 ^ 20 := by
  let M := s.2.1
  let X (i : Fin 2) (w : IdleLaw.Word) := increment g m w i - AutonomousMomentTransport.drift g m i
  let C := momentConstant K 1
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hK₀ := (Nat.cast_nonneg d.list.card).trans hK
  have hc : 0 ≤ C := by unfold C momentConstant; positivity
  have hthird (j : Fin 2) : transitionMean g m (fun w => |X j w| ^ 3) ≤ C * M ^ 18 := by
    simp only [X, centered_eq_axisProjection]
    exact stationaryThird_le_massPower g hm hK zero_le_one hM hL hLM hmass (axisRow j)
      (fun j' => by unfold axisRow; split_ifs <;> norm_num)
  have hpt (t : ℝ) : t ^ 2 ≤ 1 + |t| ^ 3 := by
    rw [← sq_abs]
    by_cases h : |t| ≤ 1
    · have hs : |t| ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith only [hs, pow_nonneg (abs_nonneg t) 3]
    · have hpow : |t| ^ 2 ≤ |t| ^ 3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (sq_nonneg _) (le_of_not_ge h)
      exact hpow.trans (le_add_of_nonneg_left zero_le_one)
  have hcross (w : IdleLaw.Word) : |X i w * X k w| ≤
      1 + (|X i w| ^ 3 + |X k w| ^ 3) / 2 := by
    rw [abs_mul]
    have ha := hpt (X i w)
    have hb := hpt (X k w)
    rw [← sq_abs] at ha hb
    nlinarith only [ha, hb, sq_nonneg (|X i w| - |X k w|)]
  have hcov : |AutonomousMomentTransport.covariance g m i k| ≤ 1 + C * M ^ 18 := by
    unfold AutonomousMomentTransport.covariance
    change |transitionMean g m (fun w => X i w * X k w)| ≤ _
    refine (transitionMean_abs_le _ _ _).trans ?_
    calc
      _ ≤ transitionMean g m (fun w => 1 + (|X i w| ^ 3 + |X k w| ^ 3) / 2) := by
        simp only [transitionMean, smul_eq_mul]
        exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcross w)
          (transition_nonneg g m w)
      _ = 1 + (transitionMean g m (fun w => |X i w| ^ 3) +
          transitionMean g m (fun w => |X k w| ^ 3)) / 2 := by
        simp only [transitionMean, smul_eq_mul, add_div, mul_add, Finset.sum_add_distrib, ← mul_div_assoc,
          ← Finset.sum_div, mul_one]
        rw [sum_words_one g hm]
      _ ≤ _ := by linarith only [hthird i, hthird k]
  have hf (j : Fin 2) : |if j = 0 then M else (1 : ℝ)| ≤ M := by
    split_ifs
    · rw [abs_of_nonneg hM₀]
    · rw [abs_one]
      exact hM
  have he (j : Fin 2) : 0 ≤ |if j = 0 then M else (1 : ℝ)| := abs_nonneg _
  unfold scaledContactCovariance
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (M * M) * (1 + C * M ^ 18) :=
      mul_le_mul (mul_le_mul (hf i) (hf k) (he _) hM₀) hcov (abs_nonneg _) (mul_nonneg hM₀ hM₀)
    _ ≤ (M * M) * (M ^ 18 + C * M ^ 18) := by
      gcongr
      exact one_le_pow₀ hM
    _ = _ := by ring

/-- Mass deviation and compact exit are bounded using the same event on
the original path measure. No mass is discarded when computing the mean
absolute source displacement. -/
theorem flight_massAbsSum_and_exit_le (W : Cut F) {modes : Finset ModeIndex}
    {ρ rmax a H x K Y E margin Dcap δ ε : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hδmargin : δ ≤ margin)
    (hε : 0 ≤ ε) (fit : FlightFit W modes ρ rmax a H x K Y E margin Dcap)
    (hdev : eventMass W.gates W.steps W.initial
      (deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) δ) ≤ ENNReal.ofReal ε) :
    massAbsSum W.domain W.gates W.radius W.reference W.steps W.initial ≤ (W.steps : ℝ) * (δ + 2 * ε) ∧
    compactExitMass W.domain W.gates W.radius (Icc W.mesh.x₀ 2) W.steps W.initial ≤ ε := by
  let bad := deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) δ
  have hb := eventExpectation_le W bad hε hdev
  have hM := fit.radius_eq ▸ W.radius_pos
  have hmargin : 0 ≤ margin := hδ.trans hδmargin
  have hpos (j : ℕ) (hj : j < W.steps) (w : WordPath W.steps)
      (hw : 0 < pathWeight W.gates W.steps W.initial w) :
      scaledLevel W.setting W.radius (levelAt W.initial hj.le w) ∈ Icc (0 : ℝ) 2 := by
    have hl := (levelAt_stationary W.domain W.gates W.initial_mem hj.le hw).2
    have hup := (mass_mono W.domain.spacing_pos.le hl).trans fit.entry_upper
    simp only [scaledLevel, fit.radius_eq]
    exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) W.domain.spacing_pos.le) hM.le,
      (div_le_iff₀ hM).mpr hup⟩
  have hpoint (j : ℕ) (hj : j < W.steps) (w : WordPath W.steps)
      (hw : 0 < pathWeight W.gates W.steps W.initial w) :
      |scaledLevel W.setting W.radius (sourceLevel W.initial j w) - W.reference j 0| ≤
        δ + 2 * (if bad w then 1 else 0) := by
    rw [sourceLevel, dite_eq_left hj]
    by_cases hbad : bad w
    · rw [ite_eq_left hbad, mul_one, abs_le]
      have hp := hpos j hj w hw
      have href := flight_reference_mem W fit j hj.le
      have hlow := fit.main_lower
      exact ⟨by linarith only [hp.1, href.2, hδ], by linarith only [hp.2, href.1, hlow, hx, hmargin, hδ]⟩
    · rw [ite_eq_right hbad, mul_zero, add_zero]
      by_contra! h
      apply hbad
      refine ⟨j, hj.le, ?_⟩
      simpa only [scaledLevel, fit.radius_eq, IdleLaw.mass, abs_sub_comm] using h
  constructor
  · unfold massAbsSum
    calc
      _ ≤ ∑ j ∈ Finset.range W.steps, expectation W.domain W.gates W.steps W.initial
          (fun w => δ + 2 * (if bad w then 1 else 0)) := by
        exact Finset.sum_le_sum fun j hj => expectation_mono_paths W.domain W.gates W.initial_mem
          (hpoint j (Finset.mem_range.mp hj))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [expectation_add, expectation_const W.domain W.gates W.steps W.initial W.initial_mem, expectation_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))
          (Nat.cast_nonneg _)
  · refine (expectation_mono_paths W.domain W.gates W.initial_mem ?_).trans hb
    intro w hw
    by_cases hc : compactExit W.setting W.radius (Icc W.mesh.x₀ 2) W.steps W.initial w
    · have hbad : bad w := by
        obtain ⟨j, hj, hnot⟩ := hc
        have hp := hpos j hj w hw
        have hlow : scaledLevel W.setting W.radius (levelAt W.initial hj.le w) < W.mesh.x₀ :=
          lt_of_not_ge (fun h => hnot ⟨h, hp.2⟩)
        have href := (flight_reference_mem W fit j hj.le).1
        refine ⟨j, hj.le, ?_⟩
        have hu : δ < W.reference j 0 - scaledLevel W.setting W.radius (levelAt W.initial hj.le w) :=
          by linarith only [hlow, href, hδmargin]
        have hv := hu.trans_le (le_abs_self _)
        rw [abs_sub_comm] at hv
        simpa only [scaledLevel, fit.radius_eq, IdleLaw.mass] using hv
      rw [ite_eq_left hc, ite_eq_left hbad]
    · rw [ite_eq_right hc]
      split_ifs <;> norm_num

/-- A single mode's covariance product as a function of normalized
mass, scaled frequency and the design's rate parameter. -/
private def modalEntry (F : Barrier) (mode : ModeIndex) (i k : Fin 2)
    (t : ℝ × ℝ × ℝ) : ℝ :=
  let z := t.1 * t.2.1
  let μ := Γ F mode.type mode.degree z / (Real.exp (2 * t.2.2 * z) - 1)
  let v := fun j : Fin 2 => if j = 0 then -t.2.1 else Real.log (1 + μ⁻¹)
  μ * (1 + μ) * v i * v k

private theorem modalEntry_lipschitz (F : Barrier) (mode : ModeIndex) (i k : Fin 2)
    {ρ rmax a H xlo : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hx : 0 < xlo) :
    ∃ C : ℝ≥0, LipschitzOnWith C (modalEntry F mode i k)
      (Icc xlo 2 ×ˢ (Icc a H ×ˢ Icc ρ rmax)) := by
  let J : Set (ℝ × ℝ × ℝ) := Icc xlo 2 ×ˢ (Icc a H ×ˢ Icc ρ rmax)
  let z (t : ℝ × ℝ × ℝ) := t.1 * t.2.1
  let den (t : ℝ × ℝ × ℝ) := Real.exp (2 * t.2.2 * z t) - 1
  let μ (t : ℝ × ℝ × ℝ) := Γ F mode.type mode.degree (z t) / den t
  let v (j : Fin 2) (t : ℝ × ℝ × ℝ) := if j = 0 then -t.2.1 else Real.log (1 + (μ t)⁻¹)
  have hz : ContDiff ℝ 1 z := by unfold z; fun_prop
  have hden : ContDiff ℝ 1 den := by unfold den z; fun_prop
  have hz₀ (t : ℝ × ℝ × ℝ) (ht : t ∈ J) : 0 < z t :=
    mul_pos (hx.trans_le ht.1.1) (ha.trans_le ht.2.1.1)
  have hden₀ (t : ℝ × ℝ × ℝ) (ht : t ∈ J) : 0 < den t := by
    have hrt : 0 < t.2.2 := hρ.trans_le ht.2.2.1
    unfold den
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by have := hz₀ t ht; positivity))
  have hμ : ContDiffOn ℝ 1 μ J := by
    apply ContDiffOn.div ((gamma_smooth F mode.high 1).comp hz.contDiffOn hz₀) hden.contDiffOn
    exact fun t ht => (hden₀ t ht).ne'
  have hμ₀ (t : ℝ × ℝ × ℝ) (ht : t ∈ J) : 0 < μ t :=
    div_pos (transmission_bounds F mode.high (hz₀ t ht)).1 (hden₀ t ht)
  have hv (j : Fin 2) : ContDiffOn ℝ 1 (v j) J := by
    by_cases hj : j = 0
    · simpa only [v, hj, ite_true] using
        (show ContDiff ℝ 1 (fun t : ℝ × ℝ × ℝ => -t.2.1) by fun_prop).contDiffOn (s := J)
    · simp only [v, hj, ite_false]
      apply ContDiffOn.log (contDiffOn_const.add (hμ.inv fun t ht => (hμ₀ t ht).ne'))
      intro t ht
      exact (add_pos zero_lt_one (inv_pos.mpr (hμ₀ t ht))).ne'
  have hentry : ContDiffOn ℝ 1 (modalEntry F mode i k) J :=
    ((hμ.mul (contDiffOn_const.add hμ)).mul (hv i)).mul (hv k)
  exact hentry.exists_lipschitzOnWith (by norm_num)
    (convex_Icc _ _ |>.prod (convex_Icc _ _ |>.prod (convex_Icc _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

/-- Uniform Lipschitz bound for the finite-mode covariance on the compact
mass interval. Constants depend on the fixed stage and barrier. -/
theorem mainCovariance_uniform_lipschitz (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H xlo K : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx : 0 < xlo) (hK : 0 ≤ K)
    (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 1 ≤ length₂ s →
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H →
      (d.list.card : ℝ) ≤ K → d.list ⊆ modes →
      ∀ x ∈ Icc xlo 2, ∀ y ∈ Icc xlo 2, ∀ i k,
        |mainCovariance d F x i k - mainCovariance d F y i k| ≤ C * |x - y| := by
  have hex (mode : modes) (i k : Fin 2) :=
    modalEntry_lipschitz F mode.val i k (rmax := rmax) (H := H) hρ ha hx
  choose L hLip using hex
  let B := ∑ b : modes, ∑ i : Fin 2, ∑ k : Fin 2, (L b i k : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  let J := K * (H / (2 * Real.pi) + 1)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨J * B, mul_nonneg hJ hB, ?_⟩
  intro s d hM hL hrate hrate' hlo hhi hcard hmodes x hx' y hy i k
  have hL₀ : 0 < length₂ s := zero_lt_one.trans_le hL
  have hbnd (b : Bin) (hb : b ∈ mainBins d) :
      |modalEntry F b.1 i k (x, scaledFrequency s b.2, d.rate) -
        modalEntry F b.1 i k (y, scaledFrequency s b.2, d.rate)| ≤ B * |x - y| := by
    obtain ⟨hbMode, hfreq⟩ := (mem_mainBins_iff d hM hL₀ b).mp hb
    let mode : modes := ⟨b.1, hmodes hbMode⟩
    let t := (x, scaledFrequency s b.2, d.rate)
    let u := (y, scaledFrequency s b.2, d.rate)
    have ht : t ∈ Icc xlo 2 ×ˢ (Icc a H ×ˢ Icc ρ rmax) :=
      ⟨hx', ⟨hlo.trans hfreq.1, hfreq.2.trans hhi⟩, hrate, hrate'⟩
    have hu : u ∈ Icc xlo 2 ×ˢ (Icc a H ×ˢ Icc ρ rmax) := ⟨hy, ht.2⟩
    have hd : dist t u = |x - y| := by
      simp [t, u, Prod.dist_eq, Real.dist_eq, abs_nonneg]
    have hcoef : (L mode i k : ℝ) ≤ B := calc
      _ ≤ ∑ k : Fin 2, (L mode i k : ℝ) :=
        Finset.single_le_sum (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ i : Fin 2, ∑ k : Fin 2, (L mode i k : ℝ) :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _))
          (Finset.mem_univ i)
      _ ≤ B := Finset.single_le_sum (f := fun b : modes => ∑ i : Fin 2, ∑ k : Fin 2, (L b i k : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ mode)
    have hv := (hLip mode i k).dist_le_mul t ht u hu
    rw [hd, Real.dist_eq] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  change |(∑ b ∈ mainBins d, modalEntry F b.1 i k (x, scaledFrequency s b.2, d.rate)) / length₂ s -
      (∑ b ∈ mainBins d, modalEntry F b.1 i k (y, scaledFrequency s b.2, d.rate)) / length₂ s| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hL₀, ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ hL₀).mpr
  calc
    _ ≤ ∑ b ∈ mainBins d, |modalEntry F b.1 i k (x, scaledFrequency s b.2, d.rate) -
        modalEntry F b.1 i k (y, scaledFrequency s b.2, d.rate)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ mainBins d, B * |x - y| := Finset.sum_le_sum hbnd
    _ = ((mainBins d).card : ℝ) * (B * |x - y|) := by simp
    _ ≤ (J * length₂ s) * (B * |x - y|) :=
      mul_le_mul_of_nonneg_right (mainBins_card_le d hM hL hhi hcard) (mul_nonneg hB (abs_nonneg _))
    _ = _ := by ring

/-- Apply the integrated comparison to the same fitted original cut, with explicit
remaining local error and the actual exceptional path weight. Uniform field bounds come
from the finite-mode assumptions. -/
theorem integratedVarianceError_flight_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax)
    (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hK : 0 ≤ K)
    (hDcap : 0 ≤ Dcap) :
    ∃ T C B : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ 0 ≤ B ∧ ∀ (W : Cut F),
      1 ≤ W.setting.2.1 → 1 ≤ length₂ W.setting → length₂ W.setting ≤ W.setting.2.1 →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      W.covariance = mainCovariance W.mesh F →
      ∀ {localError δ ε : ℝ}, 0 ≤ localError → 0 ≤ δ → δ ≤ margin → 0 ≤ ε →
      (eventMass W.gates W.steps W.initial
        (deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) δ) ≤ ENNReal.ofReal ε) →
      (∀ l, main W.mesh l → ∀ i k,
        |scaledContactCovariance W.gates W.setting.2.1 l i k -
          length₂ W.setting * mainCovariance W.mesh F (IdleLaw.mass W.setting l / W.setting.2.1) i k| ≤
            localError) →
      integratedVarianceError W.domain W.gates W.row W.steps W.initial W.varianceStep ≤
        T ^ 2 * Y * (localError / length₂ W.setting + C * (δ + 2 * ε) +
          (B * W.setting.2.1 ^ 20 / length₂ W.setting) * ε) := by
  obtain ⟨C₀, hC₀, hbound⟩ := mainCovariance_uniform_bound F modes ρ rmax a H x K hρ hr ha haH hx hK
  obtain ⟨C, hC, hlip⟩ :=
    mainCovariance_uniform_lipschitz F modes ρ rmax a H x K hρ ha hx hK (ha.le.trans haH)
  let T := 2 * (Real.exp (Y * Dcap) * (4 * rmax + 1))
  let P := momentConstant K 1
  let B := 1 + P + C₀
  have hrmax := hρ.le.trans hr
  have hT : 0 ≤ T := by unfold T; positivity
  have hP : 0 ≤ P := by unfold P momentConstant; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨T, C, B, hT, hC, hB, ?_⟩
  intro W hM₁ hL₁ hLM fit hcov Elocal δ ε hElocal hδ hδmargin hε hdev hlocal
  let M := W.setting.2.1
  let L := length₂ W.setting
  let outside := B * M ^ 20
  let J := Icc W.mesh.x₀ 2
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hδfit : 0 ≤ margin := hδ.trans hδmargin
  have hxo (j : ℕ) (hj : j ≤ W.steps) : W.reference j 0 ∈ Icc x 2 := by
    have hm := flight_reference_mem W fit j hj
    exact ⟨(show x ≤ W.mesh.x₀ + margin by linarith only [fit.main_lower, hδfit]).trans hm.1, hm.2⟩
  have hcount : (W.steps : ℝ) * (L / M ^ 2) ≤ Y := fit.horizon
  have hord (l : ℕ) : scaledLevel W.setting W.radius l = IdleLaw.mass W.setting l / M := by
    rw [scaledLevel, fit.radius_eq, IdleLaw.mass]
  obtain ⟨habs, hexit⟩ := flight_massAbsSum_and_exit_le W hx hδ hδmargin hε fit hdev
  have hSbound := hbound W.mesh hM hL₁ fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper
    fit.mode_count fit.modes_subset
  have hSlip := hlip W.mesh hM hL₁ fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper
    fit.mode_count fit.modes_subset
  have houtside : 0 ≤ outside := mul_nonneg hB (pow_nonneg hM.le _)
  have hmain (l : ℕ) (hl : scaledLevel W.setting W.radius l ∈ J) : main W.mesh l := by
    rw [hord l] at hl
    exact ⟨(le_div_iff₀ hM).mp hl.1, (div_le_iff₀ hM).mp hl.2⟩
  have hbound' := scoreIntegratedVarianceError_le W.domain W.gates W.steps W.initial W.initial_mem
    W.radius_pos W.contactLength_nonneg hElocal hC W.reference W.derivative W.covariance J
    (fun _ => outside) (fun _ _ => houtside)
    (fun _ hj => flight_rowNorm_le W hx hδfit hrmax hDcap fit hj)
    (fun l _ _ hl i k => by
      rw [hcov, hord l, fit.radius_eq, fit.length_eq]
      exact hlocal l (hmain l hl) i k)
    (fun j hj l _ _ hl i k => by
      rw [hcov]
      exact hSlip _ ⟨fit.main_lower.trans hl.1, hl.2⟩ _ (hxo j hj.le) i k)
    (fun j hj l hl hstat _ i k => by
      have hmass := (mass_mono W.domain.spacing_pos.le hl).trans fit.entry_upper
      have hc := scaledContactCovariance_abs_le_massPower W.gates hstat fit.mode_count hM₁ hL₁ hLM hmass i k
      have hd := hSbound _ (hxo j hj.le) i k
      have hLM20 : L ≤ M ^ 20 := hLM.trans (le_self_pow₀ hM₁ (by decide))
      rw [fit.radius_eq, fit.length_eq, hcov]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hL]
      calc
        _ ≤ (1 + P) * M ^ 20 + L * C₀ :=
          add_le_add hc (mul_le_mul_of_nonneg_left hd hL.le)
        _ ≤ (1 + P) * M ^ 20 + M ^ 20 * C₀ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hLM20 hC₀)
        _ = outside := by unfold outside B; ring)
  change integratedVarianceError W.domain W.gates W.row W.steps W.initial W.varianceStep ≤ _ at hbound'
  refine hbound'.trans ?_
  rw [fit.radius_eq, fit.length_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [fit.radius_eq] at habs hexit
  change (T ^ 2 / M ^ 2) * ((W.steps : ℝ) * Elocal +
      L * C * massAbsSum W.domain W.gates M W.reference W.steps W.initial +
      ((W.steps : ℝ) * outside) * compactExitMass W.domain W.gates M J W.steps W.initial) ≤ _
  let Q := Elocal / L + C * (δ + 2 * ε) + outside / L * ε
  have hQ : 0 ≤ Q := by unfold Q; positivity
  calc
    _ ≤ (T ^ 2 / M ^ 2) * ((W.steps : ℝ) * Elocal +
        L * C * ((W.steps : ℝ) * (δ + 2 * ε)) + ((W.steps : ℝ) * outside) * ε) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left habs (mul_nonneg hL.le hC)))
          (mul_le_mul_of_nonneg_left hexit (mul_nonneg (Nat.cast_nonneg _) houtside))) (by positivity)
    _ = (T ^ 2 * ((W.steps : ℝ) * (L / M ^ 2))) * Q := by
      dsimp only [Q]
      field_simp [hL.ne', hM.ne']
    _ ≤ (T ^ 2 * Y) * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (sq_nonneg _)) hQ

/-- The same projection on a transition measured in the unscaled
coordinates of the paper. -/
def scaledRow (M : ℝ) (r : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then M * r i else r i

theorem scaledProjectedVariance_eq (g : Gates F d) (M : ℝ) (m : ℕ) (r : Fin 2 → ℝ) :
    transitionMean g m (fun w => projectedInnovation g (scaledRow M r) m w ^ 2) =
      covarianceForm r (scaledContactCovariance g M m) := by
  rw [projectedInnovation_variance]
  unfold scaledRow scaledContactCovariance covarianceForm covariancePair
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false, mul_one, one_mul]
  ring

/-- Transfer the actual conditional variance to the exact frozen
finite-mode variance. The two gaps on the frozen window are displayed
against its full-product mean and raw second moment. -/
theorem main_projectedCovariance_error (g : Gates F d) {m : ℕ}
    (hm : main d m) (hm₀ : 0 < m) (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hs : 0 < spacing s)
    (r : Fin 2 → ℝ) (G : Finset IdleLaw.Word) {ε cap v badMass e₁ e₂ : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hcap : 0 ≤ cap) (hv : 1 ≤ v)
    (hq : ∀ a ∈ G, 0 < frozenWordWeight g m a)
    (hrel : ∀ a ∈ G, |transition g m a - frozenWordWeight g m a| ≤ ε * frozenWordWeight g m a)
    (hwindow : ∀ a ∈ G, |rawProjection s (scaledRow s.2.1 r) (frozenWordWeight g m) a| ≤ cap)
    (hbad : transitionMean g m (fun a => if a ∉ G then (1 : ℝ) else 0) ≤ badMass) :
    let P := frozenOccupationMeasure g hs hm₀
    let X (α : (g.slots.I m) → ℕ) :=
      rawProjection s (scaledRow s.2.1 r) (frozenWordWeight g m) (wordOn (g.slots.I m) α)
    let μ := ∫ α, X α ∂P
    let V := Var[X; P]
    let q := frozenWordWeight g m
    let y := rawProjection s (scaledRow s.2.1 r) q
    |(∑ a ∈ G, q a * y a) - μ| ≤ e₁ →
    |(∑ a ∈ G, q a * y a ^ 2) - (V + μ ^ 2)| ≤ e₂ →
    let Δ := 2 * ε * |scaledRow s.2.1 r 1|
    let error₁ := ε * cap + Δ + projectionTailBudget g m (scaledRow s.2.1 r) 1 v badMass + e₁
    let error₂ := ε * cap ^ 2 + Δ * (2 * cap + Δ) +
      projectionTailBudget g m (scaledRow s.2.1 r) 2 v badMass + e₂
    |covarianceForm r (scaledContactCovariance g s.2.1 m) -
      length₂ s * covarianceForm r (mainCovariance d F (IdleLaw.mass s m / s.2.1))| ≤
      error₂ + error₁ * (2 * |μ| + error₁) := by
  let P := frozenOccupationMeasure g hs hm₀
  let X (α : (g.slots.I m) → ℕ) :=
    rawProjection s (scaledRow s.2.1 r) (frozenWordWeight g m) (wordOn (g.slots.I m) α)
  let μ := ∫ α, X α ∂P
  let V := Var[X; P]
  dsimp only
  intro hRef₁ hRef₂
  have hb := (stationary_projection_moments g hs hm₀ (Or.inr (Or.inl hm))
    (scaledRow s.2.1 r) G hε₀ hε hcap hv hq hrel hwindow hbad μ (V + μ ^ 2) e₁ e₂ hRef₁ hRef₂).2.1
  rw [add_sub_cancel_right, scaledProjectedVariance_eq] at hb
  have hV : V = length₂ s * covarianceForm r (mainCovariance d F (IdleLaw.mass s m / s.2.1)) :=
    frozenProjection_variance_eq_mainCovariance g hm hM hL hs hm₀ r
  rw [hV] at hb
  exact hb

private theorem covariance_symmetric (g : Gates F d) (M : ℝ) (m : ℕ) (i k : Fin 2) :
    scaledContactCovariance g M m i k = scaledContactCovariance g M m k i := by
  have hc : AutonomousMomentTransport.covariance g m i k = AutonomousMomentTransport.covariance g m k i := by
    unfold AutonomousMomentTransport.covariance
    congr 1
    funext w
    exact mul_comm _ _
  unfold scaledContactCovariance
  rw [hc, mul_comm (if i = 0 then M else 1)]

private theorem mainCovariance_symmetric (d : Mesh s) (F : Barrier) (x : ℝ) (i k : Fin 2) :
    mainCovariance d F x i k = mainCovariance d F x k i := by
  unfold mainCovariance
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The two diagonal projections and the sum projection suffice for the entrywise error
consumed by the original-path covariance replacement. -/
theorem covariance_entries_le_of_three_projections (g : Gates F d) (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hlocal : ∀ r ∈ ({axisRow 0, axisRow 1, fun _ => 1} : Finset (Fin 2 → ℝ)),
      |covarianceForm r (scaledContactCovariance g s.2.1 m) -
        length₂ s * covarianceForm r (mainCovariance d F (IdleLaw.mass s m / s.2.1))| ≤ ε)
    (i k : Fin 2) :
    |scaledContactCovariance g s.2.1 m i k -
      length₂ s * mainCovariance d F (IdleLaw.mass s m / s.2.1) i k| ≤ 3 / 2 * ε := by
  let P := scaledContactCovariance g s.2.1 m
  let Q := mainCovariance d F (IdleLaw.mass s m / s.2.1)
  have h0 : |P 0 0 - length₂ s * Q 0 0| ≤ ε := by
    have h := hlocal (axisRow 0) (by simp)
    simpa only [covarianceForm, covariancePair, Fin.sum_univ_two, Fin.isValue, axisRow,
      ite_true, one_ne_zero, ite_false, zero_ne_one, one_mul, mul_one, zero_mul, mul_zero,
      zero_add, add_zero] using h
  have h1 : |P 1 1 - length₂ s * Q 1 1| ≤ ε := by
    have h := hlocal (axisRow 1) (by simp)
    simpa only [covarianceForm, covariancePair, Fin.sum_univ_two, Fin.isValue, axisRow,
      ite_true, one_ne_zero, ite_false, zero_ne_one, one_mul, mul_one, zero_mul, mul_zero,
      zero_add, add_zero] using h
  have hP : P 1 0 = P 0 1 := covariance_symmetric g s.2.1 m 1 0
  have hQ : Q 1 0 = Q 0 1 := mainCovariance_symmetric d F _ 1 0
  have hs : |(P 0 0 + P 0 1) + (P 0 1 + P 1 1) -
      length₂ s * ((Q 0 0 + Q 0 1) + (Q 0 1 + Q 1 1))| ≤ ε := by
    have h := hlocal (fun _ => 1) (by simp)
    change |covarianceForm (fun _ => 1) P - length₂ s * covarianceForm (fun _ => 1) Q| ≤ ε at h
    simpa only [covarianceForm, covariancePair, Fin.sum_univ_two, Fin.isValue, one_mul, mul_one, hP, hQ]
      using h
  have hmix : |P 0 1 - length₂ s * Q 0 1| ≤ 3 / 2 * ε := by
    rcases abs_le.mp h0 with ⟨h0a, h0b⟩
    rcases abs_le.mp h1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hs with ⟨hsa, hsb⟩
    exact abs_le.mpr ⟨by linarith only [h0b, h1b, hsa], by linarith only [h0a, h1a, hsb]⟩
  change |P i k - length₂ s * Q i k| ≤ 3 / 2 * ε
  fin_cases i <;> fin_cases k
  · exact h0.trans (by linarith)
  · exact hmix
  · change |P 1 0 - length₂ s * Q 1 0| ≤ _
    rw [hP, hQ]
    exact hmix
  · exact h1.trans (by linarith)

/-- All accumulated covariance errors except the actual local
transition-to-modal comparison vanish on the original fitted flight.
Here the fine displacement bound costs `L²/M` and the entire off-main
contribution costs `1/M`. -/
theorem eventually_integratedVarianceError_of_local (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax)
    (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hK : 0 ≤ K)
    (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap) :
    ∃ M₀ C : ℝ, 0 ≤ C ∧ ∀ (W : Cut F), M₀ ≤ W.setting.2.1 →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      W.covariance = mainCovariance W.mesh F →
      ∀ localError : ℝ, 0 ≤ localError →
      (∀ l, main W.mesh l → ∀ i k,
        |scaledContactCovariance W.gates W.setting.2.1 l i k -
          length₂ W.setting * mainCovariance W.mesh F (IdleLaw.mass W.setting l / W.setting.2.1) i k| ≤
            localError) →
      integratedVarianceError W.domain W.gates W.row W.steps W.initial W.varianceStep ≤
        C * (localError / length₂ W.setting + MainMassAsymptotic.noise W.setting.2.1) := by
  obtain ⟨T, A, B, hT, hA, hB, hbound⟩ := integratedVarianceError_flight_uniform F modes
    ρ rmax a H x K Y E margin Dcap hρ hr ha haH hx hK hDcap
  obtain ⟨Mdev, Cs, hCs, hdev⟩ := eventually_fineDeviationMass_le_rpow F modes ρ a x H K Y E margin 21
    hρ ha hx (ha.le.trans haH) hK hY hE hmargin
  have hsmall : Tendsto (fun M => Cs * MainMassAsymptotic.noise M) atTop (𝓝 0) := by
    simpa only [mul_zero] using MainMassAsymptotic.noise_tendsto_zero.const_mul Cs
  have hgrow := Real.tendsto_log_atTop.eventually
    ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop (1 : ℝ))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hgrow.and ((eventually_ge_atTop (1 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and (hsmall.eventually (eventually_le_nhds hmargin)))))
  let D := A * (Cs + 2) + B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max Mdev M₁, T ^ 2 * Y * max 1 D, by positivity, ?_⟩
  intro W hW fit hcov err hlocal hloc
  let M := W.setting.2.1
  let L := length₂ W.setting
  let δ := Cs * MainMassAsymptotic.noise M
  let ε := M ^ (-(21 : ℝ))
  obtain ⟨hg, hm, hl, hδm⟩ := hM₁ M ((le_max_right _ _).trans hW)
  have hM : 0 < M := zero_lt_one.trans_le hm
  have hL : 1 ≤ L := one_le_pow₀ hl
  have hLM : L ≤ M := by
    rw [Real.exp_log hM, le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hl)), one_mul] at hg
    exact hg
  have hδ : 0 ≤ δ := by unfold δ MainMassAsymptotic.noise; positivity
  have hε : 0 ≤ ε := Real.rpow_nonneg hM.le _
  obtain ⟨lo, flight, hEuler, hlo, htime, href⟩ := fit.fitted
  have hdev' := hdev ((le_max_left _ _).trans hW) W.mesh fit.rate_lower fit.low_lower fit.main_lower
    fit.high_upper fit.mode_count fit.modes_subset W.gates W.steps W.initial fit.entry_upper
    flight hEuler hlo fit.horizon htime
  have hpath : eventMass W.gates W.steps W.initial
      (deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) δ) ≤ ENNReal.ofReal ε := by
    refine (eventMass_le W.gates W.steps W.initial (fun w _ hw => ?_)).trans hdev'
    obtain ⟨j, hj, hd⟩ := hw
    exact ⟨j, hj, by simpa only [sampledMass_eq W flight fit.radius_eq (href j hj)] using hd⟩
  have hind : 1 / M ≤ MainMassAsymptotic.noise M := by
    unfold MainMassAsymptotic.noise
    exact div_le_div_of_nonneg_right (one_le_pow₀ hL) hM.le
  have hε' : ε ≤ 1 / M := by
    unfold ε
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hpoly : M ^ (20 : ℕ) * ε = 1 / M := by
    unfold ε
    rw [← Real.rpow_natCast, ← Real.rpow_add hM, one_div, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have htail :
      (B * M ^ 20 / L) * ε ≤ B * MainMassAsymptotic.noise M := calc
    _ = B * (M ^ 20 * ε) / L := by ring
    _ ≤ B * (1 / M) := by rw [hpoly]; exact div_le_self (by positivity) hL
    _ ≤ _ := mul_le_mul_of_nonneg_left hind hB
  have hmain :
      A * (δ + 2 * ε) ≤ A * (Cs + 2) * MainMassAsymptotic.noise M := calc
    _ ≤ A * (Cs * MainMassAsymptotic.noise M + 2 * MainMassAsymptotic.noise M) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hε'.trans hind) (by norm_num))) hA
    _ = _ := by ring
  refine (hbound W hm hL hLM fit hcov hlocal hδ hδm hε hpath hloc).trans ?_
  calc
    _ ≤ T ^ 2 * Y * (err / L + D * MainMassAsymptotic.noise M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht := add_le_add hmain htail
      dsimp only [D]
      linarith only [ht]
    _ ≤ T ^ 2 * Y * (max 1 D * (err / L + MainMassAsymptotic.noise M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add]
      exact add_le_add (by
        nth_rw 1 [← one_mul (err / L)]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold MainMassAsymptotic.noise; positivity))
    _ = _ := by ring

open MainMassTruncation MainWordBlock MainWordGaussian MainWordTemperature
open MainMassDrift (scaledDebit)
open private words mem_words from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private binFloor_pos binFloor_le_one from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordRelative
open private retained complementMean_le support_le_exp from QG.Scalar.BlackHoles.Microscopic.Emission.MainProjectedThird
open private main_index_pos from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordTemperature
open private pow_card_exp_le from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDriftUniform

/-- For the same clipped original word list, the literal transition has
the quadratic relative error, with no change of support or gate. Both
scaled projected coordinates have a uniform frozen score cap. -/
theorem eventually_local_covariance_window (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K D : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H)
    (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ M₀ B C C' A : ℝ, 0 < B ∧ 0 ≤ C ∧ 0 ≤ C' ∧ 0 ≤ A ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H → x ≤ d.x₀ →
      d.list ⊆ modes → (d.list.card : ℝ) ≤ K → ∀ (g : Gates F d) {m : ℕ}, main d m →
      let M := s.2.1
      let L := length₂ s
      let G := retained g m x (B / a)
      let ε := A * (L ^ 2 / M ^ 2)
      0 < M ∧ 1 ≤ L ∧ ε ≤ 1 / 2 ∧
        4 ≤ M ∧ 4 ≤ Real.log M ∧ L ≤ M ∧
        ((binCountCap H K + 2) * Real.log 2 + 4 ≤ (ρ * x / 2) * B) ∧
        (∀ w ∈ G, 0 < frozenWordWeight g m w ∧
          |transition g m w - frozenWordWeight g m w| ≤ ε * frozenWordWeight g m w) ∧
        (∀ r : Fin 2 → ℝ, (∀ i, |r i| ≤ D) → ∀ w ∈ G,
          |rawProjection s (scaledRow M r) (frozenWordWeight g m) w| ≤ C * L) ∧
        (transitionMean g m (fun w => if w ∉ G then (1 : ℝ) else 0) ≤ 11 * Real.exp (-4 * L)) ∧
        ((wordSupportCard g m : ℝ) ≤ Real.exp (M ^ 4 / 4)) ∧
        (∀ w, part w (mainBins d) → (w ∈ G ↔ (wordCount d w : ℝ) ≤ (B / a) * L)) ∧
        (∀ r : Fin 2 → ℝ, (∀ i, |r i| ≤ D) →
          ∀ w, part w (mainBins d) →
            |rawProjection s (scaledRow M r) (frozenWordWeight g m) w| ≤
              C' * (L + scaledDebit s M w)) := by
  let βlo := ρ * x
  let βhi := 4 * rmax
  have hβlo : 0 < βlo := mul_pos hρ hx
  have hβband : 2 * βlo ≤ βhi := by
    have h := mul_le_mul hr hx2 hx.le (hρ.le.trans hr)
    dsimp only [βlo, βhi]
    linarith only [h]
  have hH₀ := ha.le.trans haH
  obtain ⟨Bclip, hBclip, Mclip, hclip⟩ := main_clippedDebit_uniform ρ a x H K hρ ha hx hH₀ hK
  let J := binCountCap H K
  let B := max Bclip (((J + 2) * Real.log 2 + 4) / (ρ * x / 2))
  have hB : 0 < B := hBclip.trans_le (le_max_left _ _)
  have hB' : (J + 2) * Real.log 2 + 4 ≤ (ρ * x / 2) * B :=
    ((div_le_iff₀ (by positivity : 0 < ρ * x / 2)).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
  let C := B / a
  have hC : 0 ≤ C := div_nonneg hB.le ha.le
  obtain ⟨τ, hτ, htrans⟩ := compact_transmission_floor F modes
    (q := 2 * H) (mul_pos hx ha)
  obtain ⟨Mrel, hrel⟩ := transition_relative_uniform_largeMass βlo βhi a H K C τ ρ rmax x
    hβlo (by linarith only [hβlo, hβband]) ha haH hK hC hτ hρ hx
  let A := max 0 (relativeConstant βlo βhi a H K C τ rmax)
  let S := max 0 (floorExponent βlo βhi a H K C τ)
  have hA : 0 ≤ A := le_max_left _ _
  have hS : 0 ≤ S := le_max_left _ _
  have hJ : 0 ≤ J := by unfold J binCountCap; positivity
  have hsize := (Real.tendsto_log_atTop.eventually
    ((Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop (max 1 (2 * A)))).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 : ℝ)))
  obtain ⟨Msize, hsize⟩ := eventually_atTop.1
    (hsize.and (eventually_ge_atTop (max (max 4 (16 * J)) (H * C / x))))
  let b := -Real.log (binFloor βlo βhi a H τ)
  have hβ' : βlo ≤ βhi := by linarith only [hβlo, hβband]
  have hb : 0 ≤ b := neg_nonneg.mpr (Real.log_nonpos
    (binFloor_pos hβlo ha hτ).le (binFloor_le_one hβlo hβ' ha haH))
  refine ⟨max (max Mclip Mrel) Msize, B, D * (H * C + S), D * max (b * J) (1 + b / a),
    A, hB, by positivity, by positivity, hA, ?_⟩
  intro s hMs d hrate₀ hrate₁ hlo hhi hdx hmodes hcard g m hm
  let M := s.2.1
  let L := length₂ s
  let G := retained g m x C
  let ε := A * (L ^ 2 / M ^ 2)
  have ⟨⟨hsizeM, hlog⟩, hsizeM'⟩ := hsize M ((le_max_right _ _).trans hMs)
  have hMsize := (le_max_left _ _).trans hsizeM'
  have hM₄ : 4 ≤ M := (le_max_left _ _).trans hMsize
  have hMp : 0 < M := by linarith
  have hM₁ : 1 ≤ M := by linarith
  have hlog₁ : 1 ≤ Real.log M := by linarith
  have hL : 1 ≤ L := one_le_pow₀ hlog₁
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hMp hLp)
  have hgrow : max 1 (2 * A) * L ^ 2 ≤ M := by
    rw [Real.exp_log hMp, le_div_iff₀ (by positivity : 0 < Real.log M ^ 4)] at hsizeM
    simpa only [L, length₂, ← pow_mul] using hsizeM
  have hLM : L ≤ M := calc
    _ ≤ L ^ 2 := le_self_pow₀ hL (by decide)
    _ ≤ max 1 (2 * A) * L ^ 2 := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    _ ≤ M := hgrow
  have hε : ε ≤ 1 / 2 := by
    have he := (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * A)) (sq_nonneg L)).trans hgrow
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hMp)]
    have hM₂ : M ≤ M ^ 2 := le_self_pow₀ hM₁ (by decide)
    linarith only [he.trans hM₂]
  have hstat : m ∈ stationaryUsed d := Or.inr (Or.inl hm)
  have hmass : IdleLaw.mass s m / M ∈ Icc x 2 :=
    ⟨(le_div_iff₀ hMp).mpr ((mul_le_mul_of_nonneg_right hdx hMp.le).trans hm.1),
      (div_le_iff₀ hMp).mpr hm.2⟩
  have hβ : nominalTemperature d m ∈ Icc (2 * βlo) βhi := by
    unfold nominalTemperature nativeCenter
    change 2 * βlo ≤ (2 * d.rate * IdleLaw.mass s m) / M ∧
      (2 * d.rate * IdleLaw.mass s m) / M ≤ βhi
    rw [mul_div_assoc]
    constructor
    · have h := mul_le_mul hrate₀ hmass.1 hx.le (hρ.le.trans hrate₀)
      dsimp only [βlo]
      linarith only [h]
    · have h := mul_le_mul hrate₁ hmass.2 (hx.le.trans hmass.1) (hρ.le.trans hr)
      dsimp only [βhi]
      linarith only [h]
  have htr (i : Bin) (hi : i ∈ mainBins d) : τ ≤ binTransmission s F m i := by
    obtain ⟨hiMode, hk⟩ := (mem_mainBins_iff d hMp hLp i).mp hi
    have hkl := hlo.trans hk.1
    have hz : IdleLaw.mass s m / M * scaledFrequency s i.2 ∈ Icc (x * a) (2 * H) :=
      ⟨mul_le_mul hmass.1 hkl ha.le (hx.le.trans hmass.1),
        mul_le_mul hmass.2 (hk.2.trans hhi) (ha.le.trans hkl) (by norm_num)⟩
    unfold binTransmission
    rw [show IdleLaw.mass s m * IdleLaw.mass s i.2 =
      IdleLaw.mass s m / M * scaledFrequency s i.2 by
        unfold scaledFrequency
        rw [← mul_assoc, div_mul_cancel₀ _ hMp.ne']]
    exact htrans i.1 (hmodes hiMode) _ hz
  have hwindow (w : IdleLaw.Word) (hwpart : part w (mainBins d))
      (hwcount : (wordCount d w : ℝ) ≤ C * L) :
      0 < frozenWordWeight g m w ∧
      -Real.log (frozenWordWeight g m w) ≤ S * L ∧
      |transition g m w - frozenWordWeight g m w| ≤ ε * frozenWordWeight g m w := by
    rw [← mainLikelihood_nominal_eq_frozenWordWeight g hMp]
    let q := mainLikelihood g m w (nominalTemperature d m)
    have hfloor := mainLikelihood_floor g hMp hL hm hwpart hβlo ha hτ
      ⟨by linarith only [hβ.1, hβlo], hβ.2⟩ hlo hhi hcard hwcount (fun i hi => Or.inr (htr i hi))
    have hq : 0 < q := (Real.exp_pos _).trans_le hfloor
    have hlogq : -Real.log q ≤ S * L := by
      have h := Real.log_le_log (Real.exp_pos _) hfloor
      rw [Real.log_exp] at h
      exact (by linarith only [h] : -Real.log q ≤ floorExponent βlo βhi a H K C τ * L).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hLp.le)
    have hratio := hrel (((le_max_right Mclip Mrel).trans (le_max_left _ _)).trans hMs)
      d hrate₀ hrate₁ hlo hhi hcard hdx g hm hβ hwpart hwcount (fun i hi => Or.inr (htr i hi))
    have hεratio : |transition g m w / q - 1| ≤ ε := hratio.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← div_self hq.ne', ← sub_div, abs_div, abs_of_pos hq, div_le_iff₀ hq] at hεratio
    exact ⟨hq, hlogq, hεratio⟩
  refine ⟨hMp, hL, hε, hM₄, hlog, hLM, hB', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨_, _, _, hwpart, hwcount, _⟩ := Finset.mem_filter.mp hw
    exact ⟨(hwindow w hwpart hwcount).1, (hwindow w hwpart hwcount).2.2⟩
  · intro r hrow w hw
    obtain ⟨_, _, _, hwpart, hwcount, _⟩ := Finset.mem_filter.mp hw
    obtain ⟨hq, hlog, _⟩ := hwindow w hwpart hwcount
    have hq1 : frozenWordWeight g m w ≤ 1 := by
      simpa only [Finset.sum_singleton] using
        frozenWordWeight_sum_le_one g hs (main_index_pos hMp hm) {w}
    have hsu : 0 ≤ -Real.log (frozenWordWeight g m w) :=
      neg_nonneg.mpr (Real.log_nonpos hq.le hq1)
    have hdebit := mainDebit_le hMp hLp hH₀ hhi hwpart hwcount
    unfold rawProjection scaledRow
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (M * r 0), abs_mul M, abs_mul (r 1), abs_of_pos hMp, abs_of_nonneg hsu]
    have hadd : |-(index w : ℝ) * spacing s| = IdleLaw.mass s (index w) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hs]
      rfl
    rw [hadd]
    calc
      _ ≤ (M * D) * (H * C * L / M) + D * (S * L) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hrow 0) hMp.le) hdebit
          (mul_nonneg (Nat.cast_nonneg _) hs.le) (mul_nonneg hMp.le hD))
          (mul_le_mul (hrow 1) hlog hsu hD)
      _ = _ := by field_simp [hMp.ne']; ring
  · have htail := (hclip (((le_max_left Mclip Mrel).trans (le_max_left _ _)).trans hMs)
      d hrate₀ hlo hdx hhi hcard g m hm).1
    have hmono : upperDebitProbability g m M (B * L) ≤ upperDebitProbability g m M (Bclip * L) := by
      unfold upperDebitProbability
      apply ENNReal.tsum_le_tsum
      intro w
      apply mul_le_mul_left
      unfold upperDebitIndicator
      split_ifs with hw hw'
      · exact le_rfl
      · exact (hw' ((mul_le_mul_of_nonneg_right (le_max_left _ _) hLp.le).trans_lt hw)).elim
      · exact zero_le
      · exact le_rfl
    exact (complementMean_le g hstat hm hMp hLp ha hlo hmass).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans htail)).trans_eq
        (ENNReal.toReal_ofReal (by positivity)))
  · exact support_le_exp g hstat hm hhi hcard hJ hM₄ hL hLM ((le_max_right _ _).trans hMsize)
  · intro w hwpart
    constructor
    · intro hw
      exact (Finset.mem_filter.mp hw).2.2.2.2.1
    · intro hwcount
      obtain ⟨hq, _, hrw⟩ := hwindow w hwpart hwcount
      have hp : 0 < transition g m w := by
        have hhalf := mul_le_mul_of_nonneg_right hε hq.le
        have hlo' := (abs_le.mp (hrw.trans hhalf)).1
        linarith only [hlo', hq]
      have hdebit := mainDebit_le hMp hLp hH₀ hhi hwpart hwcount
      have hsize' : H * C ≤ x * M := (div_le_iff₀ hx).mp
        ((le_max_right _ _).trans hsizeM') |>.trans_eq (mul_comm M x)
      have hmass' : IdleLaw.mass s (index w) ≤ IdleLaw.mass s m := calc
        _ ≤ H * C * L / M := hdebit
        _ ≤ H * C := (div_le_iff₀ hMp).mpr
          (mul_le_mul_of_nonneg_left hLM (mul_nonneg hH₀ hC))
        _ ≤ x * M := hsize'
        _ ≤ _ := (le_div_iff₀ hMp).mp hmass.1
      have hindex : index w ≤ m := by
        unfold IdleLaw.mass at hmass'
        exact_mod_cast le_of_mul_le_mul_right hmass' hs
      exact Finset.mem_filter.mpr ⟨(mem_words g hstat w).mpr hp, hm, hmass, hwpart, hwcount, hindex⟩
  · intro r hrow w hwpart
    let n := (wordCount d w : ℝ)
    have hβ'' : nominalTemperature d m ∈ Icc βlo βhi :=
      ⟨by linarith only [hβlo, hβ.1], hβ.2⟩
    have hfloor := mainLikelihood_floor g hMp hL hm hwpart hβlo ha hτ hβ'' hlo hhi hcard
      (C := n / L) (le_of_eq (div_mul_cancel₀ n hLp.ne').symm)
      (fun i hi => Or.inr (htr i hi))
    rw [mainLikelihood_nominal_eq_frozenWordWeight g hMp] at hfloor
    have hq : 0 < frozenWordWeight g m w := (Real.exp_pos _).trans_le hfloor
    have hq1 : frozenWordWeight g m w ≤ 1 := by
      simpa only [Finset.sum_singleton] using
        frozenWordWeight_sum_le_one g hs (main_index_pos hMp hm) {w}
    have hsu := neg_nonneg.mpr (Real.log_nonpos hq.le hq1)
    have hsu' : -Real.log (frozenWordWeight g m w) ≤ b * (J * L + n) := by
      have h := Real.log_le_log (Real.exp_pos _) hfloor
      rw [Real.log_exp] at h
      unfold floorExponent at h
      change -( -(J + n / L) * Real.log (binFloor βlo βhi a H τ) * L) ≤ _ at h
      have he : -(J + n / L) * Real.log (binFloor βlo βhi a H τ) * L = b * (J * L + n) := by
        unfold b
        field_simp
      rw [he] at h
      linarith only [h]
    have hcount : n ≤ scaledDebit s M w / a :=
      (le_div_iff₀ ha).mpr ((mul_comm n a).trans_le (count_le_scaledDebit hMp hLp hlo hwpart))
    have hv : 0 ≤ scaledDebit s M w := by unfold scaledDebit IdleLaw.mass; positivity
    have hproj := abs_add_le ((scaledRow M r 0) * (-(index w : ℝ) * spacing s))
      ((scaledRow M r 1) * (-Real.log (frozenWordWeight g m w)))
    unfold scaledRow at hproj
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false] at hproj
    have hadd : |-(index w : ℝ) * spacing s| = IdleLaw.mass s (index w) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hs]
      rfl
    rw [abs_mul (M * r 0), abs_mul M, abs_mul (r 1), abs_of_pos hMp,
      abs_of_nonneg hsu, hadd] at hproj
    refine hproj.trans ?_
    calc
      _ ≤ D * scaledDebit s M w + D * (b * (J * L + n)) := by
        apply add_le_add
        · unfold scaledDebit
          calc
            _ ≤ M * D * IdleLaw.mass s (index w) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow 0) hMp.le)
                (mul_nonneg (Nat.cast_nonneg _) hs.le)
            _ = _ := by ring
        · exact mul_le_mul (hrow 1) hsu' hsu hD
      _ ≤ D * scaledDebit s M w + D * (b * (J * L + scaledDebit s M w / a)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcount) hb) hD)
      _ = D * ((b * J) * L + (1 + b / a) * scaledDebit s M w) := by ring
      _ ≤ D * max (b * J) (1 + b / a) * (L + scaledDebit s M w) := by
        calc
          _ ≤ D * (max (b * J) (1 + b / a) * L +
              max (b * J) (1 + b / a) * scaledDebit s M w) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hLp.le)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)) hD
          _ = _ := by ring

/-- The omitted first and second moments of the actual scaled score cost
at most a constant times `exp (-2 * length₂ s)`. The cutoff `M ^ 4`
absorbs the support-cardinality bound without replacing the word law. -/
theorem scaledProjectionTailBudget_le (g : Gates F d) {m : ℕ} (hm : main d m)
    (r : Fin 2 → ℝ) {D : ℝ} (hD : 0 ≤ D) (hrow : ∀ i, |r i| ≤ D)
    (hM : 4 ≤ s.2.1) (hlog : 4 ≤ Real.log s.2.1) (hLM : length₂ s ≤ s.2.1)
    (hs : 0 ≤ spacing s)
    (hcard : (wordSupportCard g m : ℝ) ≤ Real.exp (s.2.1 ^ 4 / 4)) {k : ℕ} (hk : k ≤ 2) :
    projectionTailBudget g m (scaledRow s.2.1 r) k (s.2.1 ^ 4)
      (11 * Real.exp (-4 * length₂ s)) ≤
      (3 * D) ^ k * (11 + (2 * (k : ℝ)) ^ k) * Real.exp (-2 * length₂ s) := by
  let M := s.2.1
  let L := length₂ s
  let row := scaledRow M r
  have hMp : 0 < M := by linarith
  have hM₁ : 1 ≤ M := by linarith
  have hL : 0 ≤ L := sq_nonneg _
  have hrow₀ : |row 0| ≤ M * D := by
    simp only [row, scaledRow, ite_true, abs_mul, abs_of_pos hMp]
    exact mul_le_mul_of_nonneg_left (hrow 0) hMp.le
  have hrow₁ : |row 1| ≤ D := by simpa [row, scaledRow] using hrow 1
  have hdebit₀ : 0 ≤ debitBound s m row := by unfold debitBound; positivity
  have hdebit : debitBound s m row ≤ 2 * D * M ^ 2 := calc
    _ ≤ (M * D) * (2 * M) := mul_le_mul hrow₀ hm.2
      (mul_nonneg (Nat.cast_nonneg _) hs) (mul_nonneg hMp.le hD)
    _ = _ := by ring
  have hML : M ^ 4 ≤ Real.exp L := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    have h := mul_le_mul_of_nonneg_right hlog (show 0 ≤ Real.log M by linarith)
    simpa [L, length₂, pow_two] using h
  have hM₂ : M ^ 2 ≤ Real.exp L := (pow_le_pow_right₀ hM₁ (show 2 ≤ 4 by decide)).trans hML
  have hOne : 1 ≤ Real.exp L := Real.one_le_exp_iff.mpr hL
  have hlow : debitBound s m row + |row 1| * M ^ 4 ≤ 3 * D * Real.exp L := calc
    _ ≤ 2 * D * M ^ 2 + D * M ^ 4 :=
      add_le_add hdebit (mul_le_mul_of_nonneg_right hrow₁ (by positivity))
    _ ≤ 2 * D * Real.exp L + D * Real.exp L :=
      add_le_add (mul_le_mul_of_nonneg_left hM₂ (by positivity)) (mul_le_mul_of_nonneg_left hML hD)
    _ = _ := by ring
  have hhigh : debitBound s m row + |row 1| ≤ 3 * D * Real.exp L := calc
    _ ≤ 2 * D * M ^ 2 + D * 1 := by simpa using add_le_add hdebit hrow₁
    _ ≤ 2 * D * Real.exp L + D * Real.exp L :=
      add_le_add (mul_le_mul_of_nonneg_left hM₂ (by positivity)) (mul_le_mul_of_nonneg_left hOne hD)
    _ = _ := by ring
  have hMk : 4 * L ≤ M ^ 4 / 4 := by
    have hMpow : 16 * M ≤ M ^ 4 := calc
      _ ≤ M * (4 ^ 3 : ℝ) := by linarith
      _ ≤ M * M ^ 3 := by gcongr
      _ = _ := by ring
    linarith only [hLM, hMpow]
  have hkn : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hkL : (k : ℝ) * L ≤ 2 * L := mul_le_mul_of_nonneg_right hkn hL
  have htail : (wordSupportCard g m : ℝ) * ((2 * (k : ℝ)) ^ k * Real.exp (-M ^ 4 / 2)) ≤
      (2 * (k : ℝ)) ^ k * Real.exp (-M ^ 4 / 4) := calc
    _ ≤ Real.exp (M ^ 4 / 4) * ((2 * (k : ℝ)) ^ k * Real.exp (-M ^ 4 / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
  change (debitBound s m row + |row 1| * M ^ 4) ^ k * (11 * Real.exp (-4 * L)) +
    (debitBound s m row + |row 1|) ^ k *
      ((wordSupportCard g m : ℝ) * ((2 * (k : ℝ)) ^ k * Real.exp (-M ^ 4 / 2))) ≤ _
  calc
    _ ≤ (3 * D * Real.exp L) ^ k * (11 * Real.exp (-4 * L)) +
        (3 * D * Real.exp L) ^ k * ((2 * (k : ℝ)) ^ k * Real.exp (-M ^ 4 / 4)) :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow k) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hhigh k) htail (by positivity) (by positivity))
    _ = ((3 * D) ^ k * 11) * Real.exp ((k : ℝ) * L + -4 * L) +
        ((3 * D) ^ k * (2 * (k : ℝ)) ^ k) * Real.exp ((k : ℝ) * L + -(M ^ 4 / 4)) := by
      simp only [Real.exp_add, Real.exp_nat_mul, mul_pow]
      ring
    _ ≤ ((3 * D) ^ k * 11) * Real.exp (-2 * L) +
        ((3 * D) ^ k * (2 * (k : ℝ)) ^ k) * Real.exp (-2 * L) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hkL])) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hkL, hMk])) (by positivity))
    _ = _ := by ring

open private wordOnEquiv wordOn_apply from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private emitted_hasSum_one from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison
open private wordEnergy_eq from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDrift

/-- The frozen outgoing physical debit has a finite exponential moment
bounded by the incoming thermal product at the same temperature. -/
theorem frozenDebit_exponential_le (g : Gates F d) {m : ℕ} (hm : 0 < m)
    (hs : 0 < spacing s) {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ d.rate * IdleLaw.mass s m) :
    (∑' w, ENNReal.ofReal (Real.exp (t * IdleLaw.mass s (index w))) *
        ENNReal.ofReal (frozenWordWeight g m w)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (g.slots.I m).card) := by
  let I := g.slots.I m
  let ω := cavityFrequency g.slots m
  let u := 2 * d.rate * IdleLaw.mass s m
  have hE : 0 < IdleLaw.mass s m := mul_pos (Nat.cast_pos.mpr hm) hs
  have hu : 0 < u := by unfold u; exact mul_pos (mul_pos (by norm_num) d.allowed.2.2.2.2.1.1) hE
  have ht₂ : t ≤ u / 2 := by unfold u; linarith only [htu]
  have hu' : t < u := by linarith only [ht₂, hu]
  have hω (i : I) := cavityFrequency_pos g.slots hs m i
  let p (a : I → ℕ) := thermalOccupationProduct ω u a
  let Q (a : I → ℕ) (w : IdleLaw.Word) := ENNReal.ofReal ‖emitted s F m (wordOn I a) w‖ ^ 2
  let H (a : I → ℕ) := ENNReal.ofReal (Real.exp (t * occupationEnergy ω a))
  have hcond (w : IdleLaw.Word) : ENNReal.ofReal (frozenWordWeight g m w) = ∑' a, p a * Q a w :=
    (conditional_eq_thermal_thinning g hs hm hu w).symm
  have htotal (a : I → ℕ) : (∑' w, Q a w) = 1 := by
    have hpart : part (wordOn I a) I := (wordOnEquiv I a).property
    have hsum := emitted_hasSum_one (F := F) m hpart (fun i hi => mul_pos hE (hω ⟨i, hi⟩))
    simp only [Q, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]
  have hdom (a : I → ℕ) (w : IdleLaw.Word) :
      ENNReal.ofReal (Real.exp (t * IdleLaw.mass s (index w))) * (p a * Q a w) ≤
        H a * (p a * Q a w) := by
    by_cases hle : w ≤ wordOn I a
    · have hindex : index w ≤ index (wordOn I a) :=
        Finsupp.sum_le_sum_index hle (fun i _ _ _ h => Nat.mul_le_mul_left i.2 h) (fun _ _ => Nat.mul_zero _)
      have he : occupationEnergy ω a = IdleLaw.mass s (index (wordOn I a)) := by
        change occupationEnergy (fun i : I => IdleLaw.mass s i.val.2) a = _
        have hpart : part (wordOn I a) I := (wordOnEquiv I a).property
        simpa only [wordOn_apply] using wordEnergy_eq (s := s) _ hpart
      apply mul_le_mul_left _ _
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [he]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hindex) hs.le) ht
    · simp [Q, IdleLaw.emitted, hle]
  simp_rw [hcond, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc
    _ ≤ ∑' a, ∑' w, H a * (p a * Q a w) :=
      ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum (hdom a)
    _ = ∑' a, H a * p a := by
      apply tsum_congr
      intro a
      simp_rw [← mul_assoc, ENNReal.tsum_mul_left, htotal, mul_one]
    _ = ENNReal.ofReal (∏ i, (1 - Real.exp (-u * ω i)) / (1 - Real.exp (-(u - t) * ω i))) :=
      thermalOccupationProduct_mgf ω hω hu hu'
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Fintype.card_coe I, ← Finset.card_univ (α := I), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => div_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (hω i).le)))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hu'.le)) (hω i).le))))
        (fun i _ => geometric_tilt_ratio_le_two (hω i) hu ht₂)

open private power_le_exp_half from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

/-- A frozen score with an affine debit cap has an exponentially small
omitted first or second absolute moment on the same retained original
words. The list cardinality and the tilt are left explicit. -/
theorem frozenOmittedMoment_le (g : Gates F d) {m : ℕ}
    (hm₀ : 0 < m) (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hs : 0 < spacing s)
    {B C θ : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hθ : 0 < θ)
    (ht : 2 * θ * s.2.1 ≤ d.rate * IdleLaw.mass s m)
    (G : Finset IdleLaw.Word) (y : IdleLaw.Word → ℝ)
    (hkeep : ∀ w, part w (mainBins d) → (scaledDebit s s.2.1 w ≤ B * length₂ s) → w ∈ G)
    (hcap : ∀ w, part w (mainBins d) → |y w| ≤ C * (length₂ s + scaledDebit s s.2.1 w))
    {k : ℕ} (hk : 0 < k) :
    (∑' w, if w ∉ G ∧ part w (mainBins d) then
      ENNReal.ofReal (|y w| ^ k) * ENNReal.ofReal (frozenWordWeight g m w) else 0) ≤
      ENNReal.ofReal ((C * (1 + 1 / B) * ((k : ℝ) / θ)) ^ k *
        (Real.exp (-θ * (B * length₂ s)) * (2 : ℝ) ^ (g.slots.I m).card)) := by
  let M := s.2.1
  let L := length₂ s
  let Q := (C * (1 + 1 / B) * ((k : ℝ) / θ)) ^ k
  let A := Q * Real.exp (-θ * (B * L))
  have hA : 0 ≤ A := by unfold A Q; positivity
  have hterm (w : IdleLaw.Word) (hw : w ∉ G ∧ part w (mainBins d)) :
      |y w| ^ k ≤ A * Real.exp ((2 * θ * M) * IdleLaw.mass s (index w)) := by
    let v := scaledDebit s M w
    have hv : 0 ≤ v := by unfold v scaledDebit IdleLaw.mass; positivity
    have hvB : B * L ≤ v := (lt_of_not_ge (fun hv' => hw.1 (hkeep w hw.2 hv'))).le
    have hLv : L + v ≤ (1 + 1 / B) * v := by
      have h := (le_div_iff₀ hB).mpr ((mul_comm L B).trans_le hvB)
      rw [add_mul, one_mul, one_div_mul_eq_div]
      linarith only [h]
    have hpow : v ^ k ≤ ((k : ℝ) / θ) ^ k * Real.exp (θ * v) := by
      have h := power_le_exp_half hk (u := 2 * θ * v) (by positivity)
      rw [mul_pow, show 2 * θ * v / 2 = θ * v by ring] at h
      have he : (2 * (k : ℝ)) ^ k / (2 * θ) ^ k = ((k : ℝ) / θ) ^ k := by
        rw [← div_pow]
        congr 1
        field_simp
      rw [← he, div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity : 0 < (2 * θ) ^ k)).mpr (by simpa [mul_comm] using h)
    have hexp : Real.exp (θ * v) ≤
        Real.exp (-θ * (B * L)) * Real.exp ((2 * θ * M) * IdleLaw.mass s (index w)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hvB hθ.le
      change θ * v ≤ -θ * (B * L) + (2 * θ * M) * IdleLaw.mass s (index w)
      have he : v = M * IdleLaw.mass s (index w) := rfl
      rw [he] at h ⊢
      nlinarith only [h]
    calc
      _ ≤ (C * (L + v)) ^ k := pow_le_pow_left₀ (abs_nonneg _) (hcap w hw.2) k
      _ ≤ (C * (1 + 1 / B) * v) ^ k := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hLv hC).trans_eq (by ring)) k
      _ ≤ Q * Real.exp (θ * v) := by
        dsimp only [Q]
        rw [mul_pow (C * (1 + 1 / B)) v, mul_pow (C * (1 + 1 / B)) ((k : ℝ) / θ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hexp (by unfold Q; positivity)).trans_eq (by unfold A; ring)
  calc
    _ ≤ ∑' w, ENNReal.ofReal A * (ENNReal.ofReal (Real.exp ((2 * θ * M) * IdleLaw.mass s (index w))) *
        ENNReal.ofReal (frozenWordWeight g m w)) := by
      refine ENNReal.tsum_le_tsum fun w => ?_
      split_ifs with hw
      · rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hterm w hw)) _
      · exact zero_le
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      have h := mul_le_mul_right (frozenDebit_exponential_le g hm₀ hs (by positivity) ht)
        (ENNReal.ofReal A)
      exact h.trans_eq (by rw [← ENNReal.ofReal_mul hA]; unfold A Q; congr 1; ring)

open private frozenSuccess geometricLane_moments
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

/-- The full frozen scaled score belongs to `L²` on the independent
occupation law, including all words omitted by the physical cutoff. -/
theorem frozenProjection_memLp_two (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    (row : Fin 2 → ℝ) :
    MemLp (fun a : (g.slots.I m) → ℕ =>
      rawProjection s row (frozenWordWeight g m) (wordOn (g.slots.I m) a)) 2
      (frozenOccupationMeasure g hs hm) := by
  let I := g.slots.I m
  let P (i : I) := geometricMeasure (frozenSuccess g hs hm i)
  have hline (i : I) := geometricLane_moments (frozenBinRatio_pos_lt_one g hs hm i).1
    (frozenBinRatio_pos_lt_one g hs hm i).2 (frozenSuccess g hs hm i) rfl
    (row 1 * (-Real.log (1 - frozenBinRatio g m i)))
    (-row 0 * IdleLaw.mass s i.val.2 + row 1 * (-Real.log (frozenBinRatio g m i)))
  have hx : (fun a : I → ℕ => rawProjection s row (frozenWordWeight g m) (wordOn I a)) =
      ∑ i : I, (fun a : I → ℕ => frozenLaneProjection g m row i (a i)) := by
    funext a
    rw [Finset.sum_apply]
    have hpart : part (wordOn I a) I := (wordOnEquiv I a).property
    exact (frozenProjection_eq_laneSum g hs hm row hpart).trans
      (Finset.sum_congr rfl fun i _ => congrArg (frozenLaneProjection g m row i) (wordOn_apply a i))
  change MemLp (fun a : I → ℕ => rawProjection s row (frozenWordWeight g m) (wordOn I a))
    2 (Measure.pi P)
  rw [hx]
  exact memLp_finsetSum' Finset.univ fun i _ => (hline i).1.comp_measurePreserving (measurePreserving_eval P i)

/-- The difference from the full frozen moment is bounded by the exact
absolute moment of the omitted words. -/
theorem frozenWindowMoment_error (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm₀ : 0 < m)
    (hm : main d m) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    (G : Finset IdleLaw.Word) (hG : ∀ w ∈ G, part w (mainBins d))
    (y : IdleLaw.Word → ℝ) (k : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hi : Integrable (fun a : (g.slots.I m) → ℕ => y (wordOn (g.slots.I m) a) ^ k)
      (frozenOccupationMeasure g hs hm₀))
    (ht : (∑' w, if w ∉ G ∧ part w (mainBins d) then
      ENNReal.ofReal (|y w| ^ k) * ENNReal.ofReal (frozenWordWeight g m w) else 0) ≤ ENNReal.ofReal E) :
    |(∑ w ∈ G, frozenWordWeight g m w * y w ^ k) -
      (∫ a : (g.slots.I m) → ℕ, y (wordOn (g.slots.I m) a) ^ k
        ∂frozenOccupationMeasure g hs hm₀)| ≤ E := by
  let I := g.slots.I m
  let P := frozenOccupationMeasure g hs hm₀
  let X (a : I → ℕ) := y (wordOn I a) ^ k
  let e := wordOnEquiv I
  have hI : mainBins d = I := mainBins_eq_allocated g.slots hM hL hm
  have hpart (w : G) : part w.val I := hI ▸ hG w.val w.property
  have hwInj : Function.Injective (wordOn I) := by
    intro a b hab
    exact e.injective (Subtype.ext hab)
  let f : G ↪ (I → ℕ) := ⟨fun w => e.symm ⟨w.val, hpart w⟩,
    fun a b h => Subtype.ext
      (congrArg (fun w : {w : IdleLaw.Word // part w I} => w.val) (e.symm.injective h))⟩
  have hf (w : G) : wordOn I (f w) = w.val := congrArg Subtype.val (e.apply_symm_apply _)
  let S := G.attach.map f
  have hS (a : I → ℕ) : a ∈ S ↔ wordOn I a ∈ G := by
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      simpa only [hf] using w.property
    · intro ha
      exact ⟨⟨wordOn I a, ha⟩, hwInj (hf ⟨_, ha⟩)⟩
  have hms : MeasurableSet (S : Set (I → ℕ)) := S.finite_toSet.measurableSet
  have hP (a : I → ℕ) : P.real {a} = frozenWordWeight g m (wordOn I a) :=
    frozenOccupationMeasure_real_singleton g hs hm₀ a
  have hgood : ∫ a in (S : Set (I → ℕ)), X a ∂P = ∑ w ∈ G, frozenWordWeight g m w * y w ^ k := by
    rw [setIntegral_finset S hi.integrableOn, Finset.sum_map, ← Finset.sum_attach G]
    apply Finset.sum_congr rfl
    intro w _
    rw [hP, smul_eq_mul]
    change frozenWordWeight g m (wordOn I (f w)) * y (wordOn I (f w)) ^ k = _
    rw [hf]
  have hbad : (∫⁻ a, ENNReal.ofReal ‖((S : Set (I → ℕ))ᶜ.indicator X) a‖ ∂P) ≤ ENNReal.ofReal E := by
    rw [lintegral_countable']
    let b (w : IdleLaw.Word) := if w ∉ G ∧ part w (mainBins d) then
      ENNReal.ofReal (|y w| ^ k) * ENNReal.ofReal (frozenWordWeight g m w) else 0
    refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective hwInj b).trans ht)
    apply ENNReal.tsum_le_tsum
    intro a
    have hp : part (wordOn I a) (mainBins d) := hI.symm ▸ (e a).property
    by_cases ha : a ∈ S
    · simp [Set.indicator_of_notMem (show a ∉ (S : Set (I → ℕ))ᶜ by exact not_not_intro ha)]
    · have hv : wordOn I a ∉ G := mt (hS a).mpr ha
      have hp' : P {a} = ENNReal.ofReal (frozenWordWeight g m (wordOn I a)) := by
        have : IsProbabilityMeasure P := by unfold P frozenOccupationMeasure; infer_instance
        rw [← hP, ofReal_measureReal]
      rw [Set.indicator_of_mem (show a ∈ (S : Set (I → ℕ))ᶜ from ha), hp']
      simp [X, Real.norm_eq_abs, b, hv, hp]
  change |(∑ w ∈ G, frozenWordWeight g m w * y w ^ k) - (∫ a, X a ∂P)| ≤ E
  rw [← hgood, abs_sub_comm, ← setIntegral_compl hms hi, ← integral_indicator hms.compl, ← Real.norm_eq_abs]
  exact (norm_integral_le_lintegral_norm _).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal hE))

/-- Uniform `O(L^4/M^2)` one-contact covariance error on the original
main list. The frozen and actual tails use the same retained word set. -/
theorem eventually_mainCovarianceError (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H)
    (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K) :
    ∃ M₀ C : ℝ, 0 ≤ C ∧ ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H → x ≤ d.x₀ →
      d.list ⊆ modes → (d.list.card : ℝ) ≤ K → ∀ (g : Gates F d) {m : ℕ}, main d m →
      0 < s.2.1 ∧ 1 ≤ length₂ s ∧ length₂ s ≤ s.2.1 ∧
      ∀ i k, |scaledContactCovariance g s.2.1 m i k -
        length₂ s * mainCovariance d F (IdleLaw.mass s m / s.2.1) i k| ≤
          C * (length₂ s ^ 4 / s.2.1 ^ 2) := by
  obtain ⟨M₀, B, C, C', A, hB, hC, hC', hA, hwin⟩ :=
    eventually_local_covariance_window F modes ρ rmax a H x K 1 hρ hr ha haH hx hx2 hK zero_le_one
  let J := binCountCap H K + 2
  let θ := ρ * x / 2
  have hθ : 0 < θ := by unfold θ; positivity
  let R (k : ℕ) := (C' * (1 + 1 / B) * ((k : ℝ) / θ)) ^ k
  have hR (k : ℕ) : 0 ≤ R k := by unfold R; positivity
  let H₁ := A * (C + 2) + 39 + R 1
  let H₂ := A * (C ^ 2 + 4 * C + 2) + 243 + R 2
  let Cμ := C + R 1
  let Cvar := H₂ + H₁ * (2 * Cμ + H₁)
  have hH₁ : 0 ≤ H₁ := by unfold H₁; positivity
  have hH₂ : 0 ≤ H₂ := by unfold H₂; positivity
  have hCμ : 0 ≤ Cμ := by unfold Cμ; positivity
  have hCvar : 0 ≤ Cvar := by unfold Cvar; positivity
  refine ⟨M₀, 3 / 2 * Cvar, by positivity, ?_⟩
  intro s hMs d hrate₀ hrate₁ hlo hhi hdx hmodes hcard g m hm
  obtain ⟨hM, hL₁, hε, hM₄, hlog, hLM, hB', hqrel, hcap, hbad, hcardWord, hkeep, haff⟩ :=
    hwin hMs d hrate₀ hrate₁ hlo hhi hdx hmodes hcard g hm
  let M := s.2.1
  let L := length₂ s
  let δ := L ^ 2 / M ^ 2
  let G := retained g m x (B / a)
  let ε := A * δ
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  have hm₀ := main_index_pos hM hm
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := (div_le_one (sq_pos_of_pos hM)).mpr (pow_le_pow_left₀ hL.le hLM 2)
  have hε₀ : 0 ≤ ε := mul_nonneg hA hδ₀
  have hlogL : Real.log M ≤ L := by
    change Real.log M ≤ Real.log M ^ 2
    nlinarith only [mul_nonneg (show 0 ≤ Real.log M by linarith) (show 0 ≤ Real.log M - 1 by linarith)]
  have heδ : Real.exp (-2 * L) ≤ δ := calc
    _ ≤ Real.exp (-(2 * Real.log M)) := Real.exp_le_exp.mpr (by linarith only [hlogL])
    _ = 1 / M ^ 2 := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log M = (2 : ℕ) * Real.log M by norm_cast,
        Real.exp_nat_mul, Real.exp_log hM, one_div]
    _ ≤ δ := div_le_div_of_nonneg_right (one_le_pow₀ hL₁) (sq_nonneg M)
  have hδL : δ ≤ L * δ := le_mul_of_one_le_left hδ₀ hL₁
  have hδLL : L * δ ≤ L ^ 2 * δ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ (by decide)) hδ₀
  have hθt : 2 * θ * M ≤ d.rate * IdleLaw.mass s m := by
    have hmlo := (mul_le_mul_of_nonneg_right hdx hM.le).trans hm.1
    have h := mul_le_mul hrate₀ hmlo (mul_nonneg hx.le hM.le) (hρ.le.trans hrate₀)
    unfold θ
    linarith only [show 2 * (ρ * x / 2) * M = ρ * (x * M) by ring, h]
  have htherm :
      Real.exp (-θ * (B * L)) * (2 : ℝ) ^ (g.slots.I m).card ≤ Real.exp (-4 * L) := by
    have hc := stationaryList_card_le g.slots hM hL₁ hcard hhi m
    have h₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have hp := pow_card_exp_le (N := (g.slots.I m).card) (D := 2) (by norm_num) le_rfl
      (by norm_num) (mul_le_mul_of_nonneg_right hc h₂)
    calc
      _ ≤ Real.exp (-θ * (B * L)) * Real.exp (J * L * Real.log 2) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hB' hL.le
        change (J * Real.log 2 + 4) * L ≤ θ * B * L at h
        linarith only [h, show -θ * (B * L) + J * L * Real.log 2 =
          J * Real.log 2 * L - θ * B * L by ring,
          show (J * Real.log 2 + 4) * L = J * Real.log 2 * L + 4 * L by ring]
  have hG (w : IdleLaw.Word) (hw : w ∈ G) : part w (mainBins d) :=
    (Finset.mem_filter.mp hw).2.2.2.1
  have hkeep' (w : IdleLaw.Word) (hw : part w (mainBins d))
      (hv : scaledDebit s M w ≤ B * L) : w ∈ G := by
    apply (hkeep w hw).mpr
    rw [show B / a * L = B * L / a by ring]
    exact (le_div_iff₀ ha).mpr ((mul_comm _ a).trans_le ((count_le_scaledDebit hM hL hlo hw).trans hv))
  have hcut : 1 ≤ M ^ 4 := one_le_pow₀ (by linarith only [hM₄] : 1 ≤ M)
  refine ⟨hM, hL₁, hLM, ?_⟩
  intro i j
  have hproj (r : Fin 2 → ℝ) (hrow : ∀ i, |r i| ≤ 1) :
      |covarianceForm r (scaledContactCovariance g M m) -
        L * covarianceForm r (mainCovariance d F (IdleLaw.mass s m / M))| ≤ Cvar * (L ^ 4 / M ^ 2) := by
    let P := frozenOccupationMeasure g hs hm₀
    let y := rawProjection s (scaledRow M r) (frozenWordWeight g m)
    let X (α : (g.slots.I m) → ℕ) := y (wordOn (g.slots.I m) α)
    let μ := ∫ α, X α ∂P
    let V := Var[X; P]
    have : IsProbabilityMeasure P := by unfold P frozenOccupationMeasure; infer_instance
    have hX : MemLp X 2 P := frozenProjection_memLp_two g hs hm₀ (scaledRow M r)
    have hI₂ : Integrable (fun α => X α ^ 2) P :=
      (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
    have hraw₂ : (∫ α, X α ^ 2 ∂P) = V + μ ^ 2 := by
      unfold V μ
      rw [variance_eq_sub hX, sub_add_cancel]
      simp only [Pi.pow_apply]
    have homit (k : ℕ) (hk : 0 < k) (hi : Integrable (fun α => X α ^ k) P) :
        |(∑ w ∈ G, frozenWordWeight g m w * y w ^ k) - ∫ α, X α ^ k ∂P| ≤
          R k * Real.exp (-4 * L) := by
      apply frozenWindowMoment_error g hs hm₀ hm hM hL G hG y k _ (by positivity) hi
      exact (frozenOmittedMoment_le g hm₀ hM hL hs hB hC' hθ hθt G y hkeep' (haff r hrow) hk).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htherm (hR k)))
    have hRef₁ := homit 1 (by decide) (by simpa only [pow_one] using hX.integrable (by norm_num))
    simp only [pow_one] at hRef₁
    have hRef₂ := homit 2 (by decide) hI₂
    rw [hraw₂] at hRef₂
    have hmostly := main_projectedCovariance_error g hm hm₀ hM hL hs r G hε₀ hε
      (mul_nonneg hC hL.le) hcut (fun w hw => (hqrel w hw).1) (fun w hw => (hqrel w hw).2)
      (hcap r hrow) hbad hRef₁ hRef₂
    have hval : |∑ w ∈ G, frozenWordWeight g m w * y w| ≤ C * L := calc
      _ ≤ ∑ w ∈ G, |frozenWordWeight g m w * y w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ G, frozenWordWeight g m w * (C * L) := by
        apply Finset.sum_le_sum
        intro w hw
        have hq := (hqrel w hw).1.le
        rw [abs_mul, abs_of_nonneg hq]
        exact mul_le_mul_of_nonneg_left (hcap r hrow w hw) hq
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg hC hL.le) (frozenWordWeight_sum_le_one g hs hm₀ G)
    have he₄₂ : Real.exp (-4 * L) ≤ Real.exp (-2 * L) :=
      Real.exp_le_exp.mpr (by linarith only [hL])
    have hμ : |μ| ≤ Cμ * L := calc
      _ ≤ |(∑ w ∈ G, frozenWordWeight g m w * y w) - μ| +
          |∑ w ∈ G, frozenWordWeight g m w * y w| := by
        rw [abs_sub_comm]
        simpa only [sub_zero] using abs_sub_le μ (∑ w ∈ G, frozenWordWeight g m w * y w) 0
      _ ≤ R 1 * Real.exp (-4 * L) + C * L := add_le_add hRef₁ hval
      _ ≤ R 1 * L + C * L := add_le_add (mul_le_mul_of_nonneg_left
        ((Real.exp_le_one_iff.mpr (by linarith only [hL])).trans hL₁) (hR 1)) le_rfl
      _ = _ := by unfold Cμ; ring
    let Δ := 2 * ε * |scaledRow M r 1|
    let b₁ := projectionTailBudget g m (scaledRow M r) 1 (M ^ 4) (11 * Real.exp (-4 * L))
    let b₂ := projectionTailBudget g m (scaledRow M r) 2 (M ^ 4) (11 * Real.exp (-4 * L))
    let E₁ := ε * (C * L) + Δ + b₁ + R 1 * Real.exp (-4 * L)
    let E₂ := ε * (C * L) ^ 2 + Δ * (2 * (C * L) + Δ) + b₂ + R 2 * Real.exp (-4 * L)
    have hΔ₀ : 0 ≤ Δ := by unfold Δ; positivity
    have hΔ : Δ ≤ 2 * ε := by
      have h := hrow 1
      simp only [Δ, scaledRow, one_ne_zero, ite_false]
      exact mul_le_of_le_one_right (by positivity) h
    have hΔ₁ : Δ ≤ 1 := hΔ.trans (by linarith only [hε])
    have hb₁ : b₁ ≤ 39 * Real.exp (-2 * L) := by
      have h := scaledProjectionTailBudget_le g hm r zero_le_one hrow hM₄ hlog hLM hs.le hcardWord (k := 1) (by decide)
      norm_num [b₁] at h ⊢
      exact h
    have hb₂ : b₂ ≤ 243 * Real.exp (-2 * L) := by
      have h := scaledProjectionTailBudget_le g hm r zero_le_one hrow hM₄ hlog hLM hs.le hcardWord (k := 2) (by decide)
      norm_num [b₂] at h ⊢
      exact h
    have hE₁₀ : 0 ≤ E₁ := by
      unfold E₁ b₁ projectionTailBudget debitBound
      positivity
    have hE₁ : E₁ ≤ H₁ * (L * δ) := calc
      _ ≤ (A * C) * (L * δ) + (2 * A) * (L * δ) + 39 * (L * δ) + R 1 * (L * δ) := by
        refine add_le_add (add_le_add (add_le_add (le_of_eq (by unfold ε; ring)) ?_) ?_) ?_
        · exact hΔ.trans ((le_of_eq (by unfold ε; ring)).trans
            (mul_le_mul_of_nonneg_left hδL (by positivity)))
        · exact hb₁.trans (mul_le_mul_of_nonneg_left (heδ.trans hδL) (by norm_num))
        · exact mul_le_mul_of_nonneg_left (he₄₂.trans (heδ.trans hδL)) (hR 1)
      _ = _ := by unfold H₁; ring
    have hE₂ : E₂ ≤ H₂ * (L ^ 2 * δ) := calc
      _ ≤ (A * C ^ 2) * (L ^ 2 * δ) + (4 * A * C + 2 * A) * (L ^ 2 * δ) +
          243 * (L ^ 2 * δ) + R 2 * (L ^ 2 * δ) := by
        refine add_le_add (add_le_add (add_le_add (le_of_eq (by unfold ε; ring)) ?_) ?_) ?_
        · calc
            _ ≤ (2 * ε) * (2 * (C * L) + 1) :=
              mul_le_mul hΔ (add_le_add le_rfl hΔ₁) (by positivity) (by positivity)
            _ = (4 * A * C) * (L * δ) + (2 * A) * δ := by unfold ε; ring
            _ ≤ (4 * A * C) * (L ^ 2 * δ) + (2 * A) * (L ^ 2 * δ) :=
              add_le_add (mul_le_mul_of_nonneg_left hδLL (by positivity))
                (mul_le_mul_of_nonneg_left (hδL.trans hδLL) (by positivity))
            _ = _ := by ring
        · exact hb₂.trans (mul_le_mul_of_nonneg_left (heδ.trans (hδL.trans hδLL)) (by norm_num))
        · exact mul_le_mul_of_nonneg_left (he₄₂.trans (heδ.trans (hδL.trans hδLL))) (hR 2)
      _ = _ := by unfold H₂; ring
    have hE₁' : E₁ ≤ H₁ * L := hE₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hL.le hδ₁) hH₁)
    change _ ≤ E₂ + E₁ * (2 * |μ| + E₁) at hmostly
    refine hmostly.trans ?_
    calc
      _ ≤ H₂ * (L ^ 2 * δ) + (H₁ * (L * δ)) * (2 * (Cμ * L) + H₁ * L) :=
        add_le_add hE₂ (mul_le_mul hE₁
          (add_le_add (mul_le_mul_of_nonneg_left hμ (by norm_num)) hE₁') (by positivity) (by positivity))
      _ = _ := by unfold Cvar δ; ring
  have he : 0 ≤ Cvar * (L ^ 4 / M ^ 2) := by positivity
  have h := covariance_entries_le_of_three_projections g m he (fun r hr' => hproj r (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl | rfl
    · intro i; simp [axisRow]; split <;> norm_num
    · intro i; simp [axisRow]; split <;> norm_num
    · intro i; norm_num)) i j
  exact h.trans_eq (by ring)

/-- The same fitted original cut has integrated covariance error of order
`length₂² / M` and deterministic squared variance charge of order
`length₂ / M²`, with uniform constants on the specified compact stage. -/
theorem eventually_covariance_and_squareVariance_flight (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax)
    (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K)
    (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap) :
    ∃ M₀ C S : ℝ, 0 ≤ C ∧ 0 ≤ S ∧ ∀ (W : Cut F), M₀ ≤ W.setting.2.1 →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      W.covariance = mainCovariance W.mesh F →
      integratedVarianceError W.domain W.gates W.row W.steps W.initial W.varianceStep ≤
        C * MainMassAsymptotic.noise W.setting.2.1 ∧
      ∑ j ∈ Finset.range W.steps, (W.varianceStep j) ^ 2 ≤ S * physicalStep W.setting := by
  obtain ⟨Mlocal, Alocal, hAlocal, hlocal⟩ := eventually_mainCovarianceError F modes ρ rmax a H x K
    hρ hr ha haH hx hx2 hK
  obtain ⟨Mflight, Aflight, hAflight, hflight⟩ := eventually_integratedVarianceError_of_local F modes
    ρ rmax a H x K Y E margin Dcap hρ hr ha haH hx hK hY hE hmargin hDcap
  obtain ⟨S, hS, hsquare⟩ := squareVarianceSteps_flight_uniform F modes ρ rmax a H x K Y E margin Dcap
    hρ hr ha haH hx hK hY.le hmargin hDcap
  refine ⟨max Mlocal Mflight, Aflight * (Alocal + 1), S, by positivity, hS, ?_⟩
  intro W hW fit hcov
  let M := W.setting.2.1
  let L := length₂ W.setting
  have hM : 0 < M := by
    change 0 < W.setting.2.1
    rw [← fit.radius_eq]
    exact W.radius_pos
  have hmain : main W.mesh W.initial := by
    obtain ⟨lo, flight, _, hlo, _, _⟩ := fit.fitted
    refine ⟨(le_div_iff₀ hM).mp ?_, fit.entry_upper⟩
    exact (le_add_of_nonneg_right hmargin.le).trans (hlo.trans flight.ordered)
  have hl {l : ℕ} (hm : main W.mesh l) := hlocal ((le_max_left _ _).trans hW) W.mesh
    fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper fit.main_lower fit.modes_subset fit.mode_count
    W.gates hm
  obtain ⟨_, hL, hLM, _⟩ := hl hmain
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨(hflight W ((le_max_right _ _).trans hW) fit hcov _ (by positivity)
    (fun l hm => (hl hm).2.2.2)).trans ?_, hsquare W hL fit hcov⟩
  have hlm : L / M ≤ 1 := (div_le_one hM).mpr hLM
  have hln : 0 ≤ L ^ 2 / M := by positivity
  have he : (Alocal * (L ^ 4 / M ^ 2)) / L ≤ Alocal * (L ^ 2 / M) := calc
    _ = Alocal * ((L ^ 2 / M) * (L / M)) := by field_simp [hM.ne', hL₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hln hlm) hAlocal
  change Aflight * ((Alocal * (L ^ 4 / M ^ 2)) / L + L ^ 2 / M) ≤
    Aflight * (Alocal + 1) * (L ^ 2 / M)
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hAflight

end QG.Scalar.Microscopic.PhysicalScoreCovariance
