import QG.Scalar.Geometry.CalibrationNative.CorrectedGraphRepresentation
import QG.Scalar.Integration.Calibration.RegisteredReceiverCubeAperture
import QG.Scalar.Geometry.Normalization.CalibrationSignedWaitInputs

/-! Graphs of the physical free energy through the rounded spectral contractions. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Integration
open private joint_support lift_free_graph lift_rounded_graph shell_rounded_nonneg
  from QG.Scalar.Integration.Calibration.RegisteredReceiverCubeAperture
open private graph_commutes_of_events from QG.Scalar.Integration.Calibration.RegisteredGuardedSixthGraphs
open private freeEnergy_comparison from QG.Scalar.Fields.Transfers.FittedCore
open private columns_of_bound from QG.Scalar.Geometry.Normalization.CalibrationSignedWaitInputs

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {S : Sectors x.H} {b : Guard.Cut x s J} {P G : Op x.H}

private theorem freeRounded_bounds (S : Sectors x.H) (v : x.H.E) :
    ∀ᵐ t ∂((receiverFreeRoundedObservable c).spectral S).law v,
      0 ≤ c.mass * t.2 ∧ c.mass * t.2 ≤ t.1 ∧ t.1 ≤ 2 * (c.mass * t.2) := by
  apply joint_support S v (B := {t | 0 ≤ c.mass * t.2 ∧
    c.mass * t.2 ≤ t.1 ∧ t.1 ≤ 2 * (c.mass * t.2)})
  · have hm : Measurable (fun t : ℝ × ℝ => c.mass * t.2) :=
      measurable_const.mul measurable_snd
    exact (measurableSet_le measurable_const hm).inter
      ((measurableSet_le hm measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.mul hm)))
  intro n
  refine .of_forall fun k hk => (hk ?_).elim
  change 0 ≤ c.mass * Guard.A c k ∧ c.mass * Guard.A c k ≤ (freeTotal c.hbar k).1 ∧
    (freeTotal c.hbar k).1 ≤ 2 * (c.mass * Guard.A c k)
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have he : (freeTotal c.hbar k).1 = c.mass * sumEnergy c k id := by
    rw [mul_comm]
    exact (div_eq_iff hm.ne').mp (freeTotal_div_mass c k)
  rw [he]
  obtain ⟨hlo, hhi⟩ := freeEnergy_comparison c k
  refine ⟨mul_nonneg hm.le (shell_rounded_nonneg c k), mul_le_mul_of_nonneg_left hlo hm.le, ?_⟩
  rw [← mul_left_comm]
  exact mul_le_mul_of_nonneg_left hhi hm.le

private theorem unlift_free_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : ℝ → ℂ} (hf : Measurable f) {v w : x.H.E}
    (hw : Graph (((receiverFreeRoundedObservable c).spectral S).mult (fun z => f z.1)) v w) :
    Graph (x.F.energy.mult f) v w := by
  rw [hF]
  exact (S.energy_graph hf v w).mpr
    ((receiverFreeRoundedObservable c).spectral_graph S
      (hf.comp measurable_fst) v w |>.mp hw)

private theorem unlift_rounded_graph (hGuard : GuardInput S b P G)
    {f : ℝ → ℂ} (hf : Measurable f) {v w : x.H.E}
    (hw : Graph (((receiverFreeRoundedObservable c).spectral S).mult (fun z => f z.2)) v w) :
    Graph (b.a.mult f) v w := by
  rw [hGuard.rounded]
  exact ((roundedObservable c).spectral_graph S hf v w).mpr
    ((receiverFreeRoundedObservable c).spectral_graph S
      (hf.comp measurable_snd) v w |>.mp hw)

/-- Rounded-event commutation propagates the shifted free power graph through
any bounded operator, with the factor from the global free/rounded comparison. -/
theorem shiftedFreePower_graph_of_roundedEvents (hF : x.F = S.fock c.hbar)
    (hGuard : GuardInput S b P G) (D : Op x.H)
    (hD : ∀ A, MeasurableSet A → Commute D (b.a.P A))
    (m : ℕ) {v w : x.H.E} (hw : Graph (x.F.energy.power m) v w) :
    ∃ u, Graph (x.F.energy.power m) (D v) u ∧ ‖u‖ ≤ 2 ^ m * (‖D‖ * ‖w‖) := by
  let A := (receiverFreeRoundedObservable c).spectral S
  let f := powerSymbol (m : ℝ)
  let g (e : ℝ) := f (c.mass * e)
  have hf : Measurable f := powerMeas m
  have hg : Measurable g := hf.comp (measurable_const.mul measurable_id)
  have hf' : Measurable (fun t : ℝ × ℝ => f t.1) := hf.comp measurable_fst
  have hg' : Measurable (fun t : ℝ × ℝ => g t.2) := hg.comp measurable_snd
  have hNorm {e : ℝ} (he : 0 ≤ e) : ‖f e‖ = (1 + e) ^ m := by
    dsimp only [f, powerSymbol]
    rw [Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hwJ : Graph (A.mult (fun t => f t.1)) v w := lift_free_graph S hF hf hw
  obtain ⟨r, hr, hrN⟩ := graphOfDomination hg' hf' hwJ zero_le_one (by
    filter_upwards [freeRounded_bounds S v] with t ht
    change ‖f (c.mass * t.2)‖ ≤ 1 * ‖f t.1‖
    rw [hNorm ht.1, hNorm (ht.1.trans ht.2.1), one_mul]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one ht.1) (add_le_add le_rfl ht.2.1) _)
  have hrD := graph_commutes_of_events b.a D hD hg (unlift_rounded_graph hGuard hg hr)
  have hrDJ : Graph (A.mult (fun t => g t.2)) (D v) (D r) := lift_rounded_graph hGuard hg hrD
  obtain ⟨u, hu, huN⟩ := graphOfDomination hf' hg' hrDJ (by positivity : 0 ≤ (2 : ℝ) ^ m) (by
    filter_upwards [freeRounded_bounds S (D v)] with t ht
    change ‖f t.1‖ ≤ 2 ^ m * ‖f (c.mass * t.2)‖
    rw [hNorm (ht.1.trans ht.2.1), hNorm ht.1, ← mul_pow]
    exact pow_le_pow_left₀ (by have := ht.1.trans ht.2.1; positivity) (by linarith [ht.2.2]) _)
  refine ⟨u, unlift_free_graph S hF hf hu, huN.trans ?_⟩
  gcongr
  exact (D.le_opNorm r).trans (mul_le_mul_of_nonneg_left (by simpa using hrN) (norm_nonneg _))

private theorem rawFreeGraph_of_shiftedSquare {v w : x.H.E}
    (hw : Graph (x.F.energy.power 2) v w) :
    ∃ u, Graph x.F.energy.operator v u ∧ ‖u‖ ≤ ‖w‖ := by
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨u, hu, huN⟩ := graphOfDomination freqMeas (powerMeas 2) hw zero_le_one (by
    filter_upwards [positiveAE hE v] with e he
    simp only [freq, powerSymbol, Real.rpow_two, Complex.norm_real, Real.norm_of_nonneg he,
      Real.norm_of_nonneg (sq_nonneg _), one_mul]
    nlinarith)
  exact ⟨u, hu, by simpa only [one_mul] using huN⟩

/-- The two maximal free-energy graphs consumed by the projected corrected
compression, with a common bound from the input shifted square. -/
theorem correctedCompression_preparation_graphs (d : Canonical.BH.Compression x J s)
    (hF : x.F = S.fock c.hbar) (hGuard : GuardInput S d.guard d.P d.G)
    {v w : x.H.E} (hw : Graph (x.F.energy.power 2) v w) :
    ∃ p z, Graph x.F.energy.operator (d.P v) p ∧
      Graph (x.F.energy.power 2) (correctedGuardedInput d v) z ∧
      ‖p‖ ≤ 4 * ‖w‖ ∧ ‖z‖ ≤ 4 * ‖w‖ := by
  obtain ⟨r, hr, hrN⟩ := shiftedFreePower_graph_of_roundedEvents hF hGuard d.P
    (fun A hA => (hGuard.events A hA).1) 2 hw
  obtain ⟨p, hp, hpN⟩ := rawFreeGraph_of_shiftedSquare hr
  obtain ⟨z, hz, hzN⟩ := shiftedFreePower_graph_of_roundedEvents hF hGuard (correctedGuardedInput d)
    (fun A hA => (hGuard.events A hA).2) 2 hw
  have hT : ‖correctedGuardedInput d‖ ≤ 1 := hGuard.normInput
  have hPrice {D : Op x.H} (hD : ‖D‖ ≤ 1) :
      (2 : ℝ) ^ 2 * (‖D‖ * ‖w‖) ≤ 4 * ‖w‖ := by
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hD (norm_nonneg w)).trans_eq (one_mul _))
      (by norm_num)
  exact ⟨p, z, hp, hz, hpN.trans (hrN.trans (hPrice hGuard.normP)), hzN.trans (hPrice hT)⟩

/-- The original moved columns carry the two graph values in the same
square-summed norm as the supplied shifted square. -/
theorem correctedCompression_preparation_columns (d : Canonical.BH.Compression x J s)
    (hF : x.F = S.fock c.hbar) (hGuard : GuardInput S d.guard d.P d.G)
    {v : ℕ → x.H.E} {w : Idle x.H ℕ}
    (hw : ∀ j, Graph (x.F.energy.power 2) (v j) (w j)) :
    ∃ p z : Idle x.H ℕ,
      (∀ j, Graph x.F.energy.operator (d.P (v j)) (p j)) ∧
      (∀ j, Graph (x.F.energy.power 2) (correctedGuardedInput d (v j)) (z j)) ∧
      ‖p‖ ≤ 4 * ‖w‖ ∧ ‖z‖ ≤ 4 * ‖w‖ := by
  choose p z hp hz hpN hzN using fun j => correctedCompression_preparation_graphs d hF hGuard (hw j)
  obtain ⟨p', hp', hp'N⟩ := columns_of_bound p w (by norm_num : (0 : ℝ) ≤ 4) hpN
  obtain ⟨z', hz', hz'N⟩ := columns_of_bound z w (by norm_num : (0 : ℝ) ≤ 4) hzN
  exact ⟨p', z', fun j => hp' j ▸ hp j, fun j => hz' j ▸ hz j, hp'N, hz'N⟩

end QG.Scalar.Geometry
