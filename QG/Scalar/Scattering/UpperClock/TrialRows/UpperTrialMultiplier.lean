import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.AnnularFrames.CellAnnularDyadic
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellSum

/-! The ordered upper soft-shell multiplier on the realized Cartesian Fock space. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.CellRegion Canonical.RadialDelay

open private window_perm carrier_perm weightedEnergy_perm vectorV_perm realizedSectors
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private theta_measurable weightedEnergy_measurable vectorV_measurable
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private delayEnergy_perm from QG.Scalar.Scattering.Delay.DelayPieceProjection

private def softLambda (a u : ℝ) : ℝ := Real.smoothTransition (8 * u / a - 1)

private def softGamma (d : ℝ) : ℝ := Real.smoothTransition (d / 2 - 1)

private def softAngle (d : ℝ) : ℝ := (Real.pi / 2) * Real.smoothTransition (2 * d - 1/2)

private def softAverageWeight (j : ℕ) (ω : ℝ) : ℝ :=
  if ω ≤ 0 then 0 else Real.smoothTransition (4 * (Real.log ω / Real.log j) + 2)

private def softDenominator (a v : ℝ) : ℝ :=
  v + (a/16) * (1 - Real.smoothTransition (16 * v / a - 1))

private theorem softDenominator_spec {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    max v (a/32) ≤ softDenominator a v ∧ (a/8 ≤ v → softDenominator a v = v) := by
  have h0 := Real.smoothTransition.le_one (16 * v / a - 1)
  constructor
  · apply max_le
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h0))
    by_cases h : v ≤ a/16
    · have he : 16 * v / a - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ ha, one_mul]
        linarith
      rw [softDenominator, Real.smoothTransition.zero_of_nonpos he, sub_zero, mul_one]
      linarith
    · have he : v ≤ softDenominator a v := le_add_of_nonneg_right
        (mul_nonneg (by positivity) (sub_nonneg.mpr h0))
      exact (by linarith : a/32 ≤ v).trans he
  · intro h
    have he : 1 ≤ 16 * v / a - 1 := by
      have hh : 2 ≤ 16 * v / a := (le_div_iff₀ ha).2 (by linarith)
      linarith
    rw [softDenominator, Real.smoothTransition.one_of_one_le he, sub_self, mul_zero, add_zero]

private theorem softAverageWeight_measurable (j : ℕ) : Measurable (softAverageWeight j) := by
  unfold softAverageWeight
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    ((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      (((Real.measurable_log.div_const _).const_mul _).add_const _))

private def softAverage (c : Constants) (F : Profiles) (j : ℕ) (a r : ℝ)
    {n : ℕ} (k : Shell n) : ℝ :=
  weightedEnergy c r (fun ω => theta F j ω ^ 2 * softAverageWeight j ω) k /
    softDenominator a (V c F j r k)

private theorem dyadRegion_measurable {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (a start : ℝ) (i n : ℕ) :
    MeasurableSet {k : Shell n | dyadRegion c d.windows F a start i k} := by
  let r := scale i
  let j := d.windows.stage r
  have hU : Measurable (U c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r (((F.lambdaSmooth j 0).continuous.measurable).pow_const 2) n
  have hV : Measurable (V c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r ((theta_measurable F j).pow_const 2) n
  have hD : Measurable (D c F j r : Shell n → ℝ) :=
    (hV.pow_const 2).sub ((vectorV_measurable c F j n r).norm.pow_const 2)
  exact (windowSet_measurable d n).compl.inter
    ((carrier_measurable c d.windows start n).compl.inter ((MeasurableSet.const _).inter
      ((measurableSet_Icc.preimage ((energy_measurable c n).div_const r)).inter
        ((measurableSet_le measurable_const hU).inter (measurableSet_le measurable_const hD)))))

/-- The two-sided soft multiplier uses the literal canonical dyad region,
including both fast-window and carrier exclusions. -/
def trialSoftMultiplierWeight (c : Constants) (W : Windows) (F : Profiles)
    (a start : ℝ) (i : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  let r := scale i
  let j := W.stage r
  let e := energy c k / r
  if dyadRegion c W F a start i k then
    (AnnularFrame.chi (e/a) / e) * softLambda a (U c F j r k) *
      softGamma (D c F j r k / F.epsilon j) * Real.sin (softAngle (softAverage c F j a r k))
  else 0

private theorem trialSoftMultiplierWeight_measurable {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ) (i n : ℕ) :
    Measurable (trialSoftMultiplierWeight c d.windows F a start i : Shell n → ℝ) := by
  let r := scale i
  let j := d.windows.stage r
  have hU : Measurable (U c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r (((F.lambdaSmooth j 0).continuous.measurable).pow_const 2) n
  have hV : Measurable (V c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r ((theta_measurable F j).pow_const 2) n
  have hD : Measurable (D c F j r : Shell n → ℝ) :=
    (hV.pow_const 2).sub ((vectorV_measurable c F j n r).norm.pow_const 2)
  have hA : Measurable (softAverage c F j a r : Shell n → ℝ) := by
    unfold softAverage
    apply (weightedEnergy_measurable c r
      (((theta_measurable F j).pow_const 2).mul (softAverageWeight_measurable j)) n).div
    exact hV.add ((((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      (((hV.const_mul 16).div_const a).sub_const 1)).const_sub 1).const_mul (a/16))
  have hL : Measurable (softLambda a ∘ U c F j r : Shell n → ℝ) :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp (((hU.const_mul 8).div_const a).sub_const 1)
  have hG : Measurable (fun k : Shell n => softGamma (D c F j r k / F.epsilon j)) :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp (((hD.div_const _).div_const 2).sub_const 1)
  have hθ : Measurable (softAngle ∘ softAverage c F j a r : Shell n → ℝ) :=
    ((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      ((hA.const_mul 2).sub_const (1/2))).const_mul (Real.pi/2)
  have he := (energy_measurable c n).div_const r
  apply Measurable.ite (dyadRegion_measurable d F a start i n) _ measurable_const
  exact ((((AnnularFrame.chi_smooth 0).continuous.measurable.comp
    (he.div_const a)).div he).mul hL |>.mul hG).mul (Real.measurable_sin.comp hθ)

private theorem trialSoftMultiplierWeight_perm (c : Constants) (W : Windows) (F : Profiles)
    (a start : ℝ) (i : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    trialSoftMultiplierWeight c W F a start i (k ∘ σ) =
      trialSoftMultiplierWeight c W F a start i k := by
  simp only [trialSoftMultiplierWeight, dyadRegion, window_perm, carrier_perm, delayEnergy_perm,
    U, D, V, softAverage, weightedEnergy_perm, vectorV_perm]
  split_ifs with h <;> simp_all

/-- Uniform multiplier bound on every occupation, including unbounded
numbers of inactive spectators. -/
theorem abs_trialSoftMultiplierWeight_le (c : Constants) (W : Windows) (F : Profiles)
    {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) {n : ℕ} (k : Shell n) :
    |trialSoftMultiplierWeight c W F a start i k| ≤ 2/a := by
  unfold trialSoftMultiplierWeight
  split_ifs with h
  · have hlo := h.2.2.2.1.1
    let e := energy c k / scale i
    change a/2 ≤ e at hlo
    have he : 0 < e := (by positivity : 0 < a/2).trans_le hlo
    have hf : |AnnularFrame.chi (e/a) / e| ≤ 2/a := by
      rw [abs_div, abs_of_pos he]
      refine (div_le_div_of_nonneg_right (AnnularFrame.chi_abs_le_one _) he.le).trans ?_
      exact (div_le_div_iff₀ he ha).2 (by linarith)
    have hS (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
    have hm {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) : u*v ≤ u := mul_le_of_le_one_right hu hv
    simp only [abs_mul]
    refine (hm (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (Real.abs_sin_le_one _)).trans ?_
    exact (hm (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS _)).trans
      ((hm (abs_nonneg _) (hS _)).trans hf)
  · rw [abs_zero]
    positivity

private def trialSoftObservable {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (a start : ℝ) (i : ℕ) : Boson.ShellObservable ℝ :=
  ⟨fun _ => trialSoftMultiplierWeight c d.windows F a start i,
    trialSoftMultiplierWeight_measurable d F a start i,
    fun _ => trialSoftMultiplierWeight_perm c d.windows F a start i⟩

private def trialSoftSymbol (B t : ℝ) : ℂ := (max (-B) (min t B) : ℝ)

private theorem trialSoftSymbol_bound {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    ‖trialSoftSymbol B t‖ ≤ B := by
  rw [trialSoftSymbol, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem trialSoftSymbol_borel {B : ℝ} (hB : 0 ≤ B) : IsBoundedBorel (trialSoftSymbol B) :=
  ⟨Complex.continuous_ofReal.measurable.comp (measurable_const.max (measurable_id.min measurable_const)),
    B, trialSoftSymbol_bound hB⟩

/-- The multiplier in `sp:I:qu:active`, realized by its spectral calculus. -/
def trialSoftMultiplier {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ) : Op x.H :=
  ((trialSoftObservable d F a start i).spectral (realizedSectors x)).bounded (trialSoftSymbol (2/a))

theorem trialSoftMultiplier_wave {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ) (i n : ℕ) (v : x.H.E) :
    x.F.wave n (trialSoftMultiplier x d F a start i v) =ᵐ[volume] fun k =>
      (trialSoftMultiplierWeight c d.windows F a start i k : ℂ) • x.F.wave n v k := by
  filter_upwards [(trialSoftObservable d F a start i).spectral_bounded (realizedSectors x)
    (trialSoftSymbol_borel (by positivity : 0 ≤ 2/a)) n v] with k hk
  change x.F.wave n (trialSoftMultiplier x d F a start i v) k = _ at hk
  rw [hk]
  have h := abs_le.mp (abs_trialSoftMultiplierWeight_le c d.windows F ha start i k)
  simp only [trialSoftObservable, trialSoftSymbol, min_eq_left h.2, max_eq_right h.1]
  rfl

theorem trialSoftMultiplier_bound {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) :
    ‖trialSoftMultiplier x d F a start i‖ ≤ 2/a :=
  boundedNorm _ (trialSoftSymbol_borel (by positivity)) (by positivity) (trialSoftSymbol_bound (by positivity))

theorem trialSoftMultiplier_selfAdjoint {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) :
    IsSelfAdjoint (trialSoftMultiplier x d F a start i) := by
  change (trialSoftMultiplier x d F a start i).adjoint = _
  rw [trialSoftMultiplier, boundedAdj _ (trialSoftSymbol_borel (by positivity))]
  congr 1
  funext t
  exact Complex.conj_ofReal _

theorem trialSoftMultiplier_free {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) (t : ℝ) :
    Commute (trialSoftMultiplier x d F a start i) (x.F.free t : Op x.H) := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  filter_upwards [trialSoftMultiplier_wave x d F ha start i n (x.F.free t v),
    trialSoftMultiplier_wave x d F ha start i n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (trialSoftMultiplier x d F a start i v)]
    with k h₁ h₂ h₃ h₄
  simp only [mul_apply_eq_comp]
  rw [h₁]
  change _ • x.F.wave n (x.F.energy.bounded (forward c.hbar t) v) k =
    x.F.wave n (x.F.energy.bounded (forward c.hbar t) (trialSoftMultiplier x d F a start i v)) k
  rw [h₄, h₃, h₂, smul_comm]

end QG.Scalar.Scattering
