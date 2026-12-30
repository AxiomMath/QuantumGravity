import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingWave
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Operators.Frequency
import QG.Spectral.PowerLimits

/-! Ordinary graph bounds persist when the infrared cutoff on the displacement
label is removed. The polynomial estimate uses only energy-weighted norms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private outgoing_energy_weight_amplitude from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingWave
open private outgoing_line_norm from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingCentre
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

private def returnLabelCut (n : ℕ) : Set Space3 :=
  {k | ‖k‖ ^ (-3 / 4 : ℝ) ≤ (n : ℝ)}

private theorem returnLabelCut_measurable (n : ℕ) : MeasurableSet (returnLabelCut n) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem weightAmp_indicator (w : Space3 → ℝ) (A : Set Space3) (g : Amp) :
    weightAmp w (A.indicator g) = A.indicator (weightAmp w g) := by
  funext k
  by_cases hk : k ∈ A <;> simp [weightAmp, hk]

private theorem smul_amp_indicator (A : Set Space3) (g : Amp) (a : ℂ) :
    a • A.indicator g = A.indicator (a • g) := by
  funext k
  by_cases hk : k ∈ A <;> simp [hk]

private theorem amp_indicator_norm_le {g : Amp} (hg : Amplitude g)
    {A : Set Space3} (hA : MeasurableSet A) :
    normAmp (A.indicator g) ≤ normAmp g := by
  apply normAmp_le_of_component_le (amplitude_indicator hg hA) hg
  intro k i
  by_cases hk : k ∈ A <;> simp [hk]

private theorem returnLabelCut_weighted {h : ℝ} (hh : 0 < h) {g : Amp}
    (hg : Amplitude g) (hgω : Amplitude (weightAmp (fun k => h * ‖k‖) g)) (n : ℕ) :
    Amplitude (weightAmp (labelWeight 1) ((returnLabelCut n).indicator g)) := by
  let G := weightAmp (fun k => 1 + ‖k‖) g
  have hG : Amplitude G := by
    have hEq : G = g + ((h⁻¹ : ℝ) : ℂ) • weightAmp (fun k => h * ‖k‖) g := by
      funext k i
      simp only [G, weightAmp, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, add_mul, one_mul]
      have hCancel : ((h⁻¹ : ℝ) : ℂ) * ((h * ‖k‖ : ℝ) : ℂ) = (‖k‖ : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
      rw [← mul_assoc (((h⁻¹ : ℝ) : ℂ)), ← Complex.ofReal_mul h ‖k‖, hCancel]
    rw [hEq]
    exact amplitude_add hg (amplitude_smul _ hgω)
  let w (k : Space3) := (returnLabelCut n).indicator (fun u => 1 + ‖u‖ ^ (-3 / 4 : ℝ)) k
  have hw : Measurable w := Measurable.indicator (by fun_prop) (returnLabelCut_measurable n)
  have hX : X 0 G := by
    have hEq : xWeight 0 G = G := by
      funext k
      change bracket k ^ (0 : ℕ) • G k = G k
      rw [pow_zero, one_smul]
    rwa [X, hEq]
  have hW (k : Space3) : |w k| ≤ (1 + (n : ℝ)) * bracket k ^ (0 : ℕ) := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ returnLabelCut n
    · have hFloor : ‖k‖ ^ (-3 / 4 : ℝ) ≤ (n : ℝ) := hk
      rw [show w k = 1 + ‖k‖ ^ (-3 / 4 : ℝ) from indicator_of_mem hk _,
        abs_of_nonneg (by positivity)]
      exact add_le_add_right hFloor 1
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  have hEq : weightAmp (labelWeight 1) ((returnLabelCut n).indicator g) =
      weightedAmp G w := by
    funext k i
    by_cases hk : k ∈ returnLabelCut n
    · simp only [G, w, weightAmp, weightedAmp, labelWeight, indicator_of_mem hk, pow_one,
        Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
      ring
    · simp [G, w, weightAmp, weightedAmp, hk]
  rw [hEq]
  exact (weighted_amplitude_of_X hX hw hW).1

private theorem returnLabelCut_tendsto {g : Amp} (hg : Amplitude g) :
    Tendsto (fun n => ampLp ((returnLabelCut n).indicator g)) atTop (𝓝 (ampLp g)) := by
  let error (n : ℕ) : Amp := (returnLabelCut n).indicator g - g
  let energy (z : Amp) (k : Space3) : ℂ := ∑ a, conj (z k a) * z k a
  have hError (n : ℕ) : Amplitude (error n) :=
    amplitude_sub (amplitude_indicator hg (returnLabelCut_measurable n)) hg
  have hIntegral : Tendsto (fun n => ∫ k, energy (error n) k) atTop (𝓝 (0 : ℂ)) := by
    have hBound : ∀ᶠ n : ℕ in atTop, ∀ᵐ k : Space3 ∂volume,
        ‖energy (error n) k‖ ≤ ‖energy g k‖ :=
      Eventually.of_forall fun n => Eventually.of_forall fun k => by
        by_cases hk : k ∈ returnLabelCut n <;> simp [energy, error, hk]
    have hPointwise : ∀ᵐ k : Space3 ∂volume,
        Tendsto (fun n => energy (error n) k) atTop (𝓝 (0 : ℂ)) := by
      refine ae_of_all _ fun k => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (‖k‖ ^ (-3 / 4 : ℝ))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hk : k ∈ returnLabelCut n := hN.trans (by exact_mod_cast hn)
      simp [energy, error, hk]
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun n k => energy (error n) k) (f := fun _ => 0) (fun k => ‖energy g k‖)
      (Eventually.of_forall fun n => (amplitude_integrable (hError n) (hError n)).aestronglyMeasurable)
      hBound (amplitude_integrable hg hg).norm hPointwise
  have hNorm : Tendsto (fun n => normAmp (error n)) atTop (𝓝 0) := by
    have hRe := Complex.continuous_re.continuousAt.tendsto.comp hIntegral
    have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hRe
    simpa [Function.comp_def, normAmp, pairAmp, energy] using hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine hNorm.congr' (Eventually.of_forall fun n => ?_)
  change normAmp (error n) = ‖ampLp ((returnLabelCut n).indicator g) - ampLp g‖
  rw [← ampLp_sub (amplitude_indicator hg (returnLabelCut_measurable n)) hg, ampLp_norm (hError n)]

/-- Removing the infrared cutoff leaves the same polynomial price in the
positive-frequency label norms and the product of the two unweighted norms. -/
theorem moving_displacement_power_polynomial_without_infrared {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (fun k => h * ‖k‖) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) g)) →
      ∀ B ≥ (0 : ℝ),
        (∀ j < m, Amplitude (weightAmp (labelWeight (j + 1))
          (Complex.I • weightAmp (fun k => h * ‖k‖) g)) ∧
          normAmp (weightAmp (labelWeight (j + 1))
            (Complex.I • weightAmp (fun k => h * ‖k‖) g)) ≤ B) →
        ∀ {v z : H.E}, Graph ((S.fock h).energy.power m) v z →
          (S.fock h).energy.graphBound m (S.displacement g v)
            ((3 + C * B + normAmp g * normAmp (weightAmp (fun k => h * ‖k‖) g)) ^ m * ‖z‖) := by
  obtain ⟨C, hC, hPrice⟩ := moving_displacement_power_polynomial S hh m
  refine ⟨C, hC, ?_⟩
  intro g hg hgω hgω₁ B hB hWeight v z hz
  let ω (k : Space3) := h * ‖k‖
  let E := (S.fock h).energy
  let gCut (n : ℕ) := (returnLabelCut n).indicator g
  let K := (3 + C * B + normAmp g * normAmp (weightAmp ω g)) ^ m * ‖z‖
  have hG (n : ℕ) : Amplitude (gCut n) := amplitude_indicator hg (returnLabelCut_measurable n)
  have hDisplacement : Tendsto (fun n => S.displacement (gCut n) v) atTop
      (𝓝 (S.displacement g v)) :=
    S.displacement_tendsto hG hg (returnLabelCut_tendsto hg) v
  refine powerLimitBound (A := fun _ => E) (fun _ => tendsto_const_nhds)
    (Nat.cast_nonneg m) hDisplacement (Eventually.of_forall fun n => ?_).frequently
  have hMeasure := returnLabelCut_measurable n
  have hGω : Amplitude (weightAmp ω (gCut n)) := by
    simpa only [gCut, weightAmp_indicator] using amplitude_indicator hgω hMeasure
  have hGω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) (gCut n))) := by
    simpa only [gCut, weightAmp_indicator] using amplitude_indicator hgω₁ hMeasure
  have hWF (j : ℕ) (hj : j < m) :
      Amplitude (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω (gCut n))) ∧
      normAmp (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω (gCut n))) ≤ B := by
    simp only [gCut, weightAmp_indicator, smul_amp_indicator]
    exact ⟨amplitude_indicator (hWeight j hj).1 hMeasure,
      (amp_indicator_norm_le (hWeight j hj).1 hMeasure).trans (hWeight j hj).2⟩
  obtain ⟨y, hy, hY⟩ := hPrice (hG n) (returnLabelCut_weighted hh hg hgω n)
    hGω hGω₁ B hB hWF hz
  have hMean : |(pairAmp (gCut n) (weightAmp ω (gCut n))).re| ≤
      normAmp g * normAmp (weightAmp ω g) := by
    apply (Complex.abs_re_le_norm _).trans ((pair_bound (hG n) hGω).trans ?_)
    rw [show weightAmp ω (gCut n) = (returnLabelCut n).indicator (weightAmp ω g) from
      weightAmp_indicator ω _ _]
    exact mul_le_mul (amp_indicator_norm_le hg hMeasure) (amp_indicator_norm_le hgω hMeasure)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨y, hy, hY.trans ?_⟩
  change _ ≤ K
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by gcongr) _) (norm_nonneg _)

variable {c : Constants} {x : Realized c}

/-- The ordinary comparison for a canonical return wave is bounded on each
integer energy graph at bounded counts. The return wave supplies every required label. -/
theorem rareReturn_outgoing_ordinary_integer_of_returnWave
    {e : Canonical.Background x} (d : History) {r : Amp}
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hr : Canonical.ReturnWave e d r) :
    ∀ p : ℕ, ∃ C ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power p) v z → x.F.energy.graphBound p
        (rareReturnOutgoingOrdinary x d r L b n v) (C * ‖z‖) := by
  let ω (k : Space3) := c.hbar * ‖k‖
  have hωMeas : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hω (k : Space3) : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hEnergy : Amplitude (weightAmp ω r) := by
    refine outgoing_energy_weight_amplitude c hr.1 hr.2.1 0 hωMeas fun k => ?_
    rw [abs_of_nonneg (hω k)]
    apply le_mul_of_one_le_right (hω k)
    simp only [labelWeight, pow_zero, one_mul, le_add_iff_nonneg_right]
    positivity
  have hEnergyLabel (m : ℕ) : Amplitude (weightAmp ω (weightAmp (labelWeight m) r)) := by
    have hEq : weightAmp ω (weightAmp (labelWeight m) r) =
        weightAmp (fun k => ω k * labelWeight m k) r := by
      funext k
      simp only [weightAmp, Complex.ofReal_mul, mul_smul]
    rw [hEq]
    refine outgoing_energy_weight_amplitude c hr.1 hr.2.1 m
      (hωMeas.mul (LabelBounds.measurable_labelWeight m)) fun k => ?_
    rw [abs_of_nonneg (mul_nonneg (hω k) (by unfold labelWeight; positivity))]
  let f (j : ℕ) := weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω r)
  have hf (j : ℕ) : Amplitude (f j) := by
    have hEq : f j = Complex.I • weightAmp ω (weightAmp (labelWeight (j + 1)) r) := by
      funext k i
      simp only [f, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hEq]
    exact amplitude_smul _ (hEnergyLabel (j + 1))
  intro p
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, hC, hPropagate⟩ := moving_displacement_power_polynomial_without_infrared S c.quantum p
  let A := max B 0
  let M := A * ∑ j ∈ Finset.range p, normAmp (f j)
  let Z := (A * normAmp r) * (A * normAmp (weightAmp ω r))
  have hA : 0 ≤ A := le_max_right _ _
  have hM : 0 ≤ M := mul_nonneg hA (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hZ : 0 ≤ Z :=
    mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) (mul_nonneg hA (Real.sqrt_nonneg _))
  refine ⟨(3 + C * M + Z) ^ p, one_le_pow₀ (by nlinarith), ?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop 0)] with n hn
  intro v z hz
  let s := countScale L b n
  let g := s • r
  have hsA : |s| ≤ A := by
    have hs : 0 ≤ s := mul_nonneg hn (sq_nonneg _)
    rw [abs_of_nonneg hs]
    exact (hB n).trans (le_max_left _ _)
  have hg : Amplitude g := line_valid hr.1 _
  have hgω : Amplitude (weightAmp ω g) := by
    change Amplitude (weightAmp ω (s • r))
    rw [weightAmp_real_smul]
    exact line_valid hEnergy _
  have hgω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    change Amplitude (weightAmp ω (weightAmp (labelWeight 1) (s • r)))
    rw [weightAmp_real_smul, weightAmp_real_smul]
    exact line_valid (hEnergyLabel 1) _
  have hWeights (j : ℕ) (hj : j < p) :
      Amplitude (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω g)) ∧
      normAmp (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω g)) ≤ M := by
    rw [show g = s • r from rfl, weightAmp_real_smul, smul_comm Complex.I s, weightAmp_real_smul]
    change Amplitude (s • f j) ∧ normAmp (s • f j) ≤ M
    refine ⟨line_valid (hf j) _, ?_⟩
    rw [outgoing_line_norm (hf j)]
    exact mul_le_mul hsA (Finset.single_le_sum (f := fun j => normAmp (f j))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr hj)) (Real.sqrt_nonneg _) hA
  have hProduct : normAmp g * normAmp (weightAmp ω g) ≤ Z := by
    rw [show g = s • r from rfl, weightAmp_real_smul, outgoing_line_norm hr.1,
      outgoing_line_norm hEnergy]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hsA (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hsA (Real.sqrt_nonneg _))
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg hA (Real.sqrt_nonneg _))
  have hzF : Graph ((S.fock c.hbar).energy.power p) v z := by simpa only [hF] using hz
  have hFree : Graph ((S.fock c.hbar).energy.power p)
      ((S.fock c.hbar).free (duration d) v) ((S.fock c.hbar).free (duration d) z) :=
    boundedPreserves (powerMeas p) (forwardBB c.hbar (duration d)) hzF
  obtain ⟨u, hu, hU⟩ := hPropagate hg hgω hgω₁ M hM hWeights hFree
  refine ⟨u, ?_, hU.trans ?_⟩
  · change Graph (x.F.energy.power p) (x.F.D g (x.F.free (duration d) v)) u
    rwa [hF]
  · rw [← hF, QG.Scalar.Scattering.free_norm]
    have hBase : 0 ≤ 3 + C * M + normAmp g * normAmp (weightAmp ω g) :=
      add_nonneg (add_nonneg (by norm_num) (mul_nonneg hC.le hM))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hPrice : 3 + C * M + normAmp g * normAmp (weightAmp ω g) ≤ 3 + C * M + Z :=
      add_le_add_right hProduct _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBase hPrice _) (norm_nonneg _)


/-- The physical outgoing estimates suffice on the entire incident graph.
The ordinary comparison is furnished by the same canonical return wave. -/
theorem rareReturn_outgoing_of_returnWave (w : Field x) {e : Canonical.Background x}
    (d : History) {r : Amp} (L b γ : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hb : BoundedCounts L b) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hr : Canonical.ReturnWave e d r)
    (hPrices : ∀ m > (0 : ℝ), Nonempty
      (RareReturnOutgoingPrices x.F.energy (rareReturnOutgoingActual w d L b γ) L b m))
    (hFiniteNorm : ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v -
        rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0)) :
    ∀ m ≥ (0 : ℝ), ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v :=
  rareReturn_outgoing_bounded_counts w d r L b γ hL hb hPrices
    (rareReturn_outgoing_ordinary_integer_of_returnWave d L b hL hb S hF hr) hFiniteNorm

end QG.Scalar.Fields
