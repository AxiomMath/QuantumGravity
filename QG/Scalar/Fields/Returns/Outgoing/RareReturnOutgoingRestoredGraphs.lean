import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowDyad
import QG.Boson.Free
import QG.Scalar.Geometry.Flow.WordNorm

/-! Same-order ordinary graphs for the moving registered label. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private outgoing_energy_label_near outgoing_energy_label_far
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingWave

variable {c : Constants} {x : Realized c}

private theorem outgoing_weighted_centre_norm {g : Amp} (hg : Amplitude g) (p : ℕ)
    (he : X (p+1) (toEnergy c g)) {w : Space3 → ℝ} (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ (c.hbar * ‖k‖) * labelWeight p k) :
    Amplitude (weightAmp w g) ∧ normAmp (weightAmp w g) ≤
      (c.hbar * (2 : ℝ)^(p+1))*normAmp g +
        (Real.sqrt c.hbar * (2 : ℝ)^(p+1))*xNorm (p+1) (toEnergy c g) := by
  let u (k : Space3) := if ‖k‖ ≤ 1 then w k else 0
  let v (k : Space3) := if ‖k‖ ≤ 1 then 0 else w k / Real.sqrt (c.hbar * ‖k‖)
  have hCut : MeasurableSet {k : Space3 | ‖k‖ ≤ 1} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hu : Measurable u := Measurable.ite hCut hw measurable_const
  have hv : Measurable v := Measurable.ite hCut measurable_const (hw.div (by fun_prop))
  have hZero : X 0 g := by
    have hEq : xWeight 0 g = g := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [X, hEq] using hg
  have hU := weighted_amplitude_of_X hZero hu (B := c.hbar * (2 : ℝ)^(p+1)) (fun k => by
    simp only [pow_zero, mul_one, u]
    split_ifs with hk
    · exact (hW k).trans (outgoing_energy_label_near c p k hk)
    · simp only [abs_zero]
      positivity [c.quantum])
  have hPositive (k : Space3) (hk : ¬ ‖k‖ ≤ 1) : 0 < Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_pos.2 (mul_pos c.quantum (zero_lt_one.trans (lt_of_not_ge hk)))
  have hV := weighted_amplitude_of_X he hv (B := Real.sqrt c.hbar * (2 : ℝ)^(p+1))
    (fun k => by
      dsimp only [v]
      split_ifs with hk
      · simp only [abs_zero]
        unfold bracket
        positivity
      · rw [abs_div, abs_of_pos (hPositive k hk), div_le_iff₀ (hPositive k hk)]
        exact (hW k).trans (outgoing_energy_label_far c p k (le_of_not_ge hk)))
  have hDecompose : weightAmp w g = weightedAmp g u + weightedAmp (toEnergy c g) v := by
    funext k
    change w k • g k = u k • g k + v k • (Real.sqrt (c.hbar * ‖k‖) • g k)
    by_cases hk : ‖k‖ ≤ 1
    · simp [u, v, hk]
    · simp only [u, v, ite_eq_right hk, zero_smul, zero_add, smul_smul,
        div_mul_cancel₀ _ (hPositive k hk).ne']
  rw [hDecompose]
  have hSum := amplitude_add hU.1 hV.1
  refine ⟨hSum, ?_⟩
  rw [← ampLp_norm hSum, ampLp_add hU.1 hV.1]
  have h := norm_add_le (ampLp (weightedAmp g u)) (ampLp (weightedAmp (toEnergy c g) v))
  rw [ampLp_norm hU.1, ampLp_norm hV.1] at h
  exact h.trans (add_le_add (by simpa only [xNorm_zero_eq_normAmp] using hU.2) hV.2)

private theorem outgoing_restored_integer (d : History) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hCentre : ∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop,
      X k (toEnergy c (g n)) ∧ xNorm k (toEnergy c (g n)) ≤ B ∧ normAmp (g n) ≤ B) :
    ∀ p : ℕ, ∃ C ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power p) v z → x.F.energy.graphBound p
        (rareReturnOutgoingRestored d S g n v) (C * ‖z‖) := by
  intro p
  obtain ⟨C, hC, hDisplace⟩ := moving_displacement_power_polynomial_without_infrared S c.quantum p
  obtain ⟨B, hB, hCentre⟩ := hCentre (p+2)
  let A := (c.hbar * (2 : ℝ)^(p+2))*B + (Real.sqrt c.hbar * (2 : ℝ)^(p+2))*B
  have hA : 0 ≤ A := by dsimp [A]; positivity [c.quantum]
  refine ⟨(3 + C*A + B*A)^p, one_le_pow₀ (by nlinarith), ?_⟩
  filter_upwards [hCentre] with n hc
  intro v z hz
  let ω (k : Space3) := c.hbar * ‖k‖
  have hω (k : Space3) : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hωMeas : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hLabelMono (k : Space3) {j : ℕ} (hj : j ≤ p+1) :
      labelWeight j k ≤ labelWeight (p+1) k := by
    unfold labelWeight
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hLabelOne (k : Space3) : 1 ≤ labelWeight (p+1) k := by
    unfold labelWeight
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_right (by positivity))
  have hW {w : Space3 → ℝ} (hw : Measurable w)
      (hDom : ∀ k, |w k| ≤ ω k * labelWeight (p+1) k) :
      Amplitude (weightAmp w (g n)) ∧ normAmp (weightAmp w (g n)) ≤ A := by
    obtain ⟨ht, htN⟩ := outgoing_weighted_centre_norm (hg n) (p+1) hc.1 hw hDom
    exact ⟨ht, htN.trans (add_le_add (mul_le_mul_of_nonneg_left hc.2.2 (by positivity [c.quantum]))
      (mul_le_mul_of_nonneg_left hc.2.1 (by positivity)))⟩
  have hEnergy := hW hωMeas fun k => by
    rw [abs_of_nonneg (hω k)]
    exact le_mul_of_one_le_right (hω k) (hLabelOne k)
  have hEnergyLabel (j : ℕ) (hj : j ≤ p+1) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) (g n)) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) (g n)) ≤ A := by
    apply hW (hωMeas.mul (LabelBounds.measurable_labelWeight j))
    intro k
    change |ω k * labelWeight j k| ≤ _
    rw [abs_of_nonneg (mul_nonneg (hω k) (by unfold labelWeight; positivity))]
    exact mul_le_mul_of_nonneg_left (hLabelMono k hj) (hω k)
  have hE₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) (g n))) := by
    have hEq : weightAmp ω (weightAmp (labelWeight 1) (g n)) =
        weightAmp (fun k => ω k * labelWeight 1 k) (g n) := by
      funext k
      simp only [weightAmp, Complex.ofReal_mul, mul_smul]
    rw [hEq]
    exact (hEnergyLabel 1 (by omega)).1
  have hColumn (j : ℕ) (hj : j < p) :
      Amplitude (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω (g n))) ∧
        normAmp (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω (g n))) ≤ A := by
    have hEq : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω (g n)) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) (g n) := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    obtain ⟨ha, haN⟩ := hEnergyLabel (j+1) (by omega)
    rw [hEq]
    refine ⟨amplitude_smul _ ha, ?_⟩
    simpa only [← ampLp_norm (amplitude_smul Complex.I ha), ampLp_smul _ ha,
      norm_smul, Complex.norm_I, one_mul, ampLp_norm ha] using haN
  have hzF : Graph ((S.fock c.hbar).energy.power p) v z := by simpa only [hF] using hz
  have hFree : Graph ((S.fock c.hbar).energy.power p)
      ((S.fock c.hbar).free (duration d) v) ((S.fock c.hbar).free (duration d) z) :=
    boundedPreserves (powerMeas p) (forwardBB c.hbar (duration d)) hzF
  obtain ⟨y, hy, hyN⟩ := hDisplace (hg n) hEnergy.1 hE₁ A hA hColumn hFree
  refine ⟨y, ?_, hyN.trans ?_⟩
  · simpa only [rareReturnOutgoingRestored, hF] using hy
  · rw [← hF, QG.Scalar.Scattering.free_norm]
    have hBase : 0 ≤ 3 + C*A + normAmp (g n) * normAmp (weightAmp ω (g n)) :=
      add_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBase ?_ _) (norm_nonneg _)
    exact add_le_add_right
      (mul_le_mul hc.2.2 hEnergy.2 (Real.sqrt_nonneg _) hB) _

/-- The full weighted closing-centre price supplies the ordinary graph
of the registered label. All fixed orders use the same sequence `g`. -/
theorem rareReturn_outgoing_restored_graphs (d : History) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hCentre : ∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop,
      X k (toEnergy c (g n)) ∧ xNorm k (toEnergy c (g n)) ≤ B ∧ normAmp (g n) ≤ B) :
    ∀ p ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power p) v z → x.F.energy.graphBound p
        (rareReturnOutgoingRestored d S g n v) (C * ‖z‖) := by
  intro p hp
  obtain ⟨j,hj⟩ := exists_nat_ge p
  let N := j+1
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hpN : p ≤ (N : ℝ) := hj.trans (Nat.cast_le.mpr (Nat.le_succ _))
  let θ := p/(N : ℝ)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hp hN.le, (div_le_one hN).mpr hpN⟩
  have hEq : (N : ℝ)*θ = p := by dsimp only [θ]; field_simp
  obtain ⟨C, hC, hInt⟩ := outgoing_restored_integer d S hF g hg hCentre N
  refine ⟨C, zero_le_one.trans hC, hInt.mono fun n hn v z hz => ?_⟩
  let U := unitaryOp (S.displacement (g n)) * x.F.free (duration d)
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hU : ‖U‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hC)
    intro v
    change ‖S.displacement (g n) (x.F.free (duration d) v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, QG.Scalar.Scattering.free_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  have hz' : Graph (E.power ((N : ℝ)*θ)) v z := hEq.symm ▸ hz
  change E.graphBound p (U v) (C * ‖z‖)
  simpa only [hEq] using powerGraphBoundInterpolate E E hE hE hN.le hN.le U
    (zero_le_one.trans hC) hU hn θ hθ v z hz'

end QG.Scalar.Fields
