import QG.Scalar.Fields.Slices.SliceProbeOrdinary
import QG.Scalar.Geometry.Flow.AmplitudeCore

/-! Convert the physical probe at each date to its smooth Hamiltonian
energy coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

theorem toAmp_toEnergy (c : Constants) (f : Amp) :
    toAmp c (toEnergy c f) =ᵐ[volume] f := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hp := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
  simp only [toAmp, toEnergy, weightedAmp, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

private def probeEnergyRatio (c : Constants) (m : ℕ) (k : Space3) : ℝ :=
  (bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)) /
    ((1 + c.hbar * ‖k‖) ^ (m + 1) * (1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹))

private theorem probeEnergyRatio_measurable (c : Constants) (m : ℕ) :
    Measurable (probeEnergyRatio c m) := by
  unfold probeEnergyRatio bracket
  fun_prop

private theorem probeEnergyRatio_bound (c : Constants) (m : ℕ) (k : Space3) :
    |probeEnergyRatio c m k| ≤ (max 1 c.hbar⁻¹) ^ m * bracket k ^ 0 := by
  let q := c.hbar * ‖k‖
  let C := max 1 c.hbar⁻¹
  have hq : 0 ≤ q := mul_nonneg c.quantum.le (norm_nonneg _)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hn : ‖k‖ ≤ C * q := by
    calc
      ‖k‖ = c.hbar⁻¹ * q := by dsimp [q]; rw [← mul_assoc, inv_mul_cancel₀ c.quantum.ne', one_mul]
      _ ≤ C * q := mul_le_mul_of_nonneg_right (le_max_right _ _) hq
  have hb : bracket k ≤ C * (1 + q) := calc
    _ ≤ 1 + ‖k‖ := by
      unfold bracket
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
    _ ≤ C + C * q := add_le_add (le_max_left _ _) hn
    _ = _ := by ring
  have hr : Real.sqrt q ≤ 1 + q :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg q]⟩
  have hroot : 1 ≤ 1 + (Real.sqrt q)⁻¹ :=
    le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hp : 0 < (1 + q) ^ (m + 1) * (1 + (Real.sqrt q)⁻¹) :=
    mul_pos (pow_pos (by positivity) _) (zero_lt_one.trans_le hroot)
  rw [pow_zero, mul_one]
  change |(bracket k ^ m * Real.sqrt q) / ((1 + q) ^ (m + 1) * (1 + (Real.sqrt q)⁻¹))| ≤ C ^ m
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _))
    hp.le), div_le_iff₀ hp]
  calc
    _ ≤ (C * (1 + q)) ^ m * (1 + q) :=
      mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb _) hr (Real.sqrt_nonneg _) (by positivity)
    _ = C ^ m * (1 + q) ^ (m + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hroot

private theorem weightedProbe_eq_energy (c : Constants) (m : ℕ) (f : Amp) :
    weightedAmp (probeWeight c (m+1) f) (probeEnergyRatio c m) = xWeight m (toEnergy c f) := by
  funext k
  have hp₁ : 0 < 1 + c.hbar * ‖k‖ := by positivity [c.quantum]
  have hp₂ : 0 < 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹ := by positivity
  simp only [weightedAmp, probeWeight, probeEnergyRatio, xWeight, toEnergy, smul_smul]
  rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hp₁.ne') hp₂.ne')]

/-- A smooth family in the full physical probe scale supplies the
same amplitude in the smooth energy core. -/
theorem probe_energy_smooth {c : Constants} {f : ℝ → Amp}
    (hf : ∀ t, Probe c (f t)) (hc : ∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) :
    (∀ t, AmpCore c (toEnergy c (f t))) ∧
      ∀ m, ContDiff ℝ ∞ (coordinates m ∘ (fun t => toEnergy c (f t))) := by
  let v (m : ℕ) (t : ℝ) := probeWeight c (m + 1) (f t)
  have hz (r : Amp) : xWeight 0 r = r := by funext k; simp [xWeight, weightedAmp]
  have hX (m : ℕ) (t : ℝ) : X 0 (v m t) := by
    rw [X, hz]; exact (hf t).2 (m+1)
  have hY (m : ℕ) (t : ℝ) : X m (toEnergy c (f t)) := by
    rw [X, ← weightedProbe_eq_energy c m (f t)]
    exact (weighted_amplitude_of_X (hX m t) (probeEnergyRatio_measurable c m)
      (probeEnergyRatio_bound c m)).1
  refine ⟨fun t => ⟨fun m => hY m t, ?_⟩, ?_⟩
  · have he := toAmp_toEnergy c (f t)
    exact ⟨fun i => ((hf t).1.1 i).ae_eq (he.symm.mono fun k hk => congrFun hk i),
      by filter_upwards [(hf t).1.2, he] with k hs hk; rwa [hk]⟩
  intro m
  have hV : ContDiff ℝ ∞ (coordinates 0 ∘ v m) := by
    have he : coordinates 0 ∘ v m = ampCoordinates ∘ (fun t => ampLp (v m t)) :=
      funext fun t => (ampCoordinates_apply ((hf t).2 (m+1))).symm
    rw [he]
    exact ampCoordinates.contDiff.comp (hc (m+1))
  have hW := ampLp_weighted_contDiffOn (I := univ) (fun t _ => hX m t) hV.contDiffOn
    (probeEnergyRatio_measurable c m) (probeEnergyRatio_bound c m)
  have he : coordinates m ∘ (fun t => toEnergy c (f t)) =
      ampCoordinates ∘ (fun t => ampLp (weightedAmp (v m t) (probeEnergyRatio c m))) := by
    funext t
    simp only [Function.comp_apply, v]
    rw [weightedProbe_eq_energy c m (f t)]
    have hvld : Amplitude (xWeight m (toEnergy c (f t))) := hY m t
    rw [ampCoordinates_apply hvld]
    unfold coordinates
    rw [hz]
  rw [he]
  exact ampCoordinates.contDiff.comp (contDiffOn_univ.mp hW)

end QG.Scalar.Fields
