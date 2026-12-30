import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
import QG.Spectral.PowerLimits

/-! Displacement of an energy ball at its actual energy scale.
Only positive moments of the energy amplitude are used. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private softConcentration_approx from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration

variable {H : Hilbert} {c : Constants}

private theorem power_of_centred_moment {E : Spectrum H} (hE : E.nonnegative)
    {a R : ℝ} (hR : 1 ≤ R) (ha : 1+a ≤ 2*R) (N : ℕ) {v z : H.E}
    (hz : Graph (E.mult fun e => ((e-a : ℝ) : ℂ)^N) v z) :
    E.graphBound N v ((2 : ℝ)^N * (‖z‖ + (2*R)^N * ‖v‖)) := by
  have hR₀ := zero_le_one.trans hR
  let f (e : ℝ) : ℂ := (|e-a|^N : ℝ)
  let d : ℂ := ((2*R)^N : ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  obtain ⟨w,hw,hwN⟩ := graphOfDomination hf (by fun_prop) hz zero_le_one
    (Eventually.of_forall fun e => by
      simp only [f, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),
        norm_pow, Real.norm_eq_abs, one_mul, le_refl])
  rw [one_mul] at hwN
  have hSum := graphAdd hf measurable_const hw (graphConst E v d)
  obtain ⟨u,hu,huN⟩ := graphOfDomination (powerMeas N) (hf.add measurable_const)
    hSum (show 0 ≤ (2 : ℝ)^N by positivity) (by
      filter_upwards [positiveAE hE v] with e he
      have hK : 0 ≤ 1+e := by positivity
      have hA : 0 ≤ |e-a|^N + (2*R)^N := by positivity
      simp only [powerSymbol, Real.rpow_natCast, f, d, Pi.add_apply, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hK _), Real.norm_of_nonneg hA]
      rcases le_total |e-a| (2*R) with h | h
      · calc
          _ ≤ (2*(2*R))^N := pow_le_pow_left₀ hK (by linarith [le_abs_self (e-a)]) _
          _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left (by positivity)
      · calc
          _ ≤ (2*|e-a|)^N := pow_le_pow_left₀ hK (by linarith [le_abs_self (e-a)]) _
          _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_right (by positivity))
  refine ⟨u,hu,huN.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity))⟩
  rw [norm_smul, show ‖d‖ = (2*R)^N by
    rw [show d = _ from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
  exact add_le_add hwN le_rfl

/-- If the ball radius pays for the displaced centre and one positive
label moment, all inhomogeneous graphs through this order retain that
radius. The bound is uniform in the occupation and the unweighted
amplitude norm. -/
theorem soft_displacement_power (S : Sectors H) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {R B : ℝ}, 1 ≤ R → 0 ≤ B → ∀ {g : Amp}, Amplitude g →
      1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R →
      Amplitude (weightAmp (softConcentrationWeight c (N+2)) g) →
      normAmp (weightAmp (softConcentrationWeight c (N+2)) g) ≤ Real.sqrt R →
      ∀ {v : H.E},
      (∀ p ∈ Icc (0 : ℝ) (N : ℝ), (S.fock c.hbar).energy.graphBound p v (B*R^p)) →
      (S.fock c.hbar).energy.graphBound N (S.displacement g v) (C * R^N * B) := by
  obtain ⟨K,hK,hApprox⟩ := softConcentration_approx (c := c) S N
  let C : ℝ := 2^N*((2+K)^N + 2^N)
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    ((one_le_pow₀ (by linarith : (1:ℝ) ≤ 2+K)).trans
      (le_add_of_nonneg_right (by positivity))),?_⟩
  intro R B hR hB g hg hd hw hwN v hv
  let E := (S.fock c.hbar).energy
  let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
  have hR₀ := zero_le_one.trans hR
  obtain ⟨u,a,hu,ha,hGraph⟩ := hApprox hg hw hR hB hv
  have hNorm : ‖v‖ ≤ B := by
    obtain ⟨z,hz,hzN⟩ := hv 0 (by simp)
    rw [powerZero] at hz
    simpa only [hz,Real.rpow_zero,mul_one] using hzN
  have hBase : 2*R+K*normAmp (weightAmp (softConcentrationWeight c (N+2)) g)*
      R^(1/2 : ℝ) ≤ (2+K)*R := by
    rw [← Real.sqrt_eq_rpow]
    calc
      _ ≤ 2*R+K*Real.sqrt R*Real.sqrt R := by gcongr
      _ = _ := by rw [mul_assoc K, Real.mul_self_sqrt hR₀, add_mul]
  refine powerLimitBound (A := fun _ => E) (fun _ => tendsto_const_nhds)
    (Nat.cast_nonneg N) hu (Eventually.frequently ?_)
  have hMargin : d-1 < 2*R-1 := by change d ≤ R at hd; linarith
  filter_upwards [ha.eventually_le_const hMargin] with n hn
  obtain ⟨hEq,z,hz,hzN⟩ := hGraph n
  obtain ⟨y,hy,hyN⟩ := power_of_centred_moment (S.energyScale c.quantum).nonnegative
    hR (by linarith : 1+a n ≤ 2*R) N hz
  have h₀ : 0 ≤ normAmp (weightAmp (softConcentrationWeight c (N+2)) g) := Real.sqrt_nonneg _
  refine ⟨y,hy,hyN.trans ?_⟩
  rw [hEq]
  calc
    _ ≤ (2:ℝ)^N * (B * ((2+K)*R)^N + (2*R)^N * B) := by
      have h₁ := hzN.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hBase N) hB)
      gcongr
    _ = _ := by dsimp only [C]; rw [mul_pow, mul_pow]; ring

end QG.Scalar.Dynamics.Radiation
