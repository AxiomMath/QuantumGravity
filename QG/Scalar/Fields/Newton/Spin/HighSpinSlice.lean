import QG.Scalar.Fields.Newton.Spin.NewtonSpinPolar

/-! Free-energy support and active occupation of a spin coefficient.
A fixed spectator number cancels between the two joint cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open private spinInput_projection from QG.Scalar.Fields.Newton.Spin.NewtonSpinBlock
open private energy_cap_wave joint_cap_wave from QG.Scalar.Fields.Newton.Cubic.NewtonCubicJoint
open private factorial_ratio_desc from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} (S : Sectors H) (c : Constants)

local notation "F" => S.fock c.hbar
local notation "J" => S.jointEnergy c.hbar 1

private theorem high_slice_project {V : Set Space3} (hV : MeasurableSet V)
    (s d : ℕ) (b : ℝ) (v : H.E) :
    let P := trialAnnularProjection F hV s d
    (J).P (Iic (b+↑(s+d : ℕ))) (P v) = P ((F).energy.P (Iic b) v) ∧
    (F).energy.P (Iic b) (P v) = P ((F).energy.P (Iic b) v) := by
  intro P
  have waves (n : ℕ) :
      S.wave n ((J).P (Iic (b+↑(s+d : ℕ))) (P v)) =ᵐ[volume]
        S.wave n (P ((F).energy.P (Iic b) v)) ∧
      S.wave n ((F).energy.P (Iic b) (P v)) =ᵐ[volume]
        S.wave n (P ((F).energy.P (Iic b) v)) := by
    have hj := joint_cap_wave S c 1 (b+↑(s+d : ℕ)) n (P v)
    simp only [one_mul] at hj
    apply Filter.eventually_and.mp
    filter_upwards [hj,energy_cap_wave S c b n (P v), energy_cap_wave S c b n v,
      trialAnnularProjection_wave F hV s d n v,
      trialAnnularProjection_wave F hV s d n ((F).energy.P (Iic b) v)] with z h₁ h₂ h₃ h₄ h₅
    change S.wave n (P v) z = (trialAnnularSectorEvent V s d n).indicator (S.wave n v) z at h₄
    change S.wave n (P ((F).energy.P (Iic b) v)) z =
      (trialAnnularSectorEvent V s d n).indicator (S.wave n ((F).energy.P (Iic b) v)) z at h₅
    rw [h₁,h₂,h₄,h₅]
    by_cases hz : z ∈ trialAnnularSectorEvent V s d n
    · have hn : n = s+d := hz.1
      simp only [indicator_of_mem hz,h₃,
        show (n : ℝ) = ↑(s+d : ℕ) by rw [hn],add_le_add_iff_right,and_self]
    · simp only [indicator_of_notMem hz, ite_self, and_self]
  exact ⟨S.ext fun n => (waves n).1,S.ext fun n => (waves n).2⟩

/-- No spectator count occurs in the output free cap. -/
theorem high_spin_block_cap {V : Set Space3} (hV : MeasurableSet V) {l k : ℕ}
    (B : NewtonSpin k →L[ℂ] NewtonSpin l) {R : ℝ} (hR : ∀ x ∈ V, ‖x‖ ≤ R)
    (s d : ℕ) {b : ℝ} {v : H.E} (hv : (F).energy.P (Iic b) v = v) :
    let z := newtonSpinBlock F hV B s d v
    (F).energy.P (Iic (b+k+l*(c.hbar*R))) z = z := by
  intro z
  let P := trialAnnularProjection F hV (s+k) d
  have hin : (J).P (Iic (b+↑(s+k+d : ℕ))) (P v) = P v :=
    (high_slice_project S c hV _ _ b v).1.trans (congrArg P hv)
  have hz : newtonSpinBlock F hV B s d (P v) = z := by
    simp only [P,z,newtonSpinBlock,ContinuousLinearMap.comp_apply,spinInput_projection]
  have hout := newtonSpinBlock_cap (h := c.hbar) hV B S c.quantum hR s d hin
  rw [hz, show b+↑(s+k+d : ℕ)+l*(1+c.hbar*R) =
    b+k+l*(c.hbar*R)+↑(s+l+d : ℕ) by push_cast; ring] at hout
  obtain ⟨h₁,h₂⟩ := high_slice_project S c hV (s+l) d (b+k+l*(c.hbar*R)) z
  have hfix : trialAnnularProjection F hV (s+l) d z = z := newtonSpinBlock_output F hV B s d v
  rw [hfix] at h₁ h₂
  exact h₂.trans (h₁.symm.trans hout)

variable (j : ℕ)

local notation "V" => trialPhysicalAnnulus c j 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

private theorem high_slice_zero (p d : ℕ) {b : ℝ} {v : H.E}
    (hv : (F).energy.P (Iic b) v = v)
    (hp : b/c.mass/(Real.exp (-(j:ℝ)^4)/2) < p) :
    trialAnnularProjection F hV p d v = 0 := by
  apply S.ext
  intro n
  have hE := energy_cap_wave S c b n v
  rw [hv] at hE
  filter_upwards [trialAnnularProjection_wave F hV p d n v,hE,wave_zero S n] with z hz he hz₀
  rw [hz₀]
  change S.wave n _ z = (trialAnnularSectorEvent V p d n).indicator (S.wave n v) z at hz
  rw [hz]
  by_cases h : z ∈ trialAnnularSectorEvent V p d n
  · rw [indicator_of_mem h]
    have hc : (trialActiveLegs V z).card = p := h.2
    have hLarge : ¬ (freeTotal c.hbar z).1 ≤ b := by
      intro hle
      have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
      have h₁ : energy c z ≤ 4*(b/c.mass/4)*1 := by
        change (freeTotal c.hbar z).1 / c.mass ≤ _
        exact (div_le_div_of_nonneg_right hle hm.le).trans_eq (by ring)
      have hh := trialPhysicalAnnulus_activeCount c j zero_lt_one z h₁
      rw [hc, show (4:ℝ)*(b/c.mass/4) = b/c.mass by ring, one_pow, mul_one] at hh
      exact hp.not_ge hh
    exact he.trans (ite_eq_right hLarge)
  · exact indicator_of_notMem h _

/-- A free cap bounds the occupation inside the physical annulus.
The input and output factorials together cost half the changed degree. -/
theorem high_spin_block_norm {l k : ℕ} (B : NewtonSpin k →L[ℂ] NewtonSpin l)
    (s d : ℕ) {b : ℝ} (hb : 0 ≤ b) {v : H.E} (hv : (F).energy.P (Iic b) v = v) :
    let A := b/c.mass/(Real.exp (-(j:ℝ)^4)/2) + l
    ‖newtonSpinBlock F hV B s d v‖ ≤ ‖B‖ * Real.sqrt (A^(l+k)) *
      ‖trialAnnularProjection F hV (s+k) d v‖ := by
  intro A
  refine (newtonSpinBlock_norm_le F hV B s d v).trans ?_
  by_cases hp : b/c.mass/(Real.exp (-(j:ℝ)^4)/2) < ↑(s+k : ℕ)
  · rw [high_slice_zero S c j _ _ hv hp, norm_zero, mul_zero, mul_zero,mul_zero]
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hA : 0 ≤ A := by unfold A; positivity
  have hsk := le_of_not_gt hp
  rw [Nat.cast_add] at hsk
  have hratio (n : ℕ) (hn : (s:ℝ)+n ≤ A) :
      ((s+n).factorial:ℝ)/s.factorial ≤ A^n := by
    rw [factorial_ratio_desc]
    exact le_trans (by exact_mod_cast Nat.descFactorial_le_pow (s+n) n)
      (pow_le_pow_left₀ (show (0:ℝ) ≤ s+n by positivity) hn n)
  rw [← mul_assoc,← Real.sqrt_mul (by positivity),pow_add]
  gcongr
  · exact hratio l (by unfold A; linarith only [hsk, Nat.cast_nonneg (α := ℝ) k])
  · exact hratio k (hsk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))

end QG.Scalar.Fields
