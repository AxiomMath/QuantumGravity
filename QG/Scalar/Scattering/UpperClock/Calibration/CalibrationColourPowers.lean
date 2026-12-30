import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRows
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPrefixReach
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPolynomialPowers

/-! Finite calibration prefixes give polynomial support for the exact
colour group on every bounded-energy input. -/

noncomputable section

namespace QG.Scalar.Scattering.ParticleCalibration.Colour

open ScalarModel Recognition Canonical

variable {c : Constants} {x : Realized c} {K : ℕ → Op x.H} {i : ℕ}

theorem zero (C : Colour K i) (v : x.H.E) : C.run 0 v = v := by
  apply (C.run 0).injective
  simpa only [add_zero] using C.group 0 0 v

theorem symm (C : Colour K i) (t : ℝ) : (C.run t).symm = C.run (-t) := by
  ext v
  apply (C.run t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, C.group, add_neg_cancel, C.zero]

theorem energy (h : ∀ d, Row x d (K d)) (C : Colour K i) (t b : ℝ)
    (hb : 0 ≤ b) (v : x.H.E) (hv : boundedEnergy x b v) :
    boundedEnergy x (513 * (1 + b)^16) (C.run t v) := by
  obtain ⟨m,_,hm,hpast⟩ := past_of_boundedEnergy x i b hb
  let D := m*m-1
  have hHard (a : ℝ) : Commute (generator K i m) (exteriorCut x (hardEnergy_measurable c) a) :=
    Commute.sum_left _ _ _ fun d _ => (h d).hard a
  have hreach := prefix_energy x D (generator K i m) (generator_self h i m)
    (generator_support h i m) hHard t b v hv
  have hbase : 1 ≤ 1 + b := by linarith
  have hb' : b ≤ (1 + b)^16 := calc
    b ≤ 1 + b := by linarith
    _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 16)
  have hcap : ((2 : ℝ)^D)^3 ≤ 512 * (1 + b)^16 := calc
    _ ≤ (8 * (1 + b)^4)^3 := pow_le_pow_left₀ (by positivity) hm _
    _ = 512 * (1 + b)^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by decide)) (by norm_num)
  have hbound : b + ((2 : ℝ)^D)^3 ≤ 513 * (1 + b)^16 := by linarith
  rw [C.orbit m t v (hpast m le_rfl v hv)]
  exact boundedEnergy_mono hbound hreach

theorem count (h : ∀ d, Row x d (K d)) (C : Colour K i) (t : ℝ) :
    FittedCountSupport x (C.run t) (4096 / c.hbar) 16 := by
  intro n b hb v hn hv
  obtain ⟨m,_,hm,hpast⟩ := past_of_boundedEnergy x i b hb
  let D := m*m-1
  have hSoft (a : ℝ) :
      Commute (generator K i m) (exteriorCut x (softCount_measurable (2*D)) a) :=
    Commute.sum_left _ _ _ fun d hd =>
      (h d).soft D (Nat.le_sub_one_of_lt (Nat.sqrt_lt.mp (mem_dyads.mp hd).1)) a
  have hreach := prefix_count x D (generator K i m) (generator_self h i m)
    (generator_support h i m) hSoft t n v hn
  have hcap : ((2 : ℝ)^D)^4 ≤ 4096 * (1 + b)^16 := calc
    _ ≤ (8 * (1 + b)^4)^4 := pow_le_pow_left₀ (by positivity) hm _
    _ = _ := by ring
  have hbound : ((2 : ℝ)^D)^4 / c.hbar ≤ (4096 / c.hbar) * (1 + b)^16 :=
    (div_le_div_of_nonneg_right hcap c.quantum.le).trans_eq (by ring)
  rw [C.orbit m t v (hpast m le_rfl v hv)]
  exact finiteCount_mono (Nat.add_le_add_left (Nat.floor_mono hbound) n) hreach

theorem graphs (h : ∀ d, Row x d (K d)) (C : Colour K i) (t : ℝ) :
    GraphControl x.F.energy (C.run t) ∧ GraphControl x.F.energy (C.run t).symm ∧
      Canonical.DS.jointPowers x.F (C.run t) ∧ Canonical.DS.jointPowers x.F (C.run t).symm := by
  have hgraphs (s : ℝ) := graphControl_jointPowers_of_polynomialSupport
    (C.run s) (K := 4096 / c.hbar) (C := 513) (k := 16) (by decide)
    (div_nonneg (by norm_num) c.quantum.le) (by norm_num) (count h C s) (energy h C s)
  rw [C.symm t]
  exact ⟨(hgraphs t).1,(hgraphs (-t)).1,(hgraphs t).2,(hgraphs (-t)).2⟩

end QG.Scalar.Scattering.ParticleCalibration.Colour
