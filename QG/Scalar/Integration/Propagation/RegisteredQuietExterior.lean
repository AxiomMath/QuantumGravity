import QG.Scalar.Fields.Operators.Continuity
import QG.Scalar.Integration.Propagation.RegisteredQuietBand
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw

/-! V, comparison. Drop the comoving low frequencies from the band
read on every centred column and pay the entire remaining displacement
with three additional weights on the normalized centre. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open Boson Recognition Fields
open private indicator_amp from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {R : ℝ} {f : Amp}

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)

private def exterior (R : ℝ) : Set Space3 := {k | R ≤ ‖k‖ ^ 3}

private theorem exterior_measurable (R : ℝ) : MeasurableSet (exterior R) :=
  measurableSet_le measurable_const (measurable_norm.pow_const 3)

def truncated (c : Constants) (R : ℝ) (f : Amp) :=
  (exterior R).indicator ((R * c.length) • f)

theorem truncated_valid (c : Constants) (R : ℝ) (hf : Amplitude f) :
    Amplitude (truncated c R f) := by
  apply indicator_amp (exterior_measurable R)
  exact line_valid hf _

theorem truncated_weight (c : Constants) (hR : 1 ≤ R) (hf : Amplitude f) (m : ℕ)
    (hw : Amplitude (weightAmp (labelWeight (m + 3)) f)) :
    Amplitude (weightAmp (labelWeight m) (truncated c R f)) ∧
      normAmp (weightAmp (labelWeight m) (truncated c R f)) ≤
        c.length * normAmp (weightAmp (labelWeight (m+3)) f) := by
  let w := (exterior R).indicator (fun k => (R * c.length) * labelWeight m k)
  have hm : Measurable w := (measurable_const.mul
    (LabelBounds.measurable_labelWeight m)).indicator (exterior_measurable R)
  have he : weightAmp (labelWeight m) (truncated c R f) = weightAmp w f := by
    funext k i
    by_cases hk : k ∈ exterior R
    · simp only [weightAmp, w, truncated, indicator_of_mem hk, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
      ring
    · simp [weightAmp, w, truncated, indicator_of_notMem hk]
  rw [he]
  have hl := length_pos c
  apply weightAmp_budget hf hm hw hl.le
  intro k
  by_cases hk : k ∈ exterior R
  · have hm₀ := labelWeight_nonneg m k
    have h₀ := zero_le_one.trans hR
    rw [show w k = R * c.length * labelWeight m k from indicator_of_mem hk _,
      abs_of_nonneg (by positivity), abs_of_nonneg (labelWeight_nonneg _ _)]
    have h : R ≤ (1 + ‖k‖) ^ 3 :=
      le_trans (show R ≤ ‖k‖ ^ 3 from hk) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
    calc
      _ ≤ (1 + ‖k‖) ^ 3 * c.length * labelWeight m k := by gcongr
      _ = _ := by simp only [labelWeight, pow_add]; ring
  · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
    exact mul_nonneg hl.le (abs_nonneg _)

private theorem exterior_of_weight (hR : 1 ≤ R) {k : Space3} (hk : bandWeight c R k ≠ 0) :
    (R * c.length) • k ∈ exterior R := by
  have hr := zero_lt_one.trans_le hR
  have hh : R ^ (-2/3:ℝ) ≤ frequency c k := by
    by_contra! ht
    exact hk (ite_eq_right (show frequency c k ∉ Ici (R ^ (-2/3:ℝ)) from not_le.mpr ht))
  have hl := length_pos c
  have h : R ^ (1/3:ℝ) ≤ ‖(R * c.length) • k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_pos hr hl).le, mul_assoc]
    calc
      R ^ (1/3:ℝ) ≤ R ^ ((1:ℝ) + -2/3) :=
        Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      _ = R * R ^ (-2/3:ℝ) := by rw [Real.rpow_add hr, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hr.le
  have he : (R ^ (1/3:ℝ)) ^ 3 = R := by
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  exact he.symm.le.trans (pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) h 3)

/-- The norm equality uses the full exterior additive law on arbitrary
input vectors, so there is no multiplicity factor or frequency net. -/
theorem scaled_truncate (c : Constants) (S : Sectors H) (hR : 1 ≤ R)
    (hf : Amplitude f) (v : H.E) :
    let L := R * c.length
    ‖bandCut c S R (S.scaling L (S.displacement (L • f) v))‖ =
      ‖bandCut c S R (S.scaling L (S.displacement (truncated c R f) v))‖ := by
  intro L
  let g := truncated c R f
  let u := (exterior R)ᶜ.indicator (L • f)
  have hL : 0 < L := mul_pos (zero_lt_one.trans_le hR) (length_pos c)
  have hg : Amplitude g := truncated_valid c R hf
  have hu : Amplitude u := by
    apply indicator_amp (exterior_measurable R).compl
    exact line_valid hf _
  have hsum : u + g = L • f := by
    funext k
    by_cases hk : k ∈ exterior R <;> simp [u, g, truncated, hk, L]
  have hzero : ∀ᵐ k ∂volume, bandWeight c R k ≠ 0 → dilate L u k = 0 := by
    filter_upwards with k hk
    have hm : L • k ∉ (exterior R)ᶜ := not_not.mpr (exterior_of_weight hR hk)
    funext i
    simp only [dilate, u, indicator_of_notMem hm, Pi.zero_apply, mul_zero]
  have he := bandCut_norm c S R (dilate_valid hL hu) hzero (S.scaling L (S.displacement g v))
  have hγ : ‖ordinaryPhase u g‖ = 1 := by simp [ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  rw [← S.scaling_displacement hL hu, S.displacement_mul hu hg, hsum, map_smul,
    map_smul, norm_smul, hγ, one_mul] at he
  exact he

end QG.Scalar.Integration.RegisteredQuiet
