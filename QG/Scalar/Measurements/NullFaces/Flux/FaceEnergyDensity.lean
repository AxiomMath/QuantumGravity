import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

/-! Reduction of the exact inverse density test to smooth finite-mode data. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open QG.ScalarModel.Null QG.Scalar.Laboratory
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff Interval
open QG.Canonical.Null (Diamond completeIn)
open private summable_weighted_envelope from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

set_option autoImplicit false

variable {B ε : ℝ} {positive : Bool} {F G : Profile}

private def energyIntegrand (positive : Bool) (F : Profile) (j : ModeIndex) (t : ℝ) :=
  let n := (order positive j : ℝ)
  ENNReal.ofReal ((deriv (F j) t)^2 + n*(n+1)*(F j t/t)^2)

private theorem energyIntegrand_measurable (hF : energyDomain positive B F) (j : ModeIndex) :
    Measurable (energyIntegrand positive F j) :=
  (((measurable_deriv _).pow_const 2).add
    (measurable_const.mul (((hF.1.1 j).1.div measurable_id).pow_const 2))).ennreal_ofReal

theorem faceEnergy_sub_le (hb : 0 < B) (hF : energyDomain positive B F)
    (hG : energyDomain positive B G) :
    energyForm positive B (F-G) ≤ 2*energyForm positive B F + 2*energyForm positive B G := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 B)
  let q := energyIntegrand positive
  have hpt (j) : ∀ᵐ t ∂μ, q (F-G) j t ≤ 2*q F j t + 2*q G j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hF.2.1 j).ae_differentiableAt,
      ae_restrict_of_ae (hG.2.1 j).ae_differentiableAt] with t ht hd hd'
    have ht' : t ∈ uIcc 0 B := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self ht
    let n := (order positive j : ℝ)
    have hn : 0 ≤ n*(n+1) := by dsimp [n]; positivity
    have hsub : deriv (F j - G j) t = deriv (F j) t - deriv (G j) t :=
      ((hd ht').hasDerivAt.sub (hd' ht').hasDerivAt).deriv
    simp only [q, energyIntegrand, hsub, Pi.sub_apply, sub_div]
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [n] at hn
    nlinarith only [sq_nonneg (deriv (F j) t + deriv (G j) t),
      mul_nonneg hn (sq_nonneg (F j t/t + G j t/t))]
  have hint (j) : (∫⁻ t, q (F-G) j t ∂μ) ≤
      2 * (∫⁻ t, q F j t ∂μ) + 2 * (∫⁻ t, q G j t ∂μ) := by
    have hf : Measurable (q F j) := energyIntegrand_measurable hF j
    have hg : Measurable (q G j) := energyIntegrand_measurable hG j
    refine (lintegral_mono_ae (hpt j)).trans_eq ?_
    rw [lintegral_add_left (show Measurable (fun t => 2 * q F j t) from measurable_const.mul hf), lintegral_const_mul _ hf,
      lintegral_const_mul _ hg]
  refine (ENNReal.tsum_le_tsum hint).trans_eq ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  rfl

/-- No uniform rate or common angular cut is needed from the physical
source lift. Its output is measured in the same canonical energy. -/
theorem faceEnergy_dense_of_core {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b : ℝ} {z : Label} {D : Diamond e b z} {read : Source → Profile}
    (trace : ∀ J, completeIn D J → energyDomain positive D.B (read J))
    (lift : ∀ G : Profile, (Function.support G).Finite → smoothList G (Ioo 0 D.B) →
      ∀ δ > (0:ℝ), ∃ J, completeIn D J ∧ energyForm positive D.B (read J-G) < ENNReal.ofReal δ) :
    ∀ F, energyDomain positive D.B F → ∀ ε > (0:ℝ),
      ∃ J, completeIn D J ∧ energyForm positive D.B (read J-F) < ENNReal.ofReal ε := by
  intro F hF ε hε
  have hb : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨G, hfin, hsm, he⟩ := faceEnergy_core hb hF.1.1 hF.2.1 hF.2.2 hδ
  obtain ⟨J, hJ, hJG⟩ := lift G hfin hsm (ε/8) hδ
  have hG : energyDomain positive D.B G := faceEnergyDomain_smooth hb hsm
  have hd (H : Profile) (hH : energyDomain positive D.B H)
      (h : energyForm positive D.B (H-G) < ENNReal.ofReal (ε/8)) :
      energyDomain positive D.B (H-G) :=
    ⟨completed_sub_profiles hH.1 hG.1, fun j => (hH.2.1 j).sub (hG.2.1 j), h.trans ENNReal.ofReal_lt_top⟩
  have h := faceEnergy_sub_le hb (hd _ (trace J hJ) hJG) (hd F hF he)
  rw [show read J-G-(F-G) = read J-F by abel] at h
  refine ⟨J, hJ, (h.trans (add_le_add (mul_le_mul_of_nonneg_left hJG.le bot_le)
    (mul_le_mul_of_nonneg_left he.le bot_le))).trans_lt ?_⟩
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- Uniform decay of just the first affine derivative suffices for
energy admission. The bounds may depend on the source. -/
theorem faceEnergyDomain_of_decay (hb : 0 < B)
    (hm : ∀ j, Measurable (F j) ∧ ∀ t ∉ Ioo 0 B, F j t = 0)
    (ha : ∀ j, AbsolutelyContinuousOnInterval (F j) 0 B) {C : ℝ}
    (hd : ∀ j t, t ∈ Ioo 0 B → ‖deriv (F j) t‖ ≤ C / ((j.degree:ℝ)+1)^4) :
    energyDomain positive B F := by
  let M (j : ModeIndex) := C / ((j.degree:ℝ)+1)^4
  let A (j : ModeIndex) := 49 * (((j.degree:ℝ)+1)^2 * (M j)^2)
  have hs : Summable A := (summable_weighted_envelope 2 C).mul_left 49
  have hn (j) : 1 + 4 * (order positive j : ℝ) * (order positive j + 1) ≤
      49 * ((j.degree:ℝ)+1)^2 := by
    unfold order
    split_ifs with h h
    · norm_num [h.2]
    · norm_num [h.2]
    · nlinarith [(Nat.cast_nonneg (α := ℝ) j.degree)]
  let μ := (volume : Measure ℝ).restrict (Ioo 0 B)
  have hi (j) : (∫⁻ t, energyIntegrand positive F j t ∂μ) ≤ ENNReal.ofReal (A j) * volume (Ioo 0 B) := by
    have hd' : (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv (F j) t)^2)) ≤
        ENNReal.ofReal ((M j)^2) * volume (Ioo 0 B) := by
      rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (hd j t ht) 2
    refine (faceRadial_energy_le hb (ha j) ((hm j).2 0 (by simp)) (hm j).1
      (order positive j)).trans ((mul_le_mul_of_nonneg_left hd' bot_le).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    rw [show A j = (49 * ((j.degree:ℝ)+1)^2) * (M j)^2 by unfold A; ring]
    exact mul_le_mul_of_nonneg_right (hn j) (sq_nonneg _)
  refine faceEnergyDomain_of_finite hb hm ha ((ENNReal.tsum_le_tsum hi).trans_lt ?_)
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold A; positivity) hs]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])

end QG.Scalar.Measurements.Stations
