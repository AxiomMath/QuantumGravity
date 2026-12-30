import QG.Scalar.Scattering.Shifts.LateJitter
import QG.Scalar.Scattering.Shifts.LateSpinProduct
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

/-! Uniform polynomial charges in the physical jitter estimate.
The active pair needs a leg floor, with no angular separation. -/

noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

variable {c : Constants} {B a δ : ℝ} {k : Shell 3} {P : Set (Shell 2)} {F : Set (Sector 2)}

private theorem late_sample_floor (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (hP : IsCompact P) (hl : ∀ p ∈ P, ∀ j, δ ≤ ‖p j‖)
    (hF : SmoothPackets c F P) {u : Sector 2} (hu : u ∈ F) (ha : 0 < a)
    (i : Fin 2) {b : ℝ} (hz : |b| < 1/2) (n : Angle) (s : Spins 2)
    (hne : rescalePacket a u (incoming c k i b n) s ≠ 0) : a*δ ≤ energy k := by
  let p := incoming c k i b n
  have hne' : u (a⁻¹ • p) s ≠ 0 := (mul_ne_zero_iff.mp hne).2
  have hmem := fastFive_mem_of_smooth_ne_zero hP.isClosed hF hu hne'
  have hleg (j : Fin 2) : a * δ ≤ ‖p j‖ := by
    have h := hl _ hmem j
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at h
    exact (mul_comm _ _).trans_le ((le_div_iff₀ ha).mp h)
  have h := (hardShiftMask_incomingBand c hB hb hk hm i hz n).2.2.2
  change (total p).1 ≤ 2 * energy k at h
  rw [total,Prod.fst_sum,Fin.sum_univ_two] at h
  change ‖p 0‖ + ‖p 1‖ ≤ 2 * energy k at h
  linarith only [h,hleg 0,hleg 1]

private theorem late_jitter_prices (hB : 0 < B)
    (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (hδ : 0 < δ) (ha : 0 < a) (he : a*δ ≤ energy k) (hc : energy k ≤ c.mass) :
    let L := c.mass/δ
    energy k / radius k ≤ L^6 / a^6 ∧
    a^8 / (L^7/δ) ≤ hardShiftJitterSlope c k := by
  let L := c.mass/δ
  have hM := hardShift_mass_pos c
  have hE := (mul_pos ha hδ).trans_le he
  have hr : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
  have hR := hardShiftReverseSlab_lower_le_radius c hB hE hk hm le_rfl
  have hratio : energy k / radius k ≤ L^6 / a^6 := by
    calc
      _ ≤ energy k / (energy k * (energy k/c.mass)^6) :=
        div_le_div_of_nonneg_left hE.le (by positivity) hR
      _ = (c.mass / energy k)^6 := by field_simp
      _ ≤ (c.mass / (a*δ))^6 := by gcongr
      _ = L^6 / a^6 := by unfold L; rw [div_pow,div_pow,mul_pow]; ring
  have hx := div_pos (mul_pos ha hδ) hM
  have hx' := (div_le_one hM).mpr (he.trans hc)
  have hlog : 1 + |Real.log (a*δ/c.mass)| ≤ c.mass/(a*δ) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv,inv_div] at h
    rw [abs_of_nonpos (Real.log_nonpos hx.le hx')]
    linarith only [h]
  refine ⟨hratio,?_⟩
  calc
    _ = a*δ * (a*δ/c.mass)^6 / (c.mass/(a*δ)) := by
      field_simp
    _ ≤ a*δ * (a*δ/c.mass)^6 / (1 + |Real.log (a*δ/c.mass)|) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
    _ ≤ _ := hardShiftJitterSlope_lower c k (mul_pos ha hδ) he hc
      (by simpa only [mul_comm] using (le_div_iff₀ hE).mpr (show
        (energy k / c.mass)^6 * energy k ≤ radius k by rw [mul_comm]; exact hR))

private theorem late_sample_packet (hF : SmoothPackets c F P) :
    ∃ D ≥ (0 : ℝ), ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ u ∈ F, ∀ {B : ℝ},
      0 < B → B ≤ c.mass/2 → ∀ {k : Shell 3}, massShell k →
      hardShiftMask c B (arguments k) ≠ 0 → energy k ≤ c.mass →
      ∀ (i : Fin 2) (s : Spins 2) (n : Angle) (b b' : ℝ), |b| < 1/2 → |b'| < 1/2 →
        let f := fun t => rescalePacket a u (incoming c k i t n) s
        ‖f b‖ ≤ D / a^3 ∧ ‖f b - f b'‖ ≤ D / a^3 * |b-b'| := by
  obtain ⟨R,hR⟩ := hF.2 0
  obtain ⟨L,hL⟩ := hF.2 1
  let K : ℝ≥0 := ⟨max L 0,le_max_right _ _⟩
  let D := max (max R 0) ((K:ℝ)*32*c.mass)
  have hD : 0 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro a ha ha' u hu B hB hb k hk hm hc i s n b b' hz hz' f
  have hu' (p) : ‖u p s‖ ≤ D :=
    (by simpa only [norm_iteratedFDeriv_zero] using hR u hu s p : ‖u p s‖ ≤ R).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hLip : LipschitzWith K (fun r => u r s) := by
    refine lipschitzWith_of_nnnorm_fderiv_le
      (((hF.1 u hu).2.2 s 1).differentiable (by norm_num)) fun r => ?_
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fun y : Shell 2 => u y s) r‖ ≤ max L 0
    rw [← norm_iteratedFDeriv_one]
    exact (hL _ hu s r).trans (le_max_left _ _)
  let p := incoming c k i b n
  let q := incoming c k i b' n
  have hdist := hLip.dist_le_mul (a⁻¹ • p) (a⁻¹ • q)
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at hdist
  have hpq : ‖p-q‖ ≤ 32*c.mass*|b-b'| :=
    (late_incoming_lip c hB hb hk hm i hz hz' n).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hc]) (abs_nonneg _))
  constructor
  · simp only [f,rescalePacket,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ a⁻¹^2 * D := mul_le_mul_of_nonneg_left (hu' _) (sq_nonneg _)
      _ = D / a^2 := by rw [inv_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_left hD (by positivity)
        (pow_le_pow_of_le_one ha.le ha' (by decide))
  · simp only [f,rescalePacket,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ a⁻¹^2 * ((K:ℝ) * (a⁻¹ * ‖p-q‖)) :=
        mul_le_mul_of_nonneg_left hdist (sq_nonneg _)
      _ ≤ a⁻¹^2 * ((K:ℝ) * (a⁻¹ * (32*c.mass*|b-b'|))) := by gcongr
      _ = ((K:ℝ)*32*c.mass) / a^3 * |b-b'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _)

end QG.Scalar.Scattering
