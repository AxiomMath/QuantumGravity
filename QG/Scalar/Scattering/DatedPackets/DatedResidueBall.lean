import QG.Scalar.Scattering.Products.PoleDomination
import QG.Scalar.Scattering.Products.ResidueUndo
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The quadratic residue correction on the full low-momentum ball. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private sq_integrable integral_sq_eq from QG.Scalar.Scattering.Products.PoleDomination
open private amplitude_bounded_smul from QG.Scalar.Scattering.Products.PoleSingleTest
open private normAmp_ae_eq from QG.Scalar.Scattering.Products.ResidueUndo

private theorem datedResidue_mask_norm_sq {s : Set Space3} (hs : MeasurableSet s)
    {g : Amp} (hg : Amplitude g) :
    normAmp (fun k => ind s k • g k) ^ 2 = ∫ k in s, ScalarModel.sq g k := by
  rw [← integral_sq_eq (amplitude_bounded_smul (indBB hs) hg), ← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by by_cases hk : k ∈ s <;> simp [ScalarModel.sq, ind, hk]

private theorem datedResidue_band_ae (d : Amp → Amp)
    (hd : ∀ g, Amplitude g → Amplitude (d g))
    (hm : ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
      d (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • d g k)
    {a b B : ℝ} (hb : ∀ g, Amplitude g → inBand a b g → normAmp (d g) ≤ B * normAmp g)
    {g : Amp} (hg : Amplitude g) :
    ∀ᵐ k : Space3 ∂volume, ‖k‖ ∈ Icc a b → ScalarModel.sq (d g) k ≤ B^2 * ScalarModel.sq g k := by
  let s : Set Space3 := {k | ‖k‖ ∈ Icc a b}
  have hs : MeasurableSet s := measurableSet_Icc.preimage measurable_norm
  change ∀ᵐ k ∂volume, k ∈ s → ScalarModel.sq (d g) k ≤ B^2 * ScalarModel.sq g k
  apply (ae_restrict_iff' hs).mp
  refine ae_le_of_forall_setIntegral_le (sq_integrable (hd g hg)).integrableOn
    ((sq_integrable hg).const_mul (B^2)).integrableOn ?_
  intro t ht _
  let J := t ∩ s
  have hJ : MeasurableSet J := ht.inter hs
  let gJ : Amp := fun k => ind J k • g k
  have hgJ : Amplitude gJ := amplitude_bounded_smul (indBB hJ) hg
  have hBand : inBand a b gJ := ae_of_all _ fun k hk => by
    have hkJ : k ∉ J := fun h => hk h.2
    simp [gJ, ind, hkJ]
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb gJ hgJ hBand) 2
  change normAmp (d gJ) ^ 2 ≤ (B * normAmp (fun k => ind J k • g k)) ^ 2 at hSq
  rw [normAmp_ae_eq (hm g hg (ind J) (indBB hJ)), mul_pow,
    datedResidue_mask_norm_sq hJ (hd g hg), datedResidue_mask_norm_sq hJ hg] at hSq
  rw [Measure.restrict_restrict ht]
  simpa only [J, integral_const_mul] using hSq

private theorem datedResidue_dyadic_cover {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (hcap : t ≤ 1 / L) :
    ∃ m : ℕ, t ∈ Icc ((1 / 2) / (L * (2 : ℝ) ^ m)) (1 / (L * (2 : ℝ) ^ m)) := by
  have htL : t * L ≤ 1 := (le_div_iff₀ hL).mp hcap
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one (mul_pos ht hL) htL
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have h₂ : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hLower : (1 / 2) / (L * (2 : ℝ) ^ m) = (2 : ℝ)⁻¹ ^ (m + 1) / L := by
    rw [pow_succ, inv_pow]
    field_simp [hL.ne', h₂]
  have hUpper : (1 : ℝ) / (L * (2 : ℝ) ^ m) = (2 : ℝ)⁻¹ ^ m / L := by
    rw [inv_pow]
    field_simp [hL.ne', h₂]
  exact ⟨m, hLower.trans_le ((div_le_iff₀ hL).mpr hlo.le),
    ((le_div_iff₀ hL).mpr hhi).trans_eq hUpper.symm⟩

/-- The residue differs from the identity by an inverse-quadratic rate,
with arbitrary positive loss, uniformly on the entire shrinking ball. -/
theorem datedResidue_ball {c : Constants} {x : Realized c} {p : Packets x}
    {f : Factors x} {w : Field x} (z : Residues p f w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ j g, Amplitude g → inBand 0 (1 / L) g →
      normAmp (z.z j g - g) ≤ L ^ (-2 + ε) * normAmp g := by
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hηε : η ≤ ε := min_le_left _ _
  have hη₁ : η ≤ 1 := min_le_right _ _
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (z.bounds (1 / 2) 1 (by norm_num) (by norm_num) η hη)
  filter_upwards [eventually_ge_atTop (max 1 T)] with L hL j g hg hBand
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  let B := L ^ (-2 + ε)
  let q (m : ℕ) := L * (2 : ℝ) ^ m
  let d (a : Amp) := z.z j a - a
  have hd (a : Amp) (ha : Amplitude a) : Amplitude (d a) :=
    amplitude_sub (z.positive j a ha).1 ha
  have hm (a : Amp) (ha : Amplitude a) (χ : Space3 → ℂ) (hχ : IsBoundedBorel χ) :
      d (fun k => χ k • a k) =ᵐ[volume] fun k => χ k • d a k := by
    filter_upwards [z.multiplier j a ha χ hχ] with k hk
    change z.z j (fun k => χ k • a k) k - χ k • a k = χ k • (z.z j a k - a k)
    rw [hk, smul_sub]
  have hNear (m : ℕ) :
      ∀ᵐ k : Space3 ∂volume, ‖k‖ ∈ Icc ((1 / 2) / q m) (1 / q m) →
        ScalarModel.sq (d g) k ≤ B^2 * ScalarModel.sq g k := by
    have hLq : L ≤ q m := by
      dsimp only [q]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)) hLp.le
    have hTq : T ≤ q m := (le_max_right _ _).trans (hL.trans hLq)
    have hRate : q m ^ (-2 + η) ≤ B :=
      (Real.rpow_le_rpow_of_nonpos hLp hLq (by linarith only [hη₁])).trans
        (Real.rpow_le_rpow_of_exponent_le hL₁ (add_le_add_right hηε _))
    refine datedResidue_band_ae d hd hm (fun a ha hb => ?_) hg
    exact ((hT (q m) hTq) j a ha hb).1.trans (mul_le_mul_of_nonneg_right hRate (Real.sqrt_nonneg _))
  obtain ⟨δ, _, hGap⟩ := z.gap
  have hGlobal := residue_pointwise_bound d hd hm (hGap j) g hg
  have hAE : ∀ᵐ k : Space3 ∂volume, ScalarModel.sq (d g) k ≤ B^2 * ScalarModel.sq g k := by
    filter_upwards [ae_all_iff.mpr hNear, hGlobal, hBand,
      Measure.ae_ne (volume : Measure Space3) 0] with k hk hn hBand hk₀
    by_cases hIn : ‖k‖ ∈ Icc 0 (1 / L)
    · obtain ⟨m, hMk⟩ := datedResidue_dyadic_cover hLp (norm_pos_iff.mpr hk₀) hIn.2
      exact hk m hMk
    · have hg₀ : g k = 0 := hBand hIn
      simpa only [ScalarModel.sq, hg₀, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, mul_zero] using hn
  change normAmp (d g) ≤ B * normAmp g
  have hd₀ : 0 ≤ normAmp (d g) := Real.sqrt_nonneg _
  have hg₀ : 0 ≤ B * normAmp g := mul_nonneg (Real.rpow_nonneg hLp.le _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hd₀ hg₀).mp
  rw [mul_pow, ← integral_sq_eq (hd g hg), ← integral_sq_eq hg, ← integral_const_mul]
  exact integral_mono_ae (sq_integrable (hd g hg)) ((sq_integrable hg).const_mul (B ^ 2)) hAE

end QG.Scalar.Scattering
