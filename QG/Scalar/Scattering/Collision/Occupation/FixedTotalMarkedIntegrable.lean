import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedEnvelopeMoments

/-! Absolute integrability of the transported marked Wick terms. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private phaseTwo_mass_ne_top from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedPairing

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

theorem integrable_fixedTotalMarkedCoeff (K : Shell 2 × Shell 3 → ℂ) (hK : Measurable K)
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n)))
    (u : RestSector (0+n)) (v : RestSector (1+n)) {P : Four} (hP : P ∈ futureCone)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᵐ z ∂μ[n], ‖fixedTotalMarkedCoeff K n i j k l r P z‖ ≤
      B * fixedTotalMarkedSoftEnvelope a (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)) :
    Integrable (fun z => conj (fixedTotalOccupationWave v z.2 r) *
      fixedTotalMarkedCoeff K n i j k l r P z * fixedTotalOccupationWave u z.1 l) (μ[n]) := by
  let U (z : SpectatorShells 0 1 n) := fixedTotalOccupationWave u z.1 l
  let V (z : SpectatorShells 0 1 n) := fixedTotalOccupationWave v z.2 r
  let E (z : SpectatorShells 0 1 n) := fixedTotalMarkedSoftEnvelope a
    (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)
  let W (z : SpectatorShells 0 1 n) := ENNReal.ofReal B * ENNReal.ofReal (E z) * ‖U z‖ₑ
  have hU : Measurable U := (measurable_fixedTotalOccupationWave u l).comp measurable_fst
  have hV : Measurable V := (measurable_fixedTotalOccupationWave v r).comp measurable_snd
  have hE : Measurable E := (measurable_fixedTotalMarkedSoftEnvelope a).comp
    (((measurable_spectatorActiveShell 0 n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell 1 n).comp measurable_snd))
  have hE₀ (z) : 0 ≤ E z := nonneg_fixedTotalMarkedSoftEnvelope _ _
  have hW : Measurable W := (measurable_const.mul hE.ennreal_ofReal).mul hU.enorm
  have hM := measurable_fixedTotalMarkedCoeff hK n i j k l r hP
  refine ⟨(((Complex.continuous_conj.measurable.comp hV).mul hM).mul hU).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hb : (fun z => ‖conj (V z) * fixedTotalMarkedCoeff K n i j k l r P z * U z‖ₑ) ≤ᵐ[μ[n]]
      fun z => W z * ‖V z‖ₑ := by
    filter_upwards [hbound] with z hz
    have h := ENNReal.ofReal_le_ofReal hz
    rw [ofReal_norm, ENNReal.ofReal_mul hB] at h
    simp only [enorm_mul, RCLike.enorm_conj]
    exact (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl).trans_eq (by unfold W; ac_rfl)
  refine (lintegral_mono_ae hb).trans_lt ?_
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ[n]) h2 hW.aemeasurable hV.enorm.aemeasurable).trans_lt ?_
  obtain ⟨C,hC,hmoments⟩ := exists_fixedTotalMarkedEnvelope_moments
  have hW₂ : (∫⁻ z, W z ^ (2 : ℝ) ∂μ[n]) ≠ ⊤ := by
    simp_rw [ENNReal.rpow_two, W, mul_pow, ← ENNReal.ofReal_pow (hE₀ _),
      mul_assoc, lintegral_const_mul' _ _ (show ENNReal.ofReal B ^ (2 : ℕ) ≠ ⊤ from by rw [pow_two]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (show ENNReal.ofReal B ^ (2 : ℕ) ≠ ⊤ from by rw [pow_two]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hmoments a n u v l r).1)
  have hV₂ : (∫⁻ z, ‖V z‖ₑ ^ (2 : ℝ) ∂μ[n]) ≠ ⊤ := by
    simp only [ENNReal.rpow_two, V]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top phaseTwo_mass_ne_top ENNReal.ofReal_ne_top)
      (hmoments a n u v l r).2.2
  exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW₂).lt_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV₂).lt_top

theorem integrable_fixedTotalAddedMarkCoeff (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n)))
    (u : RestSector (0+n)) (v : RestSector (1+n)) {P : Four} (hP : P ∈ futureCone) :
    Integrable (fun z => conj (fixedTotalOccupationWave v z.2 r) *
      fixedTotalMarkedCoeff (fun pq => addedMarkSlot A c pq.1 pq.2 a i j) n i j k l r P z *
      fixedTotalOccupationWave u z.1 l) (μ[n]) := by
  let K (pq : Shell 2 × Shell 3) := addedMarkSlot A c pq.1 pq.2 a i j
  have hm := invariantMass_pos_of_future P hP
  obtain ⟨B,hB,h⟩ := exists_addedMarkSlot_shellAt_softEnvelope c (invariantMass P) hm
  have hd := ae_fixedTotalMarkedCoeff_bound (K := K) a n i j k l r hB
    (L := invariantMass P) (U := invariantMass P)
    (fun p q hp he hm hq R hR hL _ => h A hA p q a i j hp he hm R hR hL)
  exact integrable_fixedTotalMarkedCoeff K (measurable_addedMarkSlot A c a i j) a n i j k l r
    u v hP (mul_nonneg hm.le hB) (hd.mono fun _ hz => hz P hP le_rfl le_rfl)

end QG.Scalar.Scattering
