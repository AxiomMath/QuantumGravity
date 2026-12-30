import QG.Canonical.HardShift
import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

/-! A single compact timelike set for the soft observation totals in hard units. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private softDilation softDilation_apply from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private futureCone_add_null from QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

/-- The observation band has a uniform compact cut for its total momentum
in hard units and the exact marked-radius cut in physical units. -/
theorem softChartBand {U V : Set (Shell 2)} (hUV : Hard U V)
    {r R : ℝ} (hr : 0 < r) (_hrR : r ≤ R) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ K : Set Four, IsCompact K ∧ K ⊆ futureCone ∧
      ∃ d > (0 : ℝ), ∃ D > (0 : ℝ), (∀ T ∈ K, T.1 ∈ Icc d D) ∧
        ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ha : 0 < a,
          let Y := {z : Four | a⁻¹ • z ∈ K}
          (∀ T ∈ Y, T.1 ≤ a*D) ∧
            softDilation ha '' P ⊆
              {k : Shell 3 | total k ∈ Y ∧ radius k ∈ Icc (a^6*r) (a^6*R)} := by
  dsimp only
  let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
  obtain ⟨hP, ⟨d, hd, hlegs⟩, htimelike, _⟩ := softBand_data (R := R) hUV hr
  let f (z : ℝ × Shell 3) := total (firstTwo z.2) + nullVec (z.1 • z.2 2)
  let K := f '' ((Icc (0 : ℝ) 1) ×ˢ P)
  have hfirst : Continuous (firstTwo : Shell 3 → Shell 2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  have htotal : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have hnull : Continuous nullVec := by unfold nullVec; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have hK : IsCompact K := (isCompact_Icc.prod hP).image hf
  have hfuture : K ⊆ futureCone := by
    rintro _ ⟨⟨s,k⟩, hk, rfl⟩
    exact futureCone_add_null (htimelike k hk.2).1 (s • k 2)
  have hfloor (T : Four) (hT : T ∈ K) : d ≤ T.1 := by
    obtain ⟨⟨s,k⟩, hk, rfl⟩ := hT
    change d ≤ (total (firstTwo k)).1 + ‖s • k 2‖
    simp only [total, Fin.sum_univ_two, Prod.fst_add, nullVec]
    change d ≤ ‖k 0‖ + ‖k 1‖ + ‖s • k 2‖
    exact ((hlegs k hk.2 0).trans (le_add_of_nonneg_right (norm_nonneg (k 1)))).trans
      (le_add_of_nonneg_right (norm_nonneg (s • k 2)))
  obtain ⟨E, hE⟩ := hK.bddAbove_image continuous_fst.continuousOn
  let D := max E 1
  have hceil (T : Four) (hT : T ∈ K) : T.1 ≤ D :=
    (hE (mem_image_of_mem _ hT)).trans (le_max_left E 1)
  refine ⟨K, hK, hfuture, d, hd, D, zero_lt_one.trans_le (le_max_right _ _),
    fun T hT => ⟨hfloor T hT, hceil T hT⟩, ?_⟩
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))]
    with a haI ha
  let Y := {z : Four | a⁻¹ • z ∈ K}
  change (∀ T ∈ Y, T.1 ≤ a*D) ∧ softDilation ha '' P ⊆ _
  constructor
  · intro T hT
    calc
      T.1 = a * (a⁻¹ • T).1 := congrArg Prod.fst (smul_inv_smul₀ ha.ne' T).symm
      _ ≤ a * D := mul_le_mul_of_nonneg_left (hceil _ hT) ha.le
  · rintro _ ⟨k, hk, rfl⟩
    constructor
    · have hdilate :
          softDilation ha k = a • Fin.snoc (firstTwo k) (a^5 • k 2) := by
        rw [softDilation_apply]
        funext j
        fin_cases j
        · rfl
        · rfl
        · change a^6 • k 2 = a • (Fin.snoc (firstTwo k) (a^5 • k 2) : Shell 3) (Fin.last 2)
          rw [Fin.snoc_last, smul_smul, ← pow_succ']
      rw [hdilate, total_smul _ ha.le, inv_smul_smul₀ ha.ne', total_shell_snoc]
      exact ⟨(a^5,k), ⟨⟨pow_nonneg ha.le 5, pow_le_one₀ ha.le haI.2.le⟩, hk⟩, rfl⟩
    · rw [softDilation_apply]
      change ‖a^6 • k 2‖ ∈ Icc (a^6*r) (a^6*R)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha.le 6)]
      exact ⟨mul_le_mul_of_nonneg_left hk.2.1 (pow_nonneg ha.le 6),
        mul_le_mul_of_nonneg_left hk.2.2 (pow_nonneg ha.le 6)⟩

end QG.Scalar.Scattering
