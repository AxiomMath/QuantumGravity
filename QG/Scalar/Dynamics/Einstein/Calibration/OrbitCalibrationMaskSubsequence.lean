import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskOffset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Sequences

/-! Pointwise subsequences of a fixed-colour bank mask. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open Scattering.ParticleCalibration (unitBand width)
open private radius from QG.Boson.Dyadic
open private norm_leg_le_radius from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private orbit_bank_radius from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPartition
open private orbit_unit_mask_compact_scale from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPlateau
open private orbitOffsetFloor orbitOffsetScale orbitOffsetDyad orbitOffsetIndex
  orbitOffsetBit orbitOffsetTerm orbit_offset_scale_mem orbit_offset_floor_tendsto
  orbit_offset_stage_tendsto orbit_offset_scale_eq orbit_offset_radius_eq
  orbit_offset_radial_support orbit_bank_mask_offset_sum
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskOffset

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem orbit_offset_subsequence (W : Windows) (first i : ℕ) {L : ℕ → ℝ}
    (hPos : ∀ n, 0 < L n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B ∈ Icc (1 : ℝ) 2, ∃ b : ℤ → ℝ,
      Tendsto (fun n => orbitOffsetScale (L (φ n))) atTop (𝓝 B) ∧
      ∀ z, Tendsto (fun n => orbitOffsetBit W first i (L (φ n)) z) atTop (𝓝 (b z)) := by
  let f (n : ℕ) : ℝ × (ℤ → ℝ) :=
    (orbitOffsetScale (L n), orbitOffsetBit W first i (L n))
  let K : Set (ℤ → ℝ) := {b | ∀ z, b z ∈ ({0, 1} : Set ℝ)}
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_singleton.insert _
  have hf (n : ℕ) : f n ∈ Icc (1 : ℝ) 2 ×ˢ K := by
    refine ⟨orbit_offset_scale_mem (hPos n), fun z => ?_⟩
    change orbitOffsetBit W first i (L n) z ∈ ({0, 1} : Set ℝ)
    unfold orbitOffsetBit
    split_ifs <;> simp
  obtain ⟨⟨B, b⟩, hBb, φ, hφ, hLim⟩ := (isCompact_Icc.prod hK).tendsto_subseq hf
  refine ⟨φ, hφ, B, hBb.1, b, ((continuous_fst.tendsto _).comp hLim), fun z => ?_⟩
  exact (((continuous_apply z).comp continuous_snd).tendsto _).comp hLim

private theorem orbit_offset_term_eventually_radial (W : Windows) (first i : ℕ) (k : Shell 3)
    (hk : ∀ t, k t ≠ 0) (z : ℤ) :
    ∀ᶠ l : ℝ in atTop, orbitOffsetTerm W first i l k z =
      orbitOffsetBit W first i l z * (dyadicCut 0).rho ((2 : ℝ)^z * (radius k / orbitOffsetScale l)) := by
  let p : ℝ := (2 : ℝ)^z
  have hp : 0 < p := by positivity
  have hStage := (orbit_offset_stage_tendsto W z).eventually
    (orbit_unit_mask_compact_scale k hk (a := 1/p) (b := 2/p) (by positivity) (by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℝ), orbit_offset_floor_tendsto.eventually_ge_atTop (-z), hStage]
    with l hl hFloor hPlateau
  have hz : 0 ≤ orbitOffsetFloor l + z := by omega
  have hScale := orbit_offset_scale_eq hz
  have hIn : l / (2 : ℝ)^orbitOffsetDyad l z ∈ Icc (1/p) (2/p) := by
    rw [hScale]
    exact ⟨div_le_div_of_nonneg_right (orbit_offset_scale_mem hl).1 hp.le,
      div_le_div_of_nonneg_right (orbit_offset_scale_mem hl).2 hp.le⟩
  have hIndex : orbitOffsetIndex l (orbitOffsetDyad l z) = z := by
    change ((orbitOffsetFloor l + z).toNat : ℤ) - orbitOffsetFloor l = z
    rw [Int.toNat_of_nonneg hz]
    omega
  rw [orbitOffsetTerm, (hPlateau _ hIn).1, orbit_bank_radius k hl,
    orbit_offset_radius_eq hl, hIndex]

private theorem orbit_bank_mask_zero_leg (W : Windows) (first i : ℕ) (l : ℝ)
    (k : Shell 3) {t : Fin 3} (ht : k t = 0) : orbitBankMask W first i l k = 0 := by
  unfold orbitBankMask
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [orbit_unit_mask_formula, ite_eq_right]
  intro h
  have hBand := (h t).1
  change (width (W.stage (2^d)))⁻¹ ≤ ‖(((l/(2:ℝ)^d)⁻¹ : ℝ) • k) t‖ at hBand
  rw [Pi.smul_apply, ht, smul_zero, norm_zero] at hBand
  exact (not_le_of_gt (inv_pos.mpr (width_pos _))) hBand

/-- Along a single strict subsequence, the masks of a fixed colour converge at
every momentum triple to a measurable function taking values in `[0, 1]`. -/
theorem orbit_bank_mask_subsequence (W : Windows) (first i : ℕ) {L : ℕ → ℝ}
    (hPos : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ M : Shell 3 → ℝ,
      Measurable M ∧ (∀ k, M k ∈ Icc 0 1) ∧
      ∀ k, Tendsto (fun n => orbitBankMask W first i (L (φ n)) k) atTop (𝓝 (M k)) := by
  obtain ⟨φ, hφ, B, hB, b, hScale, hBit⟩ := orbit_offset_subsequence W first i hPos
  let f (n : ℕ) : Shell 3 → ℝ := orbitBankMask W first i (L (φ n))
  have hLength : Tendsto (L ∘ φ) atTop atTop := hL.comp hφ.tendsto_atTop
  have hBPos : 0 < B := zero_lt_one.trans_le hB.1
  have hPoint (k : Shell 3) : ∃ m : ℝ, Tendsto (fun n => f n k) atTop (𝓝 m) := by
    by_cases hk : ∀ t, k t ≠ 0
    · have hRadius : 0 < radius k := (norm_pos_iff.mpr (hk 0)).trans_le (norm_leg_le_radius k 0)
      obtain ⟨s, hs⟩ := orbit_offset_radial_support hRadius
      have hRho : Continuous (dyadicCut 0).rho := ((dyadicCut 0).smooth 0).1.continuous
      have hTerm (z : ℤ) : Tendsto (fun n => orbitOffsetTerm W first i (L (φ n)) k z) atTop
          (𝓝 (b z * (dyadicCut 0).rho ((2 : ℝ)^z * (radius k / B)))) := by
        have hArg := (tendsto_const_nhds (x := radius k)).div hScale hBPos.ne'
        have hRadial := (hRho.tendsto _).comp (hArg.const_mul ((2 : ℝ)^z))
        apply ((hBit z).mul hRadial).congr'
        filter_upwards [hLength.eventually (orbit_offset_term_eventually_radial W first i k hk z)]
          with n hn
        exact hn.symm
      refine ⟨∑ z ∈ s, b z * (dyadicCut 0).rho ((2 : ℝ)^z * (radius k / B)), ?_⟩
      exact (tendsto_finsetSum s fun z _ => hTerm z).congr fun n =>
        (orbit_bank_mask_offset_sum W first i (hPos (φ n)) k s (hs (orbit_offset_scale_mem (hPos (φ n))))).symm
    · push Not at hk
      obtain ⟨t, ht⟩ := hk
      exact ⟨0, tendsto_const_nhds.congr fun n => (orbit_bank_mask_zero_leg W first i _ k ht).symm⟩
  choose M hM using hPoint
  refine ⟨φ, hφ, M, ?_, ?_, hM⟩
  · exact measurable_of_tendsto_metrizable (fun n => orbit_bank_mask_measurable W first i (L (φ n)))
      (tendsto_pi_nhds.mpr hM)
  · intro k
    exact isClosed_Icc.mem_of_tendsto (hM k) (Eventually.of_forall fun n =>
      orbit_bank_mask_bounds W first i (hPos (φ n)) k)

end QG.Scalar.Dynamics.Einstein
