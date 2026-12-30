import QG.Scalar.Fields.Newton.Profiles.NewtonBlockAbove
import QG.Scalar.Fields.Newton.Profiles.NewtonBlockBelow
import QG.Scalar.Fields.Newton.Profiles.NewtonBlockRate
import QG.Scalar.Fields.Newton.Profiles.NewtonBlockWidth

/-! Iterating the two physical transfer estimates before rounding the first decision. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum)
open private coarseTrialEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private boundedCut_contract boundedEnergy_low_cut_bound complement_upper_cut
  coarseShellTrial_lowerBound coarseShellCompression_norm freeEnergyCap_norm spatiallyCut_tails
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
open private event_projection coarse_energy_partition lower_middle_disjoint
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} (x : Realized c)

/-- Traverse a distance `n * 2w` from each endpoint towards the edge.
The spatial condition is automatic on the lower free interval. -/
private theorem block_iterations {b w : ℝ} (hb : 0 < b) (hw : 0 < w)
    (T : Op x.H) (hT : IsSelfAdjoint T)
    (hTP : ‖T * (boundedSpectrum T hT).P (Iio b)‖ ≤ b)
    (hClose : ‖T - coarseFreeEnergy x b‖ ≤ b / 5)
    (hTransfer : TrialTransferUp x.F.energy (T - coarseFreeEnergy x b) w)
    (n : ℕ) (hn : (n:ℝ) * (2*w) ≤ b/6) :
    let P := (boundedSpectrum T hT).P (Iio b) * coarseSpatialCut x b
    ‖(1 - P) * x.F.energy.P (Iio (b/2))‖ ≤ (2/3:ℝ)^n ∧
      ‖P * x.F.energy.P (Ici (2*b))‖ ≤ (2/3:ℝ)^n := by
  let E := x.F.energy
  let A := boundedSpectrum T hT
  let Q := A.P (Iio b)
  let d (k : ℕ) := ((n:ℝ) - (k:ℝ)) * (2*w)
  have hd (k : ℕ) (hk : k ≤ n) : d k ∈ Icc 0 (b/6) := by
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
    exact ⟨mul_nonneg (sub_nonneg.mpr hkn) (by positivity),
      (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg k)) (by positivity)).trans hn⟩
  have step (k : ℕ) : d (k+1) = d k - 2*w := by
    dsimp only [d]
    push_cast
    ring
  have last : d n = 0 := by simp [d]
  let low (k : ℕ) := ‖E.P (Iio (b/2 + d k)) * (1-Q)‖
  let high (k : ℕ) := ‖E.P (Ici (2*b - d k)) * Q‖
  have hl : low n ≤ (2/3:ℝ)^n * low 0 := by
    apply trialTail_iterate low (by norm_num)
    intro k hk
    obtain ⟨hl,hu⟩ := hd (k+1) hk
    have h := newton_block_below x hb T hT hClose hw hTransfer (b/2 + d (k+1))
      ⟨by linarith, by linarith⟩
    rwa [show b/2 + d (k+1) + 2*w = b/2 + d k by rw [step]; ring] at h
  have hu : high n ≤ (2/3:ℝ)^n * high 0 := by
    apply trialTail_iterate high (by norm_num)
    intro k hk
    obtain ⟨hl,hu⟩ := hd (k+1) hk
    have h := newton_block_above x hb T hT hw hTP hClose hTransfer (2*b - d (k+1))
      ⟨by linarith, by linarith⟩
    rwa [show 2*b - d (k+1) - 2*w = 2*b - d k by rw [step]; ring] at h
  have h₀ : low 0 ≤ 1 := by
    have hc : 1-Q = A.P (Ici b) := complement_upper_cut A b
    dsimp only [low]
    rw [hc]
    exact (norm_mul_le _ _).trans ((mul_le_mul (boundedCut_contract E measurableSet_Iio)
      (boundedCut_contract A measurableSet_Ici) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h₁ : high 0 ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (boundedCut_contract E measurableSet_Ici)
      (boundedCut_contract A measurableSet_Iio) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hBoth := spatiallyCut_tails x hb Q (A.symm _ measurableSet_Iio)
  dsimp only [low, high] at hl hu
  rw [last, add_zero] at hl
  rw [last, sub_zero] at hu
  exact ⟨hBoth.1.trans (hl.trans (mul_le_of_le_one_right (by positivity) h₀)),
    hBoth.2.trans (hu.trans (mul_le_of_le_one_right (by positivity) h₁))⟩

variable {C : ℕ → Op x.H} {a ζ : ℝ} (D : TrialShellBounds x.F.energy C a ζ)

private theorem block_perturbation {b : ℝ} (hb : 16 ≤ b) (s : ℝ)
    (hζ : ζ ≤ 1/200)
    (hε : ‖(s : ℂ) • (D.compression (32*b) * D.compression (32*b))‖ ≤ Real.exp (-b)) :
    let T := coarseTrialEnergy x b (D.compression (32*b)) s
    let hb' : 0 < b := by linarith
    let hT := coarseTrialEnergy_selfAdjoint x hb' (D.compression_selfAdjoint _) s
    ‖T - coarseFreeEnergy x b‖ ≤ b/5 ∧ ‖T‖ ≤ 33*b ∧
      ‖T * (boundedSpectrum T hT).P (Iio b)‖ ≤ b := by
  intro T hb' hT
  have hSmall : 32*b*ζ + Real.exp (-b) ≤ b/5 := by
    have hExp : Real.exp (-b) ≤ 1 / 16 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (hb.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp b)))
    linarith [mul_le_mul_of_nonneg_left hζ (show 0 ≤ 32*b by positivity)]
  have hClose : ‖T - coarseFreeEnergy x b‖ ≤ b/5 := by
    let B := D.compression (32*b)
    rw [show T - coarseFreeEnergy x b = B + (s:ℂ) • (B*B) by
      change coarseFreeEnergy x b + B + (s:ℂ) • (B*B) - coarseFreeEnergy x b = _
      abel]
    exact (norm_add_le _ _).trans
      ((add_le_add (coarseShellCompression_norm x D hb') hε).trans hSmall)
  refine ⟨hClose, ?_, boundedEnergy_low_cut_bound T hT hb'
    (coarseShellTrial_lowerBound x D hb' s hε (by linarith))⟩
  calc
    ‖T‖ ≤ ‖T - coarseFreeEnergy x b‖ + ‖coarseFreeEnergy x b‖ := norm_le_norm_sub_add _ _
    _ ≤ b / 5 + 32*b := add_le_add hClose (freeEnergyCap_norm x hb')
    _ ≤ _ := by linarith

/-- The actual rounded decision differs from the spatially restricted
spectral cut by less than every inverse power of the boundary energy.
The tail is uniform over the first square coefficient permitted by the mesh. -/
theorem newton_block_tails (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ (hb : 0 < b) (s : ℝ),
      Commute (D.compression (32*b)) (coarseSpatialCut x b) →
      ‖(s : ℂ) • (D.compression (32*b) * D.compression (32*b))‖ ≤ Real.exp (-b) →
      let hC := D.compression_selfAdjoint (32*b)
      let R := coarseRoundedTrialCut x hb hC s
      ‖coarseTrialEnergy x b (D.compression (32*b)) s‖ ≤ 33*b ∧
        Canonical.CellFrame.IsProjection R ∧
        ‖R - coarseTrialJointCut x hb hC s‖ ≤ (b^m)⁻¹ := by
  obtain ⟨W,hW,hWidth⟩ := newton_block_width x D hK hTransfer
  filter_upwards [eventually_ge_atTop (16:ℝ), newton_block_rate hW
    (show 0 < (28:ℝ) by norm_num) m] with b hLarge hRate hb s hComm hε hC R
  obtain ⟨n,hn,hSmall⟩ := hRate
  let T := coarseTrialEnergy x b (D.compression (32*b)) s
  let hT := coarseTrialEnergy_selfAdjoint x hb hC s
  let P := coarseTrialJointCut x hb hC s
  obtain ⟨hClose,hNorm,hTP⟩ := block_perturbation x D hLarge s hζ hε
  have hI := block_iterations x hb (mul_pos hW (Real.sqrt_pos.mpr hb)) T hT hTP hClose
    (hWidth b hb s) n hn
  have hP := coarseTrialJointCut_projection x hb hC s hComm
  have hTail := coarseShellTrial_roundingTail_exp x D hLarge s hζ hε
  have hR := coarseTrialCut_of_tails (event_projection x.F.energy measurableSet_Iio)
    (event_projection x.F.energy measurableSet_Ico) (event_projection x.F.energy measurableSet_Ici)
    hP (coarse_energy_partition x.F.energy hb) (lower_middle_disjoint x.F.energy b)
    le_rfl le_rfl hTail
  refine ⟨hNorm,hR.1,hR.2.trans ?_⟩
  have hBound : ‖(1-P) * x.F.energy.P (Iio (b/2))‖ +
      ‖P * x.F.energy.P (Ici (2*b))‖ ≤ (2/3:ℝ)^n + (2/3:ℝ)^n :=
    add_le_add hI.1 hI.2
  exact (mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ) ≤ 14)).trans (by
    linarith only [hSmall])

end QG.Scalar.Fields
