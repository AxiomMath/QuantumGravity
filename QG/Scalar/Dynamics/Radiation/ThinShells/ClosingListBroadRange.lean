import QG.Scalar.Dynamics.Radiation.Counting.PulseJet
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionVelocity
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport

/-! The middle velocity of a fixed annular label stabilizes on the fitted range. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields
open Einstein (middleSpeed)
open QG.Scalar.Integration.RegisteredSplitting (profile_edges)
open private pulseRegion_unused_symbols from QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionVelocity
open private dilate_congr_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- Eventually every shell meeting a fixed annular input lies in the fitted
range, and longer prefixes contribute the same comoving velocity. -/
theorem broad_middle_range {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {f : Amp} (hf : Annular f) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) (I : Finset ℕ),
      (∀ i, i ∈ I ↔ l^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ l^32) →
      ∀ᶠ M : ℕ in atTop, middleSpeed C w (Finset.range M) hl hf.1 =ᵐ[volume]
        middleSpeed C w I hl hf.1 := by
  obtain ⟨δ, R, hδ, _, hSupport⟩ := hf.2.2
  filter_upwards [pulseRegion_fixed (M := R) hδ, pulseWidth_eventually 2,
    pulseWidth_pow 3 (2/100 : ℝ) (by norm_num)] with l hFixed hSize hWidth
  intro hl I hI
  have hl₀ := zero_lt_one.trans_le hl
  have hWidth' : pulseWidth l ^ 3 ≤ l^(2/100 : ℝ) := by
    simpa only [id_eq, zero_add] using (le_abs_self (pulseWidth l ^ 3)).trans hWidth
  have hMeet (i : ℕ) (hi : (idealColourLocalRegion w i ∩ pulseRegion l 2).Nonempty) : i ∈ I := by
    obtain ⟨_, _, hRadius, hInvRadius, _⟩ := pulseRegion_shell w hl hSize hi
    have hr₀ := zero_lt_one.trans_le (idealColourCut_radius_one w i)
    have hLower := (div_le_iff₀ hr₀).mp (hInvRadius.trans hWidth')
    have hUpper := (div_le_iff₀ hl₀).mp (hRadius.trans hWidth')
    change l ≤ l^(2/100 : ℝ) * r (w.d+i) at hLower
    change r (w.d+i) ≤ l^(2/100 : ℝ) * l at hUpper
    apply (hI i).mpr
    constructor
    · have hExp : (1 : ℝ) - 2/100 = 98/100 := by norm_num
      rw [← hExp, Real.rpow_sub hl₀, Real.rpow_one]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hl₀ _)).mpr (hLower.trans_eq (mul_comm _ _))
    · calc
        r (w.d+i) ≤ l^(2/100 : ℝ) * l := hUpper
        _ ≤ l*l := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (2/100 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one l)) hl₀.le
        _ ≤ l^32 := by rw [← pow_two]; exact pow_le_pow_right₀ hl (by norm_num)
  have hLab : ∀ k ∉ pulseRegion l 2, dilate l (l • f) k = 0 := by
    change ∀ k ∉ pulseRegion l 2, dilate l ((l : ℂ) • f) k = 0
    rw [dilate_smul_amp]
    exact pulseLab_support hl₀ hFixed hSupport
  have hZero (i : ℕ) (hi : i ∉ I) : newtonCubicVelocity C w i hl hf.1 =ᵐ[volume] 0 := by
    have hUnused : ¬ (idealColourLocalRegion w i ∩ pulseRegion l 2).Nonempty :=
      fun he => hi (hMeet i he)
    have hX := dilate_valid hl₀ (line_valid hf.1 l)
    have h := (pulseRegion_unused_symbols (profile_edges c).1 (profile_edges c).2
      (newton_cubic_contacts C w) hX hLab hUnused).2
    refine (dilate_congr_amp (inv_pos.mpr hl₀) h).trans (EventuallyEq.of_eq ?_)
    funext k a
    simp [dilate]
  filter_upwards [(Finset.eventually_all I).mpr (fun i _ => eventually_gt_atTop i)] with M hM
  have hSub : I ⊆ Finset.range M := fun i hi => Finset.mem_range.mpr (hM i hi)
  filter_upwards [(Finset.eventually_all (Finset.range M \ I)).mpr
    fun i hi => hZero i (Finset.mem_sdiff.mp hi).2] with k hk
  simp only [middleSpeed, Finset.sum_apply]
  exact (Finset.sum_subset hSub fun i hi hnot => hk i (Finset.mem_sdiff.mpr ⟨hi, hnot⟩)).symm

end QG.Scalar.Dynamics.Radiation
