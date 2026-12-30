import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalStep

/-! Joint support on the two consecutive signed local colours. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation newtonColourBand)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Both local paths admit contractive approximations with common support
bounds and arbitrarily small inverse-power error. -/
theorem BroadLocalLimits.pair {c : Constants} {N j₀ visible : ℕ}
    {η Ec δ a : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c}
    (lim : BroadLocalLimits Z F) (Y : NewtonRows Z visible Ec δ a)
    (rot : NewtonLocalRotation Z F) (p : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {d R : ℝ}, l^(99/100:ℝ) ≤ d → 1 ≤ R → R ≤ l^(41/100:ℝ) →
      ∀ {v}, BroadLocalCut c W l d R (1/1000) (18/10) (1/8) (d/16000) 128 v →
        ∀ (b : Bool) {τ : ℝ}, |τ| ≤ c.hbar⁻¹ →
          let y := (F b).flow τ (if b then (F false).flow (-1/c.hbar) v else v)
          ∃ z, ‖y-z‖ ≤ l^(-p)*‖v‖ ∧ ‖z‖ ≤ ‖v‖ ∧
            BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) z ∧
            ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
              (freeTotal c.hbar k).1 ∈ newtonColourBand d (1/2) ∧
              (∀ i, c.hbar*‖k i‖ ≤ l^(-(56/100):ℝ)) ∧
              (∑ i, if c.hbar*‖k i‖ < l^(-(19/10):ℝ) then c.hbar*‖k i‖ else 0) ≤ d/2000 ∧
              32*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 := by
  filter_upwards [eventually_ge_atTop (2:ℝ), lim.step Y rot (p+1)] with l hl hStep
  intro d R hd hR hRTop v hv b τ hτ y
  let ε := l^(-(p+1))
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hd₀ := (Real.rpow_pos_of_pos hl₀ (99/100:ℝ)).trans_le hd
  have hε : 0 ≤ ε := Real.rpow_nonneg hl₀.le _
  have hError : 2*ε ≤ l^(-p) := calc
    2*ε ≤ l*ε := mul_le_mul_of_nonneg_right hl hε
    _ = l^(1:ℝ)*ε := by rw [Real.rpow_one]
    _ = l^(-p) := by
      dsimp [ε]
      rw [← Real.rpow_add hl₀, show (1:ℝ)+(-(p+1)) = -p by ring]
  have hFirst {t : ℝ} (ht : |t| ≤ c.hbar⁻¹) :=
    hStep false hd hR hRTop (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
      (by norm_num [mem_Icc]) le_rfl (by norm_num [mem_Icc]) ht hv
  cases b
  · obtain ⟨z, hz, hzNorm, hzCut⟩ := hFirst hτ
    refine ⟨z, ?_, hzNorm, hzCut.loosen hl₁ hd₀ hR hRTop (by norm_num) (by norm_num)
      (by norm_num) (by linarith only [hd₀]) (by norm_num)⟩
    exact hz.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left hε (by norm_num : (1:ℝ) ≤ 2)).trans hError) (norm_nonneg _))
  · let t := -1/c.hbar
    have ht : |t| ≤ c.hbar⁻¹ := by
      dsimp [t]
      rw [abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div]
    obtain ⟨w, hw, hwNorm, hwCut⟩ := hFirst ht
    obtain ⟨z, hz, hzNorm, hzCut⟩ := hStep true hd hR hRTop
      (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
      (by linarith only [hd₀]) (by norm_num [mem_Icc]) hτ hwCut
    refine ⟨z, ?_, hzNorm.trans hwNorm, hzCut.loosen hl₁ hd₀ hR hRTop (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [hd₀]) (by norm_num)⟩
    change ‖(F true).flow τ ((F false).flow t v)-z‖ ≤ _
    calc
      _ ≤ ‖(F true).flow τ ((F false).flow t v)-(F true).flow τ w‖ +
          ‖(F true).flow τ w-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖(F false).flow t v-w‖ + ‖(F true).flow τ w-z‖ := by
        rw [← map_sub, ((F true).flow τ).norm_map]
      _ ≤ ε*‖v‖ + ε*‖v‖ := add_le_add hw (hz.trans (mul_le_mul_of_nonneg_left hwNorm hε))
      _ = (2*ε)*‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hError (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
