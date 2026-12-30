import QG.Scalar.Fields.Newton.Profiles.NewtonProfileProjected
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileUnclip
import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePlateaux
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileConstant

/-! The surviving radii and count removal on the global Newton row. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants}

/-- The surviving radii depend on the colour and the stage schedule
alone at a fixed scale. -/
def newtonProfileRegion (w : SplittingWindows N c) (z : Bool) (L : ℝ) (i : ℕ) : Prop :=
  Nat.sqrt (w.d+i) % 2 = z.toNat ∧ L * (w.J i)^32 ≤ r (w.d+i) ∧ r (w.d+i) ≤ L^32

theorem newton_profile_region (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, r j ≤ C*L → ∀ (w : SplittingWindows N c) z i,
      newtonProfileRegion w z L i ↔
        (newtonRawKeep w.d z j i ∧ r (w.d+i) ≤ L^32) ∧ L*(w.J i)^32 ≤ r (w.d+i) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop C]
    with L hL hC' j hj w z i
  have hL₀ := zero_lt_one.trans_le hL
  have hCut : r j ^ (2/3:ℝ) ≤ L := by
    have hJ : r j ≤ L^(1/2:ℝ)*L :=
      hj.trans (mul_le_mul_of_nonneg_right hC' hL₀.le)
    refine (Real.rpow_le_rpow (by unfold r; positivity) hJ (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq ?_
    rw [← Real.rpow_add_one hL₀.ne', ← Real.rpow_mul hL₀.le]
    norm_num
  have hStage : 1 ≤ w.J i := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1
  have hRadius : L ≤ L * (w.J i)^32 := le_mul_of_one_le_right hL₀.le (one_le_pow₀ hStage)
  exact ⟨fun ⟨hz,lo,hi⟩ => ⟨⟨⟨hz,hCut.trans (hRadius.trans lo)⟩,hi⟩,lo⟩,
    fun ⟨⟨⟨hz,_⟩,hi⟩,lo⟩ => ⟨hz,lo,hi⟩⟩

/-- Combining all count errors through the masked cubic costs less
than an inverse power of the scale. The pointwise errors are applied
only on the surviving shells. -/
theorem newton_profile_region_sum (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ (w : SplittingWindows N c) z (s : Finset ℕ),
      (∀ i ∈ s, newtonProfileRegion w z L i) →
      ∀ {M : ℕ → Op completedHilbert}, (∀ i, NewtonColourMask c (M i)) →
      ∀ (T : ℕ → Op completedHilbert) (u : ℕ → completedHilbert.E),
      let Q : Op completedHilbert := (base c).F.number.P (Iic (⌈L^4⌉₊:ℝ))
      (∀ i ∈ s, ‖T i (Q (u i)) - T i (u i)‖ ≤ L^(-9/8:ℝ)) →
      ∀ (d : ℝ) (x : completedHilbert.E),
      let X : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      ‖X (x - ∑ i ∈ s, M i (T i (Q (u i))))‖ ≤ (L^2)⁻¹ →
      ‖X (x - ∑ i ∈ s, M i (T i (u i)))‖ ≤ L^(-17/16:ℝ) := by
  filter_upwards [newton_profile_cardinality (by norm_num : (0:ℝ) < 1/32),
    eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).eventually_ge_atTop 2]
    with L hCard hL hLate w z s hs M hM T u Q hT d x X hX
  have hL₀ := zero_lt_one.trans_le hL
  have hc := hCard w.d s (fun i hi => (hs i hi).2.2)
  let a := ∑ i ∈ s, M i (T i (Q (u i)))
  let b := ∑ i ∈ s, M i (T i (u i))
  have hSum : ‖a-b‖ ≤ L^(-35/32:ℝ) := by
    dsimp only [a,b]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, L^(-9/8:ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← map_sub]
        exact ((hM i).contract _).trans (hT i hi)
      _ = (s.card:ℝ) * L^(-9/8:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ L^(1/32:ℝ) * L^(-9/8:ℝ) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL₀.le _)
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  have hPrice : (L^2)⁻¹ ≤ L^(-35/32:ℝ) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_neg hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  change ‖X (x - b)‖ ≤ _
  rw [← sub_add_sub_cancel x a b, map_add]
  calc
    _ ≤ ‖X (x-a)‖ + ‖X (a-b)‖ := norm_add_le _ _
    _ ≤ L^(-35/32:ℝ) + L^(-35/32:ℝ) := add_le_add (hX.trans hPrice)
      (((fromSpectral (base c).F.energy).contract measurableSet_Icc _).trans hSum)
    _ ≤ L^(1/32:ℝ) * L^(-35/32:ℝ) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right hLate (Real.rpow_nonneg hL₀.le _)
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Fields
