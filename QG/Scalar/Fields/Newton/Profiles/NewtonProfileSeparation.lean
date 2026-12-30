import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRegion
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileHidden
import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePlane

/-! Separation of every surviving Newton shell from an annular detector. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (ActsOnHidden)
open Scattering.RadialRegistration (base)

set_option autoImplicit false

variable {N j₀ : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}

/-- The stage tends to infinity uniformly on the active shells. All
three active frequencies are below any fixed positive scaled threshold. -/
theorem newton_profile_separation (hw : Scheduled W j₀ w) (T : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ L : ℝ in atTop, ∀ z i, newtonProfileRegion w z L i →
      T ≤ w.J i ∧ c.length * (6 / r (w.d+i)) < κ/L := by
  have hStage : Tendsto (fun s => (W.stage s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp ((hStage.eventually_ge_atTop T).and
    (hStage.eventually_gt_atTop (c.length * 6 / κ)))
  filter_upwards [eventually_ge_atTop s₀, eventually_gt_atTop (0:ℝ)] with L hLarge hL z i hi
  have hj : 1 ≤ w.J i := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1
  have hs : L ≤ r (w.d+i) :=
    (le_mul_of_one_le_right hL.le (one_le_pow₀ hj)).trans hi.2.1
  have hJ : w.J i = (W.stage (r (w.d+i)) : ℝ) := hw.index i
  have h := hs₀ _ (hLarge.trans hs)
  rw [← hJ] at h
  refine ⟨h.1,?_⟩
  rw [← mul_div_assoc, div_lt_div_iff₀ (hL.trans_le hs) hL]
  calc
    _ < (w.J i ^ 32 * κ) * L := mul_lt_mul_of_pos_right
      ((div_lt_iff₀ hκ).mp (h.2.trans_le (le_self_pow₀ hj (by decide : (32:ℕ) ≠ 0)))) hL
    _ = κ * (L * w.J i ^ 32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi.2.1 hκ.le

/-- A singleton row selected before the choice of energy ceiling or
detector is hidden at every threshold above the separation scale. -/
theorem newton_profile_region_hidden (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ start : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W start w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows cube (QG.Scalar.Integration.RegisteredSplitting.ramp c)
        (QG.Scalar.Integration.RegisteredSplitting.profile c) w U →
      ∃ K : ℕ → ℕ → Op completedHilbert,
        (∀ i, NewtonColourAt w U (fun _ => 1) (· = i) (K i)) ∧
        (∀ i D, 0 ≤ D → ∀ n : ℕ,
          let P : Op completedHilbert := (base c).F.energy.P (Iic D)
          let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
          P * K i n * P = w.datedShell completedSectors (U D) i * Q) ∧
        ∀ κ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ z i, newtonProfileRegion w z L i →
          ∀ t ≥ κ/L, ∀ hV : MeasurableSet {p : Space3 | frequency c p < t},
            ∀ n : ℕ, ActsOnHidden c hV n (K i n) := by
  filter_upwards [newton_profile_hidden c cube] with start hidden W w hw hd U hU
  choose K hK hEq hAct using hidden hw hd hU
  refine ⟨K,hK,hEq,?_⟩
  intro κ hκ
  filter_upwards [newton_profile_separation hw 0 hκ] with L sep z i hi t ht
  exact hAct i t ((sep z i hi).2.trans_le ht)

end QG.Scalar.Fields
