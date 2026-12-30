import QG.Scalar.Fields.Newton.Profiles.NewtonProfileFloor
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileCeiling
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyCover
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows

/-! On a compact nonzero set only the affine profile has a transition.
The lower plateau kills the entire Taylor polynomial before the cubic. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay
open private affineFactor_eq affineTransition_left affineTransition_right
  from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem affine_zero {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∀ᶠ j : ℝ in atTop, ∀ y ≥ κ,
      newtonColourAffineFactor δ j =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).eventually_gt_atTop
    (δ^2 / κ), eventually_ge_atTop (0:ℝ)] with j hJ hj y hy
  let a := j^(1/64:ℝ)/δ^2
  have h : 1 < a*y := by
    rw [show a*y = j^(1/64:ℝ)*y/δ^2 by dsimp [a]; ring,
      lt_div_iff₀ (pow_pos hδ 2), one_mul]
    exact ((div_lt_iff₀ hκ).mp hJ).trans_le
      (mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hj _))
  rw [affineFactor_eq]
  filter_upwards [((continuous_const.mul continuous_id : Continuous
    (fun t : ℝ => a*t)).continuousAt (x := y)).eventually (lt_mem_nhds h)] with t ht
  exact affineTransition_right (le_of_lt ht)

private theorem affine_one {c : Constants} {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∀ᶠ j : ℝ in atTop, ∀ L ≥ (1:ℝ), ∀ B : ℝ, ∀ s ≥ L*j^34,
      ∀ {f : Amp}, Amplitude f → Amplitude (toEnergy c f) →
        normAmp (toEnergy c f)^2 ≤ A →
        newtonColourAffineFactor δ j =ᶠ[𝓝 (newtonProfileCentre c L B (j^32/s) f)]
          fun _ => (1:ℝ) := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [eventually_gt_atTop (4*(A/c.mass)/δ^2), eventually_ge_atTop (1:ℝ)]
    with j hJ hj L hL B s hs f hf hE hA'
  have hj₀ := zero_lt_one.trans_le hj
  have hL₀ := zero_lt_one.trans_le hL
  have hs₀ := (mul_pos hL₀ (pow_pos hj₀ 34)).trans_le hs
  let a := j^(1/64:ℝ)/δ^2
  let y := newtonProfileCentre c L B (j^32/s) f
  have hFactor : a ≤ j/δ^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le hj (by norm_num : (1/64:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one j)
  have hRatio : L*(j^32/s) ≤ 1/j^2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hs₀ (pow_pos hj₀ 2), one_mul, mul_assoc, ← pow_add]
    exact hs
  have hY := newton_profile_centre_bound c hL₀ B (show 0 ≤ j^32/s by positivity) hf hE
  have h : a*y < 1/4 := by
    calc
      _ ≤ (j/δ^2)*(L*(j^32/s)*(normAmp (toEnergy c f)^2/c.mass)) :=
        mul_le_mul hFactor hY.2 hY.1 (by positivity)
      _ ≤ (j/δ^2)*((1/j^2)*(A/c.mass)) := by gcongr
      _ = (4*(A/c.mass)/δ^2)/j/4 := by field_simp
      _ < _ := div_lt_div_of_pos_right ((div_lt_one hj₀).mpr hJ) (by norm_num)
  rw [affineFactor_eq]
  filter_upwards [((continuous_const.mul continuous_id : Continuous
    (fun t : ℝ => a*t)).continuousAt (x := y)).eventually (gt_mem_nhds h)] with t ht
  exact affineTransition_left (le_of_lt ht)

/-- One neighbourhood works for every visible radius `B ≤ C L` and
every retained shell, with the stage of the same scheduled window.
Below the first threshold the affine profile vanishes. Above it the
logarithmic profile is one. Both are one beyond the second threshold. -/
theorem newton_profile_plateaux {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hK : IsCompact (ampLp '' P)) {δ a A C : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hC : 0 < C) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → normAmp (toEnergy c f)^2 ≤ A →
      ∀ {B : ℝ}, 0 < B → B ≤ C*L → ∀ i, L^(3/5:ℝ) ≤ r (w.d+i) →
        let s := r (w.d+i)
        let j := w.J i
        let x := newtonProfileCentre c L B (1/s) f
        let y := newtonProfileCentre c L B (j^32/s) f
        (s ≤ L*j^32 → newtonColourAffineFactor δ j =ᶠ[𝓝 y] fun _ => (0:ℝ)) ∧
        (L*j^32 ≤ s → newtonColourLogFactor δ a j =ᶠ[𝓝 x] fun _ => (1:ℝ)) ∧
        (L*j^34 ≤ s → newtonColourAffineFactor δ j =ᶠ[𝓝 y] fun _ => (1:ℝ)) := by
  apply newton_energy_cover c (fun p hp => (hP p hp).1) hK
  intro p hp
  obtain ⟨ρ,hρ,κ,hκ,hLower⟩ := newton_profile_floor c (hP p hp).1 (hP p hp).2 hC
  have hStage : Tendsto (fun s => (W.stage s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  obtain ⟨s₀,h₀⟩ := eventually_atTop.mp (hStage.eventually
    ((affine_zero hδ hκ).and ((newton_profile_log_plateau (c := c) hδ ha hA).and
      (affine_one (c := c) hδ hA))))
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hLower, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).eventually_ge_atTop s₀]
    with L lower hL hLarge f hfE hClose hf hEnergy B hB hBound i hi s j x y
  have hJ : w.J i = (W.stage s : ℝ) := hw.index i
  have hs₀ := h₀ s (hLarge.trans hi)
  change _ ∧ _ ∧ _ at hs₀
  rw [← hJ] at hs₀
  refine ⟨fun hs => hs₀.1 y ?_,fun hs => hs₀.2.1 L hL B hB.le s hs hf hfE hEnergy,
    fun hs => hs₀.2.2 L hL B s hs hf hfE hEnergy⟩
  apply lower hf hfE hClose hB hBound
  rw [← mul_div_assoc, le_div_iff₀ (show 0 < s by unfold s r; positivity), one_mul]
  exact hs

end QG.Scalar.Fields
