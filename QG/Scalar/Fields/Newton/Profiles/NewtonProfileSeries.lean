import QG.Scalar.Fields.Newton.Profiles.NewtonProfileInput
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTailSum
import QG.Scalar.Integration.Splitting.RegisteredSplittingProfile

/-! Project the true global colour on the physical incident band and
truncate its shell sum after the right multiplication. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Laboratory (newtonColourInput newtonColourBand)

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

/-- The start of the trial can be chosen before the energy floor.
Keep exactly the selected radii through L^32. Every approximation
of the right mask on the full displaced column at the stated price
survives the actual count cut and the masked cubic with error L⁻². -/
theorem newton_profile_series {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows cube (ramp c) (profile c) w U →
      ∀ {b : ℝ}, 0 < b → ∀ᶠ L : ℝ in atTop,
      ∀ {B : ℕ → Op completedHilbert}, (∀ i, NewtonColourMask c (B i)) →
      ∀ {keep : ℕ → Prop} [DecidablePred keep] {K : ℕ → Op completedHilbert},
        NewtonColourAt w U B keep K →
        ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ keep i ∧ r (w.d+i) ≤ L^32) ∧
          ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
          Amplitude (toEnergy c f) → b ≤ normAmp (toEnergy c f)^2 →
          normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
          ∀ {v : completedHilbert.E},
            (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
          ∀ {d D : ℝ}, 0 < d → |L*normAmp (toEnergy c f)^2-d| ≤ d/1000 → 2*d ≤ D →
            let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
            let w₀ := newtonColourInput c L f v
            let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
            let n := ⌈L^4⌉₊
            let Q : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
            ∀ z : ℕ → completedHilbert.E,
            (∀ i ∈ s, ‖B i u - z i‖ ≤ 5*(L^8)⁻¹*L^(1/4:ℝ)) →
              ‖P (K n w₀ - ∑ i ∈ s, B i (w.datedShell completedSectors (U D) i (Q (z i))))‖ ≤
                (L^2)⁻¹ := by
  have hρ := (profile_spec c).1
  obtain ⟨hρ₀,hρ₁⟩ := profile_edges c
  filter_upwards [newton_profile_input cube c (ramp c) hρ hρ₀ hρ₁,
    newton_profile_right cube c (ramp c) hρ hρ₀ hρ₁] with j₀ hInput hRight
  intro W w hW hw U hU b hb
  filter_upwards [hInput hW hw hU hb, hRight hW hw hU,
    newton_profile_tail_sum cube c (ramp c) hρ hρ₀ hρ₁, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).eventually_ge_atTop 3]
    with L input right tail hL hRate
  intro B masks keep inst K hK
  obtain ⟨s,hs,hTail⟩ := tail w hU masks keep
  refine ⟨s,hs,?_⟩
  intro f hf hfW hfE he h17 v hv d D hd hNear hD u w₀ P n Q z hz
  let P' : Op completedHilbert := (base c).F.energy.P (Iic D)
  let T := P' * K n * P'
  let F := w.datedShell completedSectors (U D)
  let R := ∑ i ∈ s, B i * F i * B i * Q
  let y := ∑ i ∈ s, B i (F i (Q (z i)))
  let M := L^(1/4:ℝ)
  have hD₀ : 0 ≤ D := (show 0 ≤ 2*d by positivity).trans hD
  have hL₀ := zero_lt_one.trans_le hL
  have hM : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM₀ := zero_le_one.trans hM
  have hu : ‖u‖ ≤ M := by
    obtain ⟨v',hv',hvN⟩ := hv
    rw [show ‖u‖ = ‖v‖ by simp only [u, LinearIsometryEquiv.norm_map]]
    exact (powerExpansive (completedSectors.joint_nonnegative c.quantum zero_le_one)
      (by norm_num : (0:ℝ) ≤ 16) hv').trans hvN
  have hOne : ‖P (K n w₀ - T u)‖ ≤ (L^3)⁻¹ := input masks hK hf hfW hfE he h17 hv hd hNear hD
  have hTwo : ‖T u - R u‖ ≤ (L^3)⁻¹ * M := by
    have h : ‖T-R‖ ≤ (L^8)⁻¹ := hTail hD₀ (hK.window D hD₀ n)
    exact ((T-R).le_of_opNorm_le h u).trans (mul_le_mul
      (inv_anti₀ (pow_pos hL₀ _) (pow_le_pow_right₀ hL (by decide : 3 ≤ 8)))
      hu (norm_nonneg _) (by positivity))
  have hThree : ‖R u - y‖ ≤ (L^3)⁻¹ * M :=
    right D hD₀ B masks s (fun i hi => ((hs i).mp hi).2) u z M hM₀ hz
  have hSize : 3 * M ≤ L := calc
    _ ≤ L^(3/4:ℝ) * M := mul_le_mul_of_nonneg_right hRate hM₀
    _ = _ := by dsimp only [M]; rw [← Real.rpow_add hL₀]; norm_num
  have hP (x : completedHilbert.E) : ‖P x‖ ≤ ‖x‖ :=
    (fromSpectral (base c).F.energy).contract measurableSet_Icc x
  change ‖P (K n w₀ - y)‖ ≤ _
  calc
    _ = ‖P (K n w₀ - T u) + P (T u - y)‖ := by rw [← map_add, sub_add_sub_cancel]
    _ ≤ (L^3)⁻¹ * M + ((L^3)⁻¹ * M + (L^3)⁻¹ * M) :=
      (norm_add_le _ _).trans (add_le_add
        (hOne.trans (le_mul_of_one_le_right (by positivity) hM))
        ((hP _).trans ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hTwo hThree))))
    _ = (L^3)⁻¹ * (3*M) := by ring
    _ ≤ (L^3)⁻¹ * L := mul_le_mul_of_nonneg_left hSize (by positivity)
    _ = _ := by field_simp

end QG.Scalar.Fields
