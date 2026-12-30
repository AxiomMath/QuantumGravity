import QG.Scalar.Dynamics.Einstein.Opening.OpeningUnmaskedMissed
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight

/-! Comparison of the finite dated sums on opening columns. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Einstein

open Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The change of the lower edge removes only shells with rapid decay.
The remaining mask errors can be summed through the enlarged radius ceiling. -/
theorem opening_small_sum {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {L : ℕ → ℝ} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    {v : ℕ → completedHilbert.E} (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, (r (j n))^(2/3 : ℝ) ≤ L n^(98/100 : ℝ))
    (i : Bool)
    (hMask : ∀ᶠ n in atTop,
      let D := 2 * L n^(201/200 : ℝ)
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∀ m, L n^(98/100 : ℝ) ≤ r (Z.window.d + m) →
        r (Z.window.d + m) ≤ (L n^10)^32 →
        let S := Z.window.datedShell completedSectors (Y.U D) m
        let P := Y.mask (j n) m
        ‖(P * S * P) u - S u‖ ≤ L n^(-(5 : ℝ))) :
    ∀ᶠ n in atTop,
      let D := 2 * L n^(201/200 : ℝ)
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∀ I J : Finset ℕ,
        (∀ m, m ∈ I ↔ newtonRawKeep Z.window.d i 0 m ∧ r (Z.window.d + m) ≤ (L n^10)^32) →
        (∀ m, m ∈ J ↔ newtonRawKeep Z.window.d i (j n) m ∧ r (Z.window.d + m) ≤ (L n^10)^32) →
        ‖broadNewtonSum Y D 0 false I u - broadNewtonSum Y D (j n) true J u‖ ≤
          L n^(-(3 : ℝ)) := by
  have hInputs := broad_joint_inputs c hL hv
  have hWide : Tendsto (fun n => L n^10) atTop atTop :=
    (tendsto_pow_atTop (by decide : (10 : ℕ) ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop 2, hj, hMask,
    opening_unmasked_missed Y hL hy.centre hInputs 5 (by norm_num),
    broad_missed_rapid Y hL hy.centre hInputs 5 (by norm_num),
    hWide.eventually (newton_profile_cardinality (by norm_num : (0 : ℝ) < 1/10))]
    with n hL₂ hj hMask hLow hLowMasked hCard
  intro D u I J hI hJ
  let S := Z.window.datedShell completedSectors (Y.U D)
  let P := Y.mask (j n)
  let F (m : ℕ) : completedHilbert.E := if m ∈ J then (P m * S m * P m) u else 0
  have hL₁ : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 2).trans hL₂
  have hL₀ := zero_lt_one.trans_le hL₁
  have hE₀ : 0 ≤ L n^(-(5 : ℝ)) := Real.rpow_nonneg hL₀.le _
  have hZero (m : ℕ) :
      newtonRawKeep Z.window.d i 0 m ↔ Nat.sqrt (Z.window.d + m) % 2 = i.toNat := by
    have hR : 1 ≤ r (Z.window.d + m) := one_le_pow₀ (by norm_num)
    simp only [newtonRawKeep, show (r 0)^(2/3 : ℝ) = 1 by simp [r], hR, and_true]
  have hSub : J ⊆ I := by
    intro m hm
    obtain ⟨hKeep, hRadius⟩ := (hJ m).mp hm
    exact (hI m).mpr ⟨(hZero m).mpr hKeep.1, hRadius⟩
  have hFilter : I.filter (fun m => m ∈ J) = J := by
    ext m
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hm => ⟨hSub hm, hm⟩⟩
  have hUnmasked : broadNewtonSum Y D 0 false I u = ∑ m ∈ I, S m u := by
    simp only [broadNewtonSum, Bool.false_eq_true, ite_false, one_mul, mul_one, sum_apply, S]
  have hMasked : broadNewtonSum Y D (j n) true J u = ∑ m ∈ I, F m := by
    simp only [F, ← Finset.sum_filter, hFilter, broadNewtonSum, ite_true, sum_apply, P, S]
  have hTerm (m : ℕ) (hm : m ∈ I) : ‖S m u - F m‖ ≤ 2 * L n^(-(5 : ℝ)) := by
    obtain ⟨hKeep, hRadius⟩ := (hI m).mp hm
    by_cases hHigh : L n^(98/100 : ℝ) ≤ r (Z.window.d + m)
    · have hmJ := (hJ m).mpr ⟨⟨(hZero m).mp hKeep, hj.trans hHigh⟩, hRadius⟩
      simp only [F, ite_eq_left hmJ]
      rw [norm_sub_rev]
      exact (hMask m hHigh hRadius).trans (le_mul_of_one_le_left hE₀ (by norm_num))
    · have hSmall := (lt_of_not_ge hHigh).le
      have hF : ‖F m‖ ≤ L n^(-(5 : ℝ)) := by
        by_cases hmJ : m ∈ J
        · simp only [F, ite_eq_left hmJ]
          exact hLowMasked (j n) m hSmall
        · simp only [F, ite_eq_right hmJ, norm_zero]
          exact hE₀
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hLow m hSmall) hF)
  have hCardI : (I.card : ℝ) ≤ L n := by
    refine (hCard Z.window.d I (fun m hm => ((hI m).mp hm).2)).trans_eq ?_
    rw [← Real.rpow_natCast (L n), ← Real.rpow_mul hL₀.le]
    norm_num
  rw [hUnmasked, hMasked, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ I, 2 * L n^(-(5 : ℝ)) := norm_sum_le_of_le _ hTerm
    _ = (I.card : ℝ) * (2 * L n^(-(5 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L n * (2 * L n^(-(5 : ℝ))) := mul_le_mul_of_nonneg_right hCardI (by positivity)
    _ ≤ L n * (L n * L n^(-(5 : ℝ))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hL₂ hE₀) hL₀.le
    _ = _ := by
      rw [show L n * (L n * L n^(-(5 : ℝ))) = L n^(-(5 : ℝ)) * L n * L n by ring,
        ← Real.rpow_add_one hL₀.ne', ← Real.rpow_add_one hL₀.ne']
      norm_num

end QG.Scalar.Dynamics.Einstein
