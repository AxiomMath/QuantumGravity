import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWindow

/-! Support of the opening shell under interval energy caps. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Canonical.RadialDelay
open Radiation (broad_window_interval)
open private broad_window_leg_nonneg broad_window_leg_scale broad_window_sum
  from QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWindow

set_option autoImplicit false

/-- Interval caps exclude both radial tests and force at least five legs
on the opening shell. -/
theorem opening_interval_support (c : Constants) (W : Windows) (start : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (T : Finset (Set ℝ))
    (hT : ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi - lo ≤ δ → ∃ s ∈ T, Icc lo hi ⊆ s) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℕ} {k : Shell n},
      L^(199/200 : ℝ) ≤ energy c k → energy c k ≤ L^(101/100 : ℝ) →
      (∀ s ∈ T, (∑ j, s.indicator id (legEnergy c (L • k j))) ≤ L * energy c k / 8) →
      k ∉ windowSet c W n ∧ ¬Canonical.CellRegion.carrier c W start k ∧ 5 ≤ n := by
  filter_upwards [broad_window_interval c W start, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2/5)).eventually_le_const hδ]
    with L hWindow hL hWidth
  intro n k hLow hHigh hCap
  let r (i : Fin n) := legEnergy c (L • k i)
  have hr (i : Fin n) : 0 ≤ r i := broad_window_leg_nonneg c _
  have hPos : 0 < L * energy c k := mul_pos hL ((Real.rpow_pos_of_pos hL _).trans_le hLow)
  have hOutside : ¬(k ∈ windowSet c W n ∨ Canonical.CellRegion.carrier c W start k) := by
    intro hHit
    obtain ⟨lo, hi, hlo, hle, _, hSpan, hMass⟩ := hWindow hLow hHigh hHit
    obtain ⟨s, hs, hSub⟩ := hT lo hi hlo hle (hSpan.trans (by simpa only [neg_div] using hWidth))
    have hMono : (∑ i, (Icc lo hi).indicator id (r i)) ≤ ∑ i, s.indicator id (r i) :=
      Finset.sum_le_sum fun i _ => indicator_le_indicator_apply_of_subset hSub (hr i)
    have hBound := hMass.trans (hMono.trans (hCap s hs))
    linarith only [hBound, hPos]
  have hLeg (i : Fin n) : r i ≤ L * energy c k / 8 := by
    obtain ⟨s, hs, hSub⟩ := hT (r i) (r i) (hr i) le_rfl (by rw [sub_self]; exact hδ.le)
    have hi : r i ∈ s := hSub ⟨le_rfl, le_rfl⟩
    calc
      r i = s.indicator id (r i) := (indicator_of_mem hi id).symm
      _ ≤ ∑ j, s.indicator id (r j) :=
        Finset.single_le_sum (f := fun j => s.indicator id (r j))
          (fun j _ => indicator_apply_nonneg fun _ => hr j) (Finset.mem_univ i)
      _ ≤ _ := hCap s hs
  have hCapPos : 0 < L * energy c k / 8 := div_pos hPos (by norm_num)
  have hCount : (8 : ℝ) ≤ n := by
    apply (mul_le_mul_iff_right₀ hCapPos).mp
    calc
      _ = L * energy c k := by ring
      _ = ∑ i, r i := by
        simp only [r, broad_window_leg_scale c hL.le, ← Finset.mul_sum, broad_window_sum]
      _ ≤ ∑ _ : Fin n, L * energy c k / 8 := Finset.sum_le_sum fun i _ => hLeg i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_comm _ _
  have hn : 8 ≤ n := by exact_mod_cast hCount
  exact ⟨fun h => hOutside (.inl h), fun h => hOutside (.inr h), (by decide : 5 ≤ 8).trans hn⟩

end QG.Scalar.Dynamics.Einstein
