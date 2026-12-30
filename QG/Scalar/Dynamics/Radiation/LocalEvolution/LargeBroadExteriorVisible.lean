import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadShellVisible

/-! The two annulus cases give the same exterior energy floor. A separate
pointwise estimate controls the square frequency omitted by the cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Laboratory (newtonColourBand)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private broad_commuting_event_support from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadShellVisible

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The dated shell preserves the leg cap and the exterior energy floor
when either the low-energy or high-energy additive test is a spectator. -/
theorem broad_exterior_visible {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {A}, NewtonColourWindows C (ramp c) (profile c) w A →
      ∀ {D : ℝ}, 0 ≤ D → ∀ i,
      let s := r (w.d+i)
      let ℓ := wickVertexDyadicStageLength (w.J i)
      let H := wickVertexDyadic_annulus s ℓ
      let S := w.datedShell completedSectors (A D) i
      ∀ {l d : ℝ}, 1 ≤ l → 0 ≤ d →
      (∀ p ∈ H, c.hbar*‖p‖ ≤ l^(-(53/100) : ℝ)) →
      ((∀ p ∈ H, (l^2)⁻¹ ≤ c.hbar*‖p‖) ∨ (∀ p ∈ H, c.hbar*‖p‖ < l^(-(19/10) : ℝ))) →
      ∀ {v : completedHilbert.E},
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (freeTotal c.hbar k).1 ∈ newtonColourBand d (1/2) ∧
        (∀ a, c.hbar*‖k a‖ ≤ l^(-(56/100) : ℝ)) ∧
        (∑ a, if c.hbar*‖k a‖ < l^(-(19/10) : ℝ) then c.hbar*‖k a‖ else 0) ≤ d/2000) →
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
        (freeTotal c.hbar k).1 ∈ newtonColourBand d 4) →
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
        (∀ a, c.hbar*‖k a‖ ≤ l^(-(53/100) : ℝ)) ∧
        199*d/200 ≤ ∑ a, if (l^2)⁻¹ ≤ c.hbar*‖k a‖ then c.hbar*‖k a‖ else 0 := by
  filter_upwards [broad_shell_spectator c C] with j₀ hSpectator
  intro W w hW hw A hA D hD i s ℓ H S l d hl hd hLeg hCase v hInput hOutput
  let e (p : Space3) := c.hbar * ‖p‖
  let a := (l^2)⁻¹
  let b := l^(-(19/10) : ℝ)
  let cap := l^(-(53/100) : ℝ)
  let low (z : ℝ) (p : Space3) := if e p < z then e p else 0
  let high (z : ℝ) (p : Space3) := if z ≤ e p then e p else 0
  have he : Measurable e := measurable_const.mul measurable_norm
  have heNonneg (p : Space3) : 0 ≤ e p := mul_nonneg c.quantum.le (norm_nonneg _)
  have hThreshold : a ≤ b := by
    dsimp only [a, b]
    rw [← Real.rpow_natCast l 2, ← Real.rpow_neg (zero_le_one.trans hl)]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hInputCap : l^(-(56/100) : ℝ) ≤ cap :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hSplit (z : ℝ) {m : ℕ} (k : Shell m) :
      (∑ a, low z (k a)) + (∑ a, high z (k a)) = (freeTotal c.hbar k).1 := by
    rw [← Finset.sum_add_distrib, freeTotal_time]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : e (k i) < z
    · simp only [low, high, ite_eq_left hi, ite_eq_right (not_le_of_gt hi), add_zero, e]
    · simp only [low, high, ite_eq_right hi, ite_eq_left (le_of_not_gt hi), zero_add, e]
  have hTransfer (f : Space3 → ℝ) (hf : Measurable f) (hfZero : ∀ p ∈ H, f p = 0)
      {V : Set ℝ} (hV : MeasurableSet V)
      (hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (∑ a, f (k a)) ∈ V) :
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
        (∑ a, f (k a)) ∈ V := by
    let J := sharpAdditiveObservable f hf
    exact broad_commuting_event_support S J hV
      (hSpectator hW hw hA hD i J f (fun _ => rfl) hfZero V hV) hIn
  have hCap : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
      ∀ i, e (k i) ≤ cap := by
    let count (p : Space3) := if cap < e p then (1 : ℝ) else 0
    have hCount : Measurable count :=
      measurable_const.ite (measurableSet_lt measurable_const he) measurable_const
    have hZero (p : Space3) (hp : p ∈ H) : count p = 0 :=
      ite_eq_right (not_lt_of_ge (hLeg p hp))
    have hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (∑ i, count (k i)) ∈ Iic (0 : ℝ) := by
      intro m
      filter_upwards [hInput m] with k hk hne
      change (∑ i, count (k i)) ≤ 0
      rw [Finset.sum_eq_zero fun i _ =>
        ite_eq_right (not_lt_of_ge (((hk hne).2.1 i).trans hInputCap))]
    intro m
    filter_upwards [hTransfer count hCount hZero measurableSet_Iic hIn m] with k hk hne i
    by_contra! hi
    have hCountNonneg (p : Space3) : 0 ≤ count p := by
      dsimp only [count]
      split <;> norm_num
    have hOne : 1 ≤ ∑ j, count (k j) :=
      (show (1 : ℝ) = count (k i) from (ite_eq_left hi).symm).le.trans
        (Finset.single_le_sum (fun j _ => hCountNonneg (k j)) (Finset.mem_univ i))
    have hTotal : (∑ j, count (k j)) ≤ 0 := hk hne
    linarith only [hOne, hTotal]
  have hExterior : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
      199*d/200 ≤ ∑ i, high a (k i) := by
    rcases hCase with hAbove | hBelow
    · have hZero (p : Space3) (hp : p ∈ H) : low a p = 0 :=
        ite_eq_right (not_lt_of_ge (hAbove p hp))
      have hMeas : Measurable (low a) :=
        he.ite (measurableSet_lt he measurable_const) measurable_const
      have hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
          (∑ i, low a (k i)) ∈ Iic (d/2000) := by
        intro m
        filter_upwards [hInput m] with k hk hne
        have hCompare : (∑ i, low a (k i)) ≤ ∑ i, low b (k i) := by
          apply Finset.sum_le_sum
          intro i _
          change (if e (k i) < a then e (k i) else 0) ≤ (if e (k i) < b then e (k i) else 0)
          by_cases hi : e (k i) < a
          · rw [ite_eq_left hi, ite_eq_left (hi.trans_le hThreshold)]
          · rw [ite_eq_right hi]
            split
            · exact heNonneg _
            · exact le_rfl
        exact hCompare.trans (hk hne).2.2
      intro m
      filter_upwards [hTransfer (low a) hMeas hZero measurableSet_Iic hIn m, hOutput m]
        with k hk hBand hne
      have hLow : (∑ i, low a (k i)) ≤ d/2000 := hk hne
      have hEnergy : d - 4*(d/1000) ≤ (freeTotal c.hbar k).1 := (hBand hne).1
      linarith only [hLow, hEnergy, hSplit a k, hd]
    · have hZero (p : Space3) (hp : p ∈ H) : high b p = 0 :=
        ite_eq_right (not_le_of_gt (hBelow p hp))
      have hMeas : Measurable (high b) :=
        he.ite (measurableSet_le measurable_const he) measurable_const
      have hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
          (∑ i, high b (k i)) ∈ Ici (199*d/200) := by
        intro m
        filter_upwards [hInput m] with k hk hne
        have hEnergy : d - (1/2)*(d/1000) ≤ (freeTotal c.hbar k).1 := (hk hne).1.1
        have hLow : (∑ i, low b (k i)) ≤ d/2000 := (hk hne).2.2
        change 199*d/200 ≤ ∑ i, high b (k i)
        linarith only [hLow, hEnergy, hSplit b k, hd]
      intro m
      filter_upwards [hTransfer (high b) hMeas hZero measurableSet_Ici hIn m] with k hk hne
      refine (show 199*d/200 ≤ ∑ i, high b (k i) from hk hne).trans ?_
      apply Finset.sum_le_sum
      intro i _
      change (if b ≤ e (k i) then e (k i) else 0) ≤ (if a ≤ e (k i) then e (k i) else 0)
      by_cases hi : b ≤ e (k i)
      · rw [ite_eq_left hi, ite_eq_left (hThreshold.trans hi)]
      · rw [ite_eq_right hi]
        split
        · exact heNonneg _
        · exact le_rfl
  intro m
  filter_upwards [hCap m, hExterior m] with k hk hE hne
  exact ⟨hk hne, hE hne⟩

/-- The removed legs cost at most one unit of the square-frequency
threshold, leaving the strict exterior square floor. -/
theorem broad_exterior_square (c : Constants) {l q : ℝ} (hl : 0 < l) (hq : 0 < q)
    (h : 4*l*(l^2)⁻¹ ≤ c.mass^2*q) {m : ℕ} (k : Shell m)
    (hE : (freeTotal c.hbar k).1 ≤ 4*l) (hs : 16*q < ∑ i, frequency c (k i)^2) :
    10*q < ∑ i, if (l^2)⁻¹ ≤ c.hbar*‖k i‖ then frequency c (k i)^2 else 0 := by
  let e (i : Fin m) := c.hbar*‖k i‖
  let a := (l^2)⁻¹
  let low (i : Fin m) := if e i < a then frequency c (k i)^2 else 0
  let high (i : Fin m) := if a ≤ e i then frequency c (k i)^2 else 0
  have hm : 0 < c.mass := mass_pos c
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hSplit : (∑ i, low i) + (∑ i, high i) = ∑ i, frequency c (k i)^2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : e i < a
    · simp only [low, high, ite_eq_left hi, ite_eq_right (not_le_of_gt hi), add_zero]
    · simp only [low, high, ite_eq_right hi, ite_eq_left (le_of_not_gt hi), zero_add]
  have hScaled : c.mass^2 * (∑ i, low i) ≤ a * (freeTotal c.hbar k).1 := by
    rw [freeTotal_time, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he : 0 ≤ e i := mul_nonneg c.quantum.le (norm_nonneg _)
    change c.mass^2 * (if e i < a then frequency c (k i)^2 else 0) ≤ a * e i
    by_cases hi : e i < a
    · rw [ite_eq_left hi, ← mul_pow, mass_mul_frequency]
      exact (show (e i)^2 ≤ a * e i from
        (pow_two (e i)).trans_le (mul_le_mul_of_nonneg_right hi.le he))
    · rw [ite_eq_right hi, mul_zero]
      exact mul_nonneg ha he
  have hLow : (∑ i, low i) ≤ q := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos hm 2)).mp
    calc
      _ ≤ a * (freeTotal c.hbar k).1 := hScaled
      _ ≤ a * (4*l) := mul_le_mul_of_nonneg_left hE ha
      _ ≤ c.mass^2*q := by simpa only [mul_comm a] using h
  change 10*q < ∑ i, high i
  linarith only [hLow, hSplit, hs, hq]

end QG.Scalar.Dynamics.Radiation
