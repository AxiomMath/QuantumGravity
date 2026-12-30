import QG.Canonical.RadialDelay

/-! Three separated fast energies exclude the two-cluster window. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Canonical.RadialDelay

set_option maxHeartbeats 900000 in
/-- At quadratic occupation and linear total energy, the fast-leg threshold
is below each of three separated selected energies. The selected legs
cannot all lie in the two shrinking clusters of the radial window. -/
theorem newton_window_gap (c : Constants) (W : Windows) {b C : ℝ}
    (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℕ} {k : Shell n},
      b * L ≤ energy c k → energy c k ≤ C * L → b * L^2 ≤ (n : ℝ) →
      ∀ j : Fin 3 → Fin n,
        (∀ i, b ≤ L * legEnergy c (k (j i))) →
        (∀ i l, i ≠ l → b ≤ |L * legEnergy c (k (j i)) - L * legEnergy c (k (j l))|) →
        k ∉ windowSet c W n := by
  classical
  have hDecay : Tendsto (fun x : ℝ => Real.exp (-Real.sqrt (Real.log x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hDecay.eventually_lt_const (show 0 < b * Real.sqrt b from mul_pos hb (Real.sqrt_pos.2 hb)))
  have hLinear : Tendsto (fun L : ℝ => b * L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  have hOccupation : Tendsto (fun L : ℝ => b * L^2) atTop atTop := by
    simpa only [Real.rpow_two, Function.comp_def] using
      hLinear.comp (tendsto_rpow_atTop (by norm_num : 0 < (2 : ℝ)))
  have hRadius := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hLinear
  filter_upwards [eventually_gt_atTop (0 : ℝ), hOccupation.eventually_ge_atTop (max N (W.fastStart : ℝ)),
    hRadius.eventually_lt_const (show 0 < b^2 / C / 2 by positivity)] with L hL hLarge hSmall
  intro n k hElo hEhi hn j hLeg hSep hWindow
  let E := energy c k
  let q (i : Fin 3) := (n : ℝ) * legEnergy c (k (j i)) / E
  have hE : 0 < E := (mul_pos hb hL).trans_le hElo
  have hStart : W.fastStart ≤ n :=
    Nat.cast_le.mp ((le_max_right N (W.fastStart : ℝ)).trans (hLarge.trans hn))
  have hLog := hN (n : ℝ) ((le_max_left N (W.fastStart : ℝ)).trans (hLarge.trans hn))
  have hSpacing : spacing n ≤ (Real.sqrt b * L)⁻¹ := by
    unfold spacing
    calc
      _ ≤ (b * L^2) ^ (-(1/2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hn (by norm_num)
      _ = _ := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hb.le,
          Real.sqrt_sq hL.le]
  have hjFast (i : Fin 3) : j i ∈ fastLegs c W k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [fast, ite_eq_right (not_lt_of_ge hStart)]
    calc
      _ ≤ (Real.sqrt b * L)⁻¹ * Real.exp (-Real.sqrt (Real.log n)) :=
        mul_le_mul_of_nonneg_right hSpacing (Real.exp_nonneg _)
      _ ≤ (Real.sqrt b * L)⁻¹ * (b * Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hLog.le (by positivity)
      _ = b / L := by field_simp [hL.ne', (Real.sqrt_pos.2 hb).ne']
      _ ≤ _ := (div_le_iff₀ hL).2 (by simpa only [mul_comm] using hLeg i)

  obtain ⟨_, _, _, _, ⟨b₁, b₂, _, _, hCluster⟩, _⟩ := hWindow
  let δ := E ^ (-(1/2 : ℝ))
  let center : Fin 2 → ℝ := ![b₁, b₂]
  let label (i : Fin 3) : Fin 2 := if |q i - b₁| ≤ δ then 0 else 1
  have hCenter (i : Fin 3) : |q i - center (label i)| ≤ δ := by
    by_cases hi : |q i - b₁| ≤ δ
    · simp [label, center, hi]
    · have hNear : min |q i - b₁| |q i - b₂| ≤ δ := hCluster _ (hjFast i)
      have hi₂ := (min_le_iff.mp hNear).resolve_left hi
      simpa [label, center, hi] using hi₂
  have hNoninjective : ¬ Function.Injective label := by
    intro hinj
    have hCard := Fintype.card_le_of_injective label hinj
    norm_num at hCard
  obtain ⟨i, l, hSame, hil⟩ := Function.not_injective_iff.mp hNoninjective
  have hSpan : |q i - q l| ≤ 2 * δ := by
    let a := center (label l)
    have hi : |q i - a| ≤ δ := by simpa only [a, hSame] using hCenter i
    have hl : |q l - a| ≤ δ := hCenter l
    calc
      _ = |(q i - a) + (a - q l)| := by rw [sub_add_sub_cancel]
      _ ≤ |q i - a| + |q l - a| := by
        simpa only [abs_sub_comm a (q l)] using abs_add_le (q i - a) (a - q l)
      _ ≤ _ := by linarith

  have hScale : b / C ≤ (n : ℝ) / (E * L) := by
    apply (div_le_div_iff₀ hC (mul_pos hE hL)).2
    calc
      _ ≤ b * ((C * L) * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEhi hL.le) hb.le
      _ = C * (b * L^2) := by ring
      _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left hn hC.le
      _ = _ := mul_comm _ _
  have hEq : q i - q l = (n : ℝ) / (E * L) *
      (L * legEnergy c (k (j i)) - L * legEnergy c (k (j l))) := by
    dsimp only [q]
    field_simp [hL.ne', hE.ne']
  have hLower : b^2 / C ≤ |q i - q l| := by
    rw [hEq, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) / (E * L) by positivity)]
    calc
      _ = b / C * b := by ring
      _ ≤ _ := mul_le_mul hScale (hSep i l hil) hb.le (by positivity)
  have hSmallRadius : δ < b^2 / C / 2 :=
    (Real.rpow_le_rpow_of_nonpos (mul_pos hb hL) hElo (by norm_num)).trans_lt hSmall
  linarith

end QG.Scalar.Fields
