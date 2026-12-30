import QG.Scalar.Dynamics.Einstein.Response.BroadBottom
import QG.Scalar.Dynamics.Einstein.Response.BroadLow
import QG.Scalar.Dynamics.Einstein.Response.BroadWindow
import QG.Scalar.Dynamics.Einstein.Response.PhaseDivided

/-! The broad low-band response from fitted values at two strengths. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c}

private theorem broad_residual_transfer (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D D₀ : ℝ → x.H.E → x.H.E) {L b t : ℝ} (hb : b ≠ 0) (ht : t ≠ 0)
    (v : x.H.E) :
    Canonical.residual w e s D L b v =
      Canonical.residual w e s D₀ L b v + (t/b) •
        (Canonical.residual w e s D L t v - Canonical.residual w e s D₀ L t v) := by
  have hDiff (a : ℝ) (ha : a ≠ 0) :
      Canonical.residual w e s D L a v - Canonical.residual w e s D₀ L a v =
      a⁻¹ • (D₀ L v - D L v) := by
    simp only [Canonical.residual, smul_sub, smul_smul, show (a^2)⁻¹*a = a⁻¹ by field_simp]
    abel
  rw [hDiff t ht, smul_smul, show t/b*t⁻¹ = b⁻¹ by field_simp, ← hDiff b hb]
  abel

/-- On the bottom band the residual at a smaller positive strength transfers
the actual derivative to the broad strength using only fitted values. -/
theorem response_broad_from_values_core (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E)
    (hD : ∀ L, 1 ≤ L → SlopeAt w s L (D L))
    {L b t C W M B p q : ℕ → ℝ} (hSmall : SmallSignal L b) (hSmallT : SmallSignal L t)
    (small : ℕ → Prop) (hTop : Tendsto B atTop atTop)
    (hWindow : ∀ᶠ n in atTop, 1 ≤ B n ∧ B n ≤ (L n)^(2/3 : ℝ) ∧
      C n ≤ Real.sqrt (B n) ∧ W n ≤ Real.sqrt (B n))
    (hCost : Tendsto (fun n => 3 * B n * (M n / L n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => (p n - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)))
    (hQT : Tendsto (fun n => (q n - t n * deriv (classicalResponsePhase e s) 0) / (t n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)))
    (hSlope : ∀ᶠ n in atTop, ∀ v y : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(9/10 : ℝ)) →
      Graph (x.F.energy.power 1) v y → ‖D (L n) v‖ ≤ C n * ‖y‖)
    (hFit : ∀ᶠ n in atTop, ¬small n → 0 < t n ∧ t n ≤ |b n| ∧ (t n)⁻¹ ≤ W n ∧ 0 ≤ M n ∧
      ∀ v : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ B n) →
        ‖quantumResponse w s (L n) (b n) v - cis (p n) • v‖ ≤ M n / L n * ‖v‖ ∧
        ‖quantumResponse w s (L n) (t n) v - cis (q n) • v‖ ≤ M n / L n * ‖v‖ ∧
        ‖quantumResponse w s (L n) 0 v - v‖ ≤ M n / L n * ‖v‖)
    (hAtT : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(2/3 : ℝ)) →
        Graph (x.F.energy.power (46/15)) v z →
        ‖Canonical.residual w e s D (L n) (t n) v‖ ≤ δ n * ‖z‖) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      (¬small n → ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(2/3 : ℝ)) →
        Graph (x.F.energy.power (46/15)) v z →
        ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖) := by
  obtain ⟨ε, hε, hAtT⟩ := hAtT
  let P := classicalResponsePhase e s
  let d : ℂ := Complex.I * (↑(deriv P 0) : ℂ)
  let D₀ : ℝ → x.H.E → x.H.E := fun _ v => d • v
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let g (a r : ℕ → ℝ) (n : ℕ) : ℂ := ((a n)^2)⁻¹ • (cis (r n) - 1 - a n • d)
  let price (a r : ℕ → ℝ) (n : ℕ) := ‖g a r n - k‖ + 3 * B n * (M n / L n)
  have hPrice (a r : ℕ → ℝ) (ha : SmallSignal L a)
      (hr : Tendsto (fun n => (r n - a n * deriv P 0) / (a n)^2)
        atTop (𝓝 (iteratedDeriv 2 P 0 / 2))) : Tendsto (price a r) atTop (𝓝 0) := by
    let Q (n : ℕ) := (r n - a n * deriv P 0) / (a n)^2
    have hNe : ∀ᶠ n in atTop, a n ≠ 0 := ha.2.eventually self_mem_nhdsWithin
    have hPhase : Tendsto (g a r) atTop (𝓝 k) := by
      refine (response_phase_divided e s a Q (ha.2.mono_right nhdsWithin_le_nhds) hr hNe).congr' ?_
      filter_upwards [hNe] with n hn
      have hRestore : a n * deriv P 0 + (a n)^2 * Q n = r n := by
        dsimp only [Q]
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hn)]
        ring
      change ((a n)^2)⁻¹ • (cis (a n * deriv P 0 + (a n)^2 * Q n) - 1 - a n • d) = g a r n
      rw [hRestore]
    have hScalar : Tendsto (fun n => ‖g a r n - k‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hPhase.sub (tendsto_const_nhds (x := k))).norm
    simpa only [add_zero] using hScalar.add hCost
  let δ (n : ℕ) := price b p n + (ε n + price t q n)
  let total (n : ℕ) := δ n + (3 + ‖k‖) / B n
  have hTail : Tendsto (fun n => (3 + ‖k‖) / B n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hTop).const_mul (3 + ‖k‖)
  have hTotal : Tendsto total atTop (𝓝 0) := by
    simpa only [add_zero] using ((hPrice b p hSmall hQ).add (hε.add (hPrice t q hSmallT hQT))).add hTail
  refine ⟨fun n => |total n|, by simpa only [abs_zero] using hTotal.abs, ?_⟩
  have hNonzero : ∀ᶠ n in atTop, b n ≠ 0 := hSmall.2.eventually self_mem_nhdsWithin
  filter_upwards [hSmall.1.eventually_ge_atTop (1 : ℝ), hNonzero, hWindow, hSlope, hFit, hAtT]
    with n hL hn hWin hSlopeN hFitN hTN
  refine ⟨abs_nonneg _, fun hs v z hv hz => ?_⟩
  obtain ⟨hB₁, hCap, hC, hW⟩ := hWin
  obtain ⟨ht₀, ht_le, htInv, hM₀, hFitted⟩ := hFitN hs
  obtain ⟨hε₀, hTN⟩ := hTN
  have hTStrength : |t n|⁻¹ ≤ Real.sqrt (B n) := by rw [abs_of_pos ht₀]; exact htInv.trans hW
  have hBStrength : |b n|⁻¹ ≤ Real.sqrt (B n) := by
    refine le_trans ?_ (htInv.trans hW)
    simpa only [one_div] using one_div_le_one_div_of_le ht₀ ht_le
  have hRatio : ‖t n / b n‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht₀]
    exact (div_le_iff₀ (abs_pos.mpr hn)).mpr (by simpa only [one_mul] using ht_le)
  have hE : 0 ≤ M n / L n := div_nonneg hM₀ (zero_le_one.trans hL)
  have hPrice₀ (a r : ℕ → ℝ) : 0 ≤ price a r n :=
    add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hB₁)) hE)
  have hδ₀ : 0 ≤ δ n := add_nonneg (hPrice₀ b p) (add_nonneg hε₀ (hPrice₀ t q))
  have hBottom (u y : x.H.E) (hu : ∀ᵐ r ∂x.F.energy.law u, r ≤ B n)
      (hy : Graph (x.F.energy.power (46/15)) u y) :
      ‖Canonical.residual w e s D (L n) (b n) u‖ ≤ δ n * ‖y‖ := by
    obtain ⟨hValue, hValueT, hZero⟩ := hFitted u hu
    have hNorm : ‖u‖ ≤ ‖y‖ := by
      obtain ⟨u₀, hu₀, hu₀N⟩ :=
        powerMono (freeOrbit x.F c.quantum).positive (by norm_num : (0 : ℝ) ≤ 46/15) hy
      rw [powerZero] at hu₀
      exact hu₀.symm ▸ hu₀N
    have hCompare (a r : ℕ → ℝ) (ha : a n ≠ 0) (hStrength : |a n|⁻¹ ≤ Real.sqrt (B n))
        (hVal : ‖quantumResponse w s (L n) (a n) u - cis (r n) • u‖ ≤ M n / L n * ‖u‖) :
        ‖Canonical.residual w e s D₀ (L n) (a n) u‖ ≤ price a r n * ‖y‖ := by
      refine (response_broad_bottom w e s D₀ u ha hB₁ hStrength (cis (r n)) 1 d hE hVal
        (by simpa only [one_smul] using hZero) ?_
        (show ‖g a r n - k‖ ≤ ‖g a r n - k‖ from le_rfl)).trans
        (mul_le_mul_of_nonneg_left hNorm (hPrice₀ a r))
      simpa only [D₀, sub_self, norm_zero] using mul_nonneg hE (norm_nonneg u)
    have hDiff : ‖Canonical.residual w e s D (L n) (t n) u -
        Canonical.residual w e s D₀ (L n) (t n) u‖ ≤ (ε n + price t q n) * ‖y‖ := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hTN u y (hu.mono fun _ hr => hr.trans hCap) hy)
        (hCompare t q ht₀.ne' hTStrength hValueT))
    rw [broad_residual_transfer w e s D D₀ hn ht₀.ne' u]
    dsimp only [δ]
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hCompare b p hn hBStrength hValue) ?_)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hDiff (norm_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity [hε₀, hPrice₀ t q]) hRatio)
  have hBroadSlope (u y : x.H.E) (hu : ∀ᵐ r ∂x.F.energy.law u, r ∈ Ioc (B n) ((L n)^(2/3 : ℝ)))
      (hy : Graph (x.F.energy.power 1) u y) :
      ‖D (L n) u‖ ≤ Real.sqrt (B n) * ‖y‖ := by
    have hPower := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (2/3 : ℝ) ≤ 9/10)
    exact (hSlopeN u y (hu.mono fun _ hr => hr.2.trans hPower) hy).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  exact (response_broad_low_graph w e s D hn (hD _ hL) hB₁ hBStrength hCap hδ₀ hBottom hBroadSlope hv hz).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

/-- The subpower price version of the broad comparison from fitted values. -/
theorem response_broad_from_values (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E)
    (hD : ∀ L, 1 ≤ L → SlopeAt w s L (D L))
    {L b t C W M B p q : ℕ → ℝ} (hSmall : SmallSignal L b) (hSmallT : SmallSignal L t)
    (small : ℕ → Prop) (hB : subpower atTop L B 0) (hTop : Tendsto B atTop atTop)
    (hWindow : ∀ᶠ n in atTop, 1 ≤ B n ∧ B n ≤ (L n)^(2/3 : ℝ) ∧
      C n ≤ Real.sqrt (B n) ∧ W n ≤ Real.sqrt (B n))
    (hM : subpower atTop L M 0)
    (hQ : Tendsto (fun n => (p n - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)))
    (hQT : Tendsto (fun n => (q n - t n * deriv (classicalResponsePhase e s) 0) / (t n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)))
    (hSlope : ∀ᶠ n in atTop, ∀ v y : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(9/10 : ℝ)) →
      Graph (x.F.energy.power 1) v y → ‖D (L n) v‖ ≤ C n * ‖y‖)
    (hFit : ∀ᶠ n in atTop, ¬small n → 0 < t n ∧ t n ≤ |b n| ∧ (t n)⁻¹ ≤ W n ∧ 0 ≤ M n ∧
      ∀ v : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ B n) →
        ‖quantumResponse w s (L n) (b n) v - cis (p n) • v‖ ≤ M n / L n * ‖v‖ ∧
        ‖quantumResponse w s (L n) (t n) v - cis (q n) • v‖ ≤ M n / L n * ‖v‖ ∧
        ‖quantumResponse w s (L n) 0 v - v‖ ≤ M n / L n * ‖v‖)
    (hAtT : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(2/3 : ℝ)) →
        Graph (x.F.energy.power (46/15)) v z →
        ‖Canonical.residual w e s D (L n) (t n) v‖ ≤ δ n * ‖z‖) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      (¬small n → ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(2/3 : ℝ)) →
        Graph (x.F.energy.power (46/15)) v z →
        ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖) :=
  response_broad_from_values_core w e s D hD hSmall hSmallT small hTop hWindow
    (response_broad_cost hSmall.1 hB hM) hQ hQT hSlope hFit hAtT

end QG.Scalar.Fields
