import QG.Scalar.Scattering.DatedPackets.DatedGapSymmetry
import QG.Scalar.Scattering.DatedPackets.DatedFlightPlateau
import QG.Scalar.Scattering.DatedPackets.DatedColourPrefix

/-! Pass the spectator factorization on the scheduled shells to a dated colour generator. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice

/-- The spectator factorization on plateau shells passes to the dated
colour generator on sufficiently low exact-count power vectors. The
free-energy threshold is uniform in the two amplitudes at fixed count. -/
theorem datedGap_limit {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    {x : Realized c} {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    {i : Fin 2} {U : ℕ → Op x.H} {G : Spectrum x.H}
    (hU : w.DatedWindow C (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c) S U)
    (hLimit : w.DatedLimit x S i U G) (m : ℕ)
    (hShell : ∀ n, (∀ a ≤ m, w.F n a = 1) → ∀ f g, Amplitude f → Amplitude g →
      let P := (S.fock c.hbar).energy.P (Iic ((2*w.C₁+1)*((1 : ℕ)+1 : ℝ)))
      P (datedGapPower S (2+m) f) = datedGapPower S (2+m) f →
      P (datedGapPower S (1+m) g) = datedGapPower S (1+m) g →
      P (datedGapPower S 2 f) = datedGapPower S 2 f →
      P (datedGapPower S 1 g) = datedGapPower S 1 g →
      ⟪datedGapPower S (2+m) f, w.datedShell S U n (datedGapPower S (1+m) g)⟫_ℂ =
        ⟪datedGapPower S m f, datedGapPower S m g⟫_ℂ *
          ⟪datedGapPower S 2 f, w.datedShell S U n (datedGapPower S 1 g)⟫_ℂ) :
    ∀ᶠ L : ℝ in atTop, ∀ f g, Amplitude f → Amplitude g →
      boundedEnergy x (c.hbar * (1/L)) (datedGapPower S (2+m) f) →
      boundedEnergy x (c.hbar * (1/L)) (datedGapPower S (1+m) g) →
      boundedEnergy x (c.hbar * (1/L)) (datedGapPower S 2 f) →
      boundedEnergy x (c.hbar * (1/L)) (datedGapPower S 1 g) →
      ⟪datedGapPower S (2+m) f, datedColourApply G (datedGapPower S (1+m) g)⟫_ℂ =
        ⟪datedGapPower S m f, datedGapPower S m g⟫_ℂ *
          ⟪datedGapPower S 2 f, datedColourApply G (datedGapPower S 1 g)⟫_ℂ := by
  obtain ⟨n₀, hPlateau⟩ := eventually_atTop.mp (datedFlight_plateau_eventually h m)
  let radius (n : ℕ) := (2 : ℝ) ^ (w.d+n)
  let width (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let B := (2*w.C₁+1)*((1 : ℕ)+1 : ℝ)
  let power := datedGapPower S
  have hEarly : ∀ᶠ L : ℝ in atTop, ∀ n ∈ Finset.range n₀, 24 * radius n * width n < L :=
    (eventually_all_finset _).mpr fun n _ => eventually_gt_atTop (24 * radius n * width n)
  filter_upwards [hLimit (1+m), hLimit 1, hEarly, eventually_ge_atTop (1 : ℝ)]
    with L hLarge hSmall hEarlyL hL f g hf hg hfLarge hgLarge hfSmall hgSmall
  have hEnergy : c.hbar * (1/L) ≤ B := by
    have hLow : c.hbar * (1/L) ≤ c.hbar := by
      simpa only [div_one, mul_one] using
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le zero_lt_one hL) c.quantum.le
    apply hLow.trans
    dsimp only [B]
    push_cast
    linarith [w.energy, c.quantum]
  have hFix {v : x.H.E} (hv : boundedEnergy x (c.hbar * (1/L)) v) :
      (S.fock c.hbar).energy.P (Iic B) v = v := by
    have hv' := boundedEnergy_mono hEnergy hv
    rwa [boundedEnergy, hF] at hv'
  have hZero (n : ℕ) (hn : n < n₀) (v : x.H.E)
      (hv : boundedEnergy x (c.hbar * (1/L)) v) : w.datedShell S U n v = 0 := by
    rw [boundedEnergy, hF] at hv
    have hr : 0 < radius n := pow_pos (by norm_num) _
    have hw : 1 ≤ width n := (colour_length (w.stage n).1 (w.stage n).2).1
    exact datedColour_floor C c (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c)
      hr hw (w.I n) (w.meets n) S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n)
      B (w.C₁ / radius n) (w.C₂ / (radius n)^2) (U n) (hU n)
      (zero_lt_one.trans_le hL) v hv (hEarlyL n (Finset.mem_range.mpr hn))
  let spectator := ⟪power m f, power m g⟫_ℂ
  have hMatrix (n : ℕ) :
      ⟪power (2+m) f, w.datedShell S U n (power (1+m) g)⟫_ℂ =
        spectator * ⟪power 2 f, w.datedShell S U n (power 1 g)⟫_ℂ := by
    by_cases hn : n₀ ≤ n
    · exact hShell n (fun a ha => (hPlateau n hn a ha).2) f g hf hg
        (hFix hfLarge) (hFix hgLarge) (hFix hfSmall) (hFix hgSmall)
    · have hn' : n < n₀ := Nat.lt_of_not_ge hn
      rw [hZero n hn' _ hgLarge, hZero n hn' _ hgSmall, inner_zero_right, inner_zero_right, mul_zero]
  let A (M : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U n
  have hPrefix (M : ℕ) :
      ⟪power (2+m) f, A M (power (1+m) g)⟫_ℂ =
        spectator * ⟪power 2 f, A M (power 1 g)⟫_ℂ := by
    simp only [A, sum_apply, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => hMatrix n
  have hLow (n : ℕ) (a : Amp) : power n a ∈ orderedLow S n := by
    apply orderedLow_of_count S le_rfl
    change orderedCount S n (orderedCount S n (S.expVec a)) = orderedCount S n (S.expVec a)
    rw [orderedCount_count, ite_eq_left rfl]
  have hLargeLimit := (tendsto_const_nhds (x := power (2+m) f)).inner (𝕜 := ℂ)
    (hLarge (power (1+m) g) (hLow (1+m) g) hgLarge)
  have hSmallLimit := (tendsto_const_nhds (x := power 2 f)).inner (𝕜 := ℂ)
    (hSmall (power 1 g) (hLow 1 g) hgSmall)
  exact tendsto_nhds_unique_of_eventuallyEq hLargeLimit (hSmallLimit.const_mul spectator)
    (Eventually.of_forall hPrefix)

end QG.Scalar.Scattering
