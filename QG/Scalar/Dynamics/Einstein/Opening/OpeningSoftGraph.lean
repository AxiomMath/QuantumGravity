import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoft

/-! The true-energy graph on the soft opening comparison column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Above the tiny-strength cutoff and below the selected opening radius,
the soft column has a first graph centered at the exact chart energy. -/
theorem opening_soft_graph {c : Constants} {x : Realized c} {F : Factors x} {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) {win : Canonical.RadialDelay.Windows}
    (hRadial : SoftParticlePrice F S win.stage) {η : ℝ} (hη : 0 < η) {m : ℕ}
    (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧ 0 < b k)
    {v : ℕ → x.H.E} (hv : ∀ n, ‖v n‖ = 1) (hSoft : OpeningSoft F S win L b u v) :
    ∃ ρ > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      (L n)^(η-1) < b n → b n ≤ openingRadius win ρ (L n) → ∃ y,
        Graph x.D.energy.operator (v n) y ∧
          ‖y - (L n * (einsteinChart c).energy (b n • u n)) • v n‖ ≤ ε * (L n * (b n)^2)/16 := by
  obtain ⟨ρ, y, A, hρ, hA, hParticle, hScalar⟩ := OpeningSoft.price z hL hb hu hSoft hRadial
  let a (n : ℕ) := normAmp (y n)^2
  let E (n : ℕ) := (einsteinChart c).energy (b n • u n)
  let R (n : ℕ) := (L n)^(η-1) < b n ∧ b n ≤ openingRadius win ρ (L n)
  obtain ⟨T, hT, charge⟩ := charge_scaled_subpower F S hF L b A hL hA y y a v R (by
    filter_upwards [hL.eventually_ge_atTop (1:ℝ), hParticle] with n hLn hPrice hRange
    have hFloor : (L n)⁻¹ ≤ b n := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hLn (by linarith only [hη] : (-1:ℝ) ≤ η-1)).trans
        hRange.1.le
    exact ⟨hLn, hFloor, hPrice hFloor hRange.2⟩)
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε
  let δ := ε/32
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hη₂ : 0 < η/2 := div_pos hη (by norm_num)
  have hDecay : Tendsto (fun n => (L n)^(-(η/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη₂).comp hL
  filter_upwards [hL.eventually_ge_atTop (1:ℝ), hT (η/2) hη₂, hScalar δ hδ, charge,
    hDecay.eventually_le_const hδ] with n hLn hPrice hFit hGraph hSmall
  intro hAbove hBelow
  have hL₀ := zero_lt_one.trans_le hLn
  have hBn := (hu n).2.2
  have hAbs : T n ≤ (L n)^(η/2) := (le_abs_self _).trans (by simpa only [zero_add] using hPrice)
  have hStrength : (L n)^η ≤ L n * b n := calc
    _ = (L n)^(1:ℝ) * (L n)^(η-1) := by
      rw [← Real.rpow_add hL₀, show 1 + (η-1) = η by ring]
    _ = L n * (L n)^(η-1) := by rw [Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hAbove.le hL₀.le
  have hCost : T n * b n ≤ L n * (δ * (b n)^2) := calc
    _ ≤ (L n)^(η/2) * b n := mul_le_mul_of_nonneg_right hAbs hBn.le
    _ = (L n)^(-(η/2)) * ((L n)^η * b n) := by
      rw [← mul_assoc, ← Real.rpow_add hL₀, show -(η/2) + η = η/2 by ring]
    _ ≤ δ * ((L n * b n) * b n) :=
      mul_le_mul hSmall (mul_le_mul_of_nonneg_right hStrength hBn.le) (by positivity) hδ.le
    _ = _ := by ring
  obtain ⟨g, hg, hgN⟩ := hGraph ⟨hAbove, hBelow⟩ 0
  change Graph x.D.energy.operator (v n) g at hg
  change ‖g - (L n * a n) • v n‖ ≤ T n * b n at hgN
  have hShift : ‖(L n * a n) • v n - (L n * E n) • v n‖ ≤ L n * (δ * (b n)^2) := by
    rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL₀,
      hv n, mul_one]
    exact mul_le_mul_of_nonneg_left hFit hL₀.le
  refine ⟨g, hg, ?_⟩
  change ‖g - (L n * E n) • v n‖ ≤ _
  calc
    _ = ‖(g - (L n * a n) • v n) + ((L n * a n) • v n - (L n * E n) • v n)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖g - (L n * a n) • v n‖ + ‖(L n * a n) • v n - (L n * E n) • v n‖ := norm_add_le _ _
    _ ≤ L n * (δ * (b n)^2) + L n * (δ * (b n)^2) := add_le_add (hgN.trans hCost) hShift
    _ = _ := by dsimp only [δ]; ring

end QG.Scalar.Dynamics.Einstein
