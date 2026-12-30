import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerDefect
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerOrbit

/-! The finite signed reference orbit with the incident order fixed before the flow price. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private pulseInner_reached_power pulseInner_reached_cut pulseInner_orbit_price
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerOrbit

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ}

set_option maxHeartbeats 1000000 in
/-- All colour positions, both directions and all compressions use the
same finite incident order. The discarded part is charged to the cubic
term, so the price of the quadratic term can vanish at zero strength. -/
theorem PulseColourApproxPower.orbit {S : Sectors x.H} {w : SplittingWindows N c}
    {U : Fin 2 → ℕ → ℕ → Op x.H}
    {T : ℕ → Fin 2 → (((S.fock c.hbar).energy.power 253).domain →ₗ[ℂ] x.H.E)}
    {δ : ℝ} (h : PulseColourApproxPower S w U T δ) (hF : x.F = S.fock c.hbar)
    (A : ℕ → ℝ) :
    ∃ p : ℕ, 3 ≤ p ∧ ∀ {C K : ℝ}, 1 ≤ C → 1 ≤ K →
    ( ∀ {L : ℝ}, 0 < L → ∀ i M k (m : ℕ), m ≤ p →
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy
        (idealColourFiniteGroup w S U i M k) m K) →
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ i {s : ℝ}, s ∈ Icc (-1:ℝ) 1 →
      ∀ {y}, MovingPowerCentre c L A δ y → ∀ {X g : Amp}, X = dilate L (L • toAmp c y) →
      ∀ {r b G : ℝ}, PulseWickShift S c (T M i) L X g r (|G| * |b|) (L^(-(2:ℝ))) →
      ∀ {R D : ℝ}, 1 ≤ R → R ≤ 2*L^(1/100:ℝ) → 0 ≤ D →
      ∀ {u : x.H.E}, (∀ m ≤ p, x.F.energy.graphBound m u (R^m*D)) →
      let H := |G| + K*(1+2*|-1/c.hbar|)
      IdealColourFiniteDefect S (idealColourFinitePrefix w S U i M k) (L*c.hbar) (-1/c.hbar)
        X g (idealColourFiniteGroup w S U i M k s (S.scaling L u)) r (H * |b|)
          (H * L^(-(2:ℝ)) * (C * (R^3*D))) := by
  obtain ⟨p,hp,hDefect⟩ := h.defect A 2
  refine ⟨p,hp,?_⟩
  intro C K hC hK hFlow
  have hp₁ : 1 ≤ p := (by decide : 1 ≤ 3).trans hp
  filter_upwards [hDefect, eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 179/200)).eventually_ge_atTop 2] with L hL hL₀ hScale
  intro M
  filter_upwards [hL M] with k hk
  intro i s hs y hy X g hX r b G hShift R D hR hR' hD u hu H
  let V := idealColourFiniteGroup w S U i M k
  have hK₀ := zero_le_one.trans hK
  have hCap : R ≤ L^(181/200:ℝ) := hR'.trans ((mul_le_mul_of_nonneg_right hScale
    (Real.rpow_nonneg hL₀.le (1/100))).trans_eq (by rw [← Real.rpow_add hL₀]; norm_num))
  obtain ⟨hv,hTop⟩ := pulseInner_reached_cut S hF hL₀ hK hR hCap hD
    (by simpa only [Nat.cast_zero] using hu 0 (Nat.zero_le _))
    (hu _ le_rfl) (hFlow hL₀ i M k _ le_rfl) hs
  have h₁ : (S.fock (L*c.hbar)).energy.graphBound 1 (V s (S.scaling L u)) (K*(R*D)) := by
    simpa only [Nat.cast_one,pow_one] using
      pulseInner_reached_power S hF hL₀ hK₀ (hu 1 hp₁) (hFlow hL₀ i M k 1 hp₁) hs
  have hRate := hk i hv hTop hy (g := g) hX (r := r) (Q := |G| * |b|) (B₁ := K*(R*D))
    (Real.rpow_nonneg hL₀.le (-(2:ℝ)))
  rw [LinearIsometryEquiv.apply_symm_apply] at hRate
  intro z a hz ha
  obtain ⟨q,e,hEq,hq,he⟩ := hRate h₁ hShift hz ha
  refine ⟨q,e,hEq,hq.trans ?_, he.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ K*(1+2*|-1/c.hbar|))) (abs_nonneg b)) (norm_nonneg _)
  · simpa only [Nat.cast_ofNat] using
      pulseInner_orbit_price (G := G) (κ := -1/c.hbar) hC hK₀ hR hD
        (Real.rpow_nonneg hL₀.le (-(2:ℝ)))

end QG.Scalar.Dynamics.Radiation
