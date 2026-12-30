import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerGenerator

/-! Both sides of the cutoff estimate along the undisplaced finite orbit. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral

variable {c : Constants} {x : Realized c} {N : ℕ}

private theorem pulseInner_reached_power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L K R D : ℝ} (hL : 0 < L) (hK : 0 ≤ K) {m : ℕ} {u : x.H.E}
    (hu : x.F.energy.graphBound m u (R^m*D))
    {U : ℝ → Unitary x.H x.H}
    (hFlow : RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy U m K)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    (S.fock (L*c.hbar)).energy.graphBound m (U t (S.scaling L u)) (K*(R^m*D)) := by
  obtain ⟨z,hz,hn⟩ := hu
  rw [hF] at hz
  have hScaled : Graph ((S.fock (L*c.hbar)).energy.power m) (S.scaling L u) (S.scaling L z) :=
    (rareReturn_ordered_scaledGraph S c hL m _ _).mpr (by simpa using hz)
  obtain ⟨a,ha,haN⟩ := hFlow t ht hScaled
  rw [LinearIsometryEquiv.norm_map] at haN
  exact ⟨a,ha,haN.trans (mul_le_mul_of_nonneg_left hn hK)⟩

private theorem pulseInner_reached_cut (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L K R D : ℝ} (hL : 0 < L) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hCap : R ≤ L^(181/200:ℝ)) (hD : 0 ≤ D)
    {p : ℕ} {u : x.H.E} (h₀ : x.F.energy.graphBound 0 u (R^0*D))
    (hu : x.F.energy.graphBound p u (R^p*D))
    {U : ℝ → Unitary x.H x.H}
    (hFlow : RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy U p K)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    let v := (S.scaling L).symm (U t (S.scaling L u))
    ‖v‖ ≤ K*D ∧
      (S.fock c.hbar).energy.graphBound p v (K*D*(L^(181/200:ℝ))^p) := by
  intro v
  constructor
  · obtain ⟨a,ha,haN⟩ := h₀
    rw [← (powerZero _ _ _).mp ha, pow_zero, one_mul] at haN
    simpa only [v,LinearIsometryEquiv.norm_map] using haN.trans (le_mul_of_one_le_left hD hK)
  · obtain ⟨z,hz,hn⟩ := pulseInner_reached_power S hF hL (zero_le_one.trans hK) hu hFlow ht
    refine ⟨_, (rareReturn_ordered_scaledGraph S c hL _ _ _).mp hz, ?_⟩
    rw [LinearIsometryEquiv.norm_map]
    exact hn.trans ((show K*(R^p*D) = K*D*R^p by ring).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hCap _)
        (mul_nonneg (zero_le_one.trans hK) hD)))

private theorem pulseInner_orbit_price {C K R D d G κ : ℝ}
    (hC : 1 ≤ C) (hK : 0 ≤ K) (hR : 1 ≤ R) (hD : 0 ≤ D) (hd : 0 ≤ d) :
    d * (K * (R * D)) + |κ| * (2 * (d * (K * D))) ≤
      (|G| + K*(1+2*|κ|)) * d * (C*(R^3 * D)) := by
  have hR₀ := zero_le_one.trans hR
  have hR₃ : R ≤ R^3 := le_self_pow₀ hR (by decide)
  calc
    _ ≤ d * (K * (R^3 * D)) + |κ| * (2 * (d * (K * (R^3 * D)))) := by
      have hB : D ≤ R^3 * D := le_mul_of_one_le_left hD (one_le_pow₀ hR)
      gcongr
    _ = (K*(1+2*|κ|)) * d * (R^3 * D) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg G)) hd)
      (le_mul_of_one_le_left (by positivity) hC) (by positivity) (by positivity)

set_option maxHeartbeats 1000000 in
/-- All colour positions, both directions and all compressions use the
same finite incident order. The discarded part is charged to the cubic
term, so the price of the quadratic term can vanish at zero strength. -/
theorem PulseColourApprox.orbit {S : Sectors x.H} {w : SplittingWindows N c}
    {U : Fin 2 → ℕ → ℕ → Op x.H}
    {T : ℕ → Fin 2 → (((S.fock c.hbar).energy.power 253).domain →ₗ[ℂ] x.H.E)}
    (h : PulseColourApprox S w U T) (hF : x.F = S.fock c.hbar)
    (A : ℕ → ℝ) {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hFlow : ∀ {L : ℝ}, 0 < L → ∀ i M k (m : ℕ), m ≤ pulseCutOrder 2 →
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy
        (idealColourFiniteGroup w S U i M k) m K) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ i {s : ℝ}, s ∈ Icc (-1:ℝ) 1 →
      ∀ {y}, PulseCentre c L A y → ∀ {X g : Amp}, X = dilate L (L • toAmp c y) →
      ∀ {r b G : ℝ}, PulseWickShift S c (T M i) L X g r (|G| * |b|) (L^(-(2:ℝ))) →
      ∀ {R D : ℝ}, 1 ≤ R → R ≤ 2*L^(1/100:ℝ) → 0 ≤ D →
      ∀ {u : x.H.E}, (∀ m ≤ pulseCutOrder 2, x.F.energy.graphBound m u (R^m*D)) →
      let H := |G| + K*(1+2*|-1/c.hbar|)
      IdealColourFiniteDefect S (idealColourFinitePrefix w S U i M k) (L*c.hbar) (-1/c.hbar)
        X g (idealColourFiniteGroup w S U i M k s (S.scaling L u)) r (H * |b|)
          (H * L^(-(2:ℝ)) * (C * (R^3*D))) := by
  have hp : 1 ≤ pulseCutOrder 2 := by unfold pulseCutOrder; omega
  filter_upwards [h.defect A 2, eventually_gt_atTop (0:ℝ),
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
      pulseInner_reached_power S hF hL₀ hK₀ (hu 1 hp) (hFlow hL₀ i M k 1 hp) hs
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
