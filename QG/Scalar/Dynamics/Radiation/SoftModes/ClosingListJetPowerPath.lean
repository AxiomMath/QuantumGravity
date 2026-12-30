import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPath

/-! Polynomial colour paths for an arbitrary fixed power-small strength. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- A fixed power-small strength absorbs any subpower coefficient. -/
theorem pulse_subpower_power (d : ℕ) (hd : 2 ≤ d) {F : ℝ → ℝ}
    (h : subpower atTop id F 0) :
    ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) →
      |F L| * |b| ≤ L^(-(8:ℝ)/d) := by
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h (8/(d:ℝ)) (div_pos (by norm_num) hd₀)]
    with L hL hF
  intro b hb
  simp only [id_eq, zero_add] at hF
  calc
    _ ≤ L^(8/(d:ℝ)) * L^(-(16:ℝ)/d) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hL)]
      congr 1
      ring

private theorem pulse_taylor_residual_power {L a C F b : ℝ} {d : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hC : 1 ≤ C) (hF : 1 ≤ F)
    (hCost : C*a*F^2 ≤ L)
    (h : a/L * (F*L*|b|) ≤ L^(-(8:ℝ)/d)) :
    C*(a/L)*(F*L*|b|)^2*(a/L * (F*L*|b|))^d ≤ L^(-(6:ℝ))*b^2 := by
  have hl := zero_lt_one.trans_le hL
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  calc
    _ = (C*a*F^2)*L*b^2*(a/L * (F*L*|b|))^d := by
      rw [mul_pow,sq_abs]
      field_simp
    _ ≤ L*L*b^2*(L^(-(8:ℝ)/d))^d := by gcongr
    _ = L^2*(L^(-(8:ℝ)/d))^d*b^2 := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hl.le, div_mul_cancel₀ _ hd₀, ← Real.rpow_natCast L 2,
        ← Real.rpow_add hl]
      norm_num

set_option maxHeartbeats 1200000 in
theorem pulseRegion_path_power (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) (w : SplittingWindows N c) (S : Sectors H)
    (q d : ℕ) (hd : 2 ≤ d) {F : ℝ} (hF : 1 ≤ F) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ G L ∧ ∀ {B}, PulseContacts P R ρ w S B →
        ∀ (i : Fin 2) {t b : ℝ}, |t| ≤ 1 → |b| ≤ L^(-(16:ℝ)/d) →
        ∀ {X₀ : Amp} (hX₀ : Amplitude X₀), (∀ k ∉ pulseRegion L q, X₀ k = 0) →
          normAmp X₀ ≤ F*L*|b| →
        ∃ X : IdealColourFinitePath (-1/c.hbar) t,
          PulseColourPath S c (pulseContactBlock S B (pulseIndices w L (q+d) i))
            L b (G L) (q+d) hX₀ X := by
  obtain ⟨C,hC,hTaylor⟩ := idealColourFinite_taylor_path d (by omega)
  obtain ⟨K,hK,hPrice⟩ := pulseIndices_norm P R hρ hρ₀ hρ₁ w S
  let a l := K*pulsePrefixPrice l (q+d)
  let G l := C*a l^2*F^3
  have ha : subpower atTop id a 0 :=
    radialSubpower_mul (radialSubpower_const K) (pulsePrefixPrice_subpower _)
  have hG : subpower atTop id G 0 := by
    simpa only [G,pow_two] using radialSubpower_mul
      (radialSubpower_mul (radialSubpower_const C) (radialSubpower_mul ha ha))
      (radialSubpower_const (F^3))
  refine ⟨G,hG,?_⟩
  filter_upwards [eventually_ge_atTop C,pulseWidth_eventually (q+d),
    pulse_subpower_power d hd (radialSubpower_mul ha (radialSubpower_const F)),
    (radialSubpower_mul (radialSubpower_mul (radialSubpower_const C) ha)
      (radialSubpower_const (F^2))) 1 zero_lt_one] with L hCL hSize hTiny hCost
  have hL := hC.trans hCL
  have hl := zero_lt_one.trans_le hL
  have hA : 1 ≤ a L := one_le_mul_of_one_le_of_one_le hK (pulsePrefixPrice_one hL _)
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ hA)) (one_le_pow₀ hF),?_⟩
  intro B hB i t b ht hb X₀ hX₀ hs hX
  let J := pulseIndices w L (q+d) i
  let A := pulseContactBlock S B J
  let I j := pulseRegion L (q+j)
  let Y := F*L*|b|
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hCL' : C*a L*F^2 ≤ L := by
    simp only [id_eq,zero_add,Real.rpow_one] at hCost
    exact (le_abs_self _).trans hCost
  have hSmall : a L / L * Y ≤ L^(-(8:ℝ)/d) := by
    rw [show a L / L * Y = a L * F * |b| by unfold Y; field_simp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans (hTiny hb)
  have hTaylorStep (j : ℕ) (hj : j < d) {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
      (su : ∀ k ∉ I j, u k = 0) (sv : ∀ k ∉ I j, v k = 0) :
      ∀ᵐ k ∂volume, k ∉ I (j+1) → idealColourVelocityPolar S c A hu hv k = 0 :=
    pulseRegion_polar hρ₀ hρ₁ hB hL (pulseRegion_size_mono hL
      (Nat.add_le_add_left hj.le q) hSize) J hu hv su sv
  obtain ⟨X,he,h₀,hSc,hSteps⟩ := hTaylor S c A (pulseContactBlock_self hB J)
    (hPrice hB hL hSize i) (show 0 ≤ a L/L by positivity) hY
    (hSmall.trans (Real.rpow_le_one_of_one_le_of_nonpos hL
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)))) ht I
    (fun i j h _ => pulseRegion_mono hL (Nat.add_le_add_left h q))
    (fun j _ => pulseRegion_measurable L (q+j))
    (show 0 < 1/(L*pulseWidth L^(q+d)) by positivity [pulseWidth_one hL])
    (show I d ⊆ {k | ‖k‖ ∈ Icc _ (pulseWidth L^(q+d)/L)} from Subset.rfl)
    hTaylorStep hX₀ hs hX
  refine ⟨X,he,h₀,hSc,fun s h => (hSteps s h).1,?_,?_,?_⟩
  · intro s h
    refine (hSteps s h).2.1.trans ?_
    have hCst : C*a L*F^2 ≤ G L :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_self_pow₀ hA (by decide : 2 ≠ 0))
        (zero_le_one.trans hC)) (pow_le_pow_right₀ hF (by decide : 2 ≤ 3))
        (by positivity) (by positivity)
    calc
      _ = C*a L*F^2*L*b^2 := by unfold Y a; rw [mul_pow,sq_abs]; field_simp
      _ ≤ _ := by gcongr
  · intro s h
    exact (hSteps s h).2.2.1.trans_eq (by unfold G Y a; field_simp)
  · intro s h
    exact (hSteps s h).2.2.2.trans (pulse_taylor_residual_power hd hL hA hC hF hCL' hSmall)

end QG.Scalar.Dynamics.Radiation
