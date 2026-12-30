import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionScale
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylor
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShift

/-! The polynomial on each signed colour in laboratory coordinates.
Increasing the prefix does not change the path or its action. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {c : Constants} {N : ℕ} {H : Hilbert} {L t b : ℝ}

/-- Uniformly for the two signs. The first nonlinear coefficient is
taken at the entering displacement. -/
structure PulseColourPath (S : Sectors H) (c : Constants) (A : Op H)
    (L b G : ℝ) (q : ℕ) {X₀ : Amp} (hX₀ : Amplitude X₀)
    (X : IdealColourFinitePath (-1/c.hbar) t) : Prop where
  entry : X.centre 0 = X₀
  initial : X.action 0 = 0
  scalar : ∀ s, X.scalar s = (idealColourSymbol S A (X.centre s) (X.centre s)).re
  support : ∀ s ∈ uIcc 0 t, ∀ k ∉ pulseRegion L q, X.centre s k = 0 ∧ X.velocity s k = 0
  change : ∀ s ∈ uIcc 0 t, normAmp (X.centre s - X₀) ≤ G*L*b^2
  jet : ∀ s ∈ uIcc 0 t,
    normAmp (X.centre s - X₀ - s • idealColourVelocity S c A hX₀) ≤ G*L*|b|^3
  defect : ∀ s ∈ uIcc 0 t,
    normAmp (idealColourVelocity S c A (X.amplitude s) - X.velocity s) ≤ L^(-(6:ℝ))*b^2

private theorem pulse_taylor_residual {L a C F b : ℝ} (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hC : 1 ≤ C) (hF : 1 ≤ F)
    (hCost : C*a*F^2 ≤ L)
    (h : a/L * (F*L*|b|) ≤ L^(-1/4:ℝ)) :
    C*(a/L)*(F*L*|b|)^2*(a/L * (F*L*|b|))^32 ≤ L^(-(6:ℝ))*b^2 := by
  have hl := zero_lt_one.trans_le hL
  calc
    _ = (C*a*F^2)*L*b^2*(a/L * (F*L*|b|))^32 := by
      rw [mul_pow,sq_abs]
      field_simp
    _ ≤ L*L*b^2*(L^(-1/4:ℝ))^32 := by gcongr
    _ = L^2*(L^(-1/4:ℝ))^32*b^2 := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hl.le,← Real.rpow_natCast L 2,← Real.rpow_add hl]
      norm_num

set_option maxHeartbeats 1200000 in
theorem pulseRegion_path (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) (w : SplittingWindows N c) (S : Sectors H)
    (q : ℕ) {D F : ℝ} (hD : 0 ≤ D) (hF : 1 ≤ F) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ G L ∧ ∀ {B}, PulseContacts P R ρ w S B →
        ∀ (i : Fin 2) {t b : ℝ}, |t| ≤ 1 → L*b^2 ≤ D →
        ∀ {X₀ : Amp} (hX₀ : Amplitude X₀), (∀ k ∉ pulseRegion L q, X₀ k = 0) →
          normAmp X₀ ≤ F*L*|b| →
        ∃ X : IdealColourFinitePath (-1/c.hbar) t,
          PulseColourPath S c (pulseContactBlock S B (pulseIndices w L (q+32) i))
            L b (G L) (q+32) hX₀ X := by
  obtain ⟨C,hC,hTaylor⟩ := idealColourFinite_taylor_path 32 (by decide)
  obtain ⟨K,hK,hPrice⟩ := pulseIndices_norm P R hρ hρ₀ hρ₁ w S
  let a l := K*pulsePrefixPrice l (q+32)
  let G l := C*a l^2*F^3
  have ha : subpower atTop id a 0 :=
    radialSubpower_mul (radialSubpower_const K) (pulsePrefixPrice_subpower _)
  have hG : subpower atTop id G 0 := by
    simpa only [G,pow_two] using radialSubpower_mul
      (radialSubpower_mul (radialSubpower_const C) (radialSubpower_mul ha ha))
      (radialSubpower_const (F^3))
  refine ⟨G,hG,?_⟩
  filter_upwards [eventually_ge_atTop C,pulseWidth_eventually (q+32),
    pulse_subpower_small (radialSubpower_mul ha (radialSubpower_const F)) hD,
    (radialSubpower_mul (radialSubpower_mul (radialSubpower_const C) ha)
      (radialSubpower_const (F^2))) 1 zero_lt_one] with L hCL hSize hTiny hCost
  have hL := hC.trans hCL
  have hl := zero_lt_one.trans_le hL
  have hA : 1 ≤ a L := one_le_mul_of_one_le_of_one_le hK (pulsePrefixPrice_one hL _)
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ hA)) (one_le_pow₀ hF),?_⟩
  intro B hB i t b ht hb X₀ hX₀ hs hX
  let J := pulseIndices w L (q+32) i
  let A := pulseContactBlock S B J
  let I j := pulseRegion L (q+j)
  let Y := F*L*|b|
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hCL' : C*a L*F^2 ≤ L := by
    simp only [id_eq,zero_add,Real.rpow_one] at hCost
    exact (le_abs_self _).trans hCost
  have hSmall : a L / L * Y ≤ L^(-1/4:ℝ) := by
    rw [show a L / L * Y = a L * F * |b| by unfold Y; field_simp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans (hTiny hb)
  have hTaylorStep (j : ℕ) (hj : j < 32) {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
      (su : ∀ k ∉ I j, u k = 0) (sv : ∀ k ∉ I j, v k = 0) :
      ∀ᵐ k ∂volume, k ∉ I (j+1) → idealColourVelocityPolar S c A hu hv k = 0 :=
    pulseRegion_polar hρ₀ hρ₁ hB hL (pulseRegion_size_mono hL
      (Nat.add_le_add_left hj.le q) hSize) J hu hv su sv
  obtain ⟨X,he,h₀,hSc,hSteps⟩ := hTaylor S c A (pulseContactBlock_self hB J)
    (hPrice hB hL hSize i) (show 0 ≤ a L/L by positivity) hY
    (hSmall.trans (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))) ht I
    (fun i j h _ => pulseRegion_mono hL (Nat.add_le_add_left h q))
    (fun j _ => pulseRegion_measurable L (q+j))
    (show 0 < 1/(L*pulseWidth L^(q+32)) by positivity [pulseWidth_one hL])
    (show I 32 ⊆ {k | ‖k‖ ∈ Icc _ (pulseWidth L^(q+32)/L)} from Subset.rfl)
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
    exact (hSteps s h).2.2.2.trans (pulse_taylor_residual hL hA hC hF hCL' hSmall)

end QG.Scalar.Dynamics.Radiation
