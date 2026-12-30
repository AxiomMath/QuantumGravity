import QG.Scalar.Dynamics.Einstein.Transport.OrbitSpeedScale
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMotion
import QG.Scalar.Dynamics.Einstein.Opening.OpeningForceInterval

/-! The relative speed, relative force and short-interval estimates
on a fixed bounded set. The radius only changes the onset and the
constant in the interval estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {R : ℝ}

open Canonical.RadialDelay (legEnergy)
open private opening_energy_budget opening_energy_weight from QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

variable (C : WickVertexCubeFamily N) {w : SplittingWindows N c} {δ a A ε : ℝ}

private theorem orbit_unit_input (hR : 0 < R) {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f))
    (hn : normAmp (weightAmp (labelWeight 2) f) ≤ R) :
    ∃ g : Amp, Amplitude g ∧ (∀ m, Amplitude (weightAmp (labelWeight m) g)) ∧
      normAmp (weightAmp (labelWeight 2) g) ≤ 1 ∧ f = R • g := by
  refine ⟨R⁻¹ • f,line_valid hf _,fun m => ?_,?_,(smul_inv_smul₀ hR.ne' f).symm⟩
  · rw [weightAmp_real_smul]
    exact line_valid (hw m) _
  · rw [weightAmp_real_smul,normAmp_real_smul _ (hw 2),abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR,mul_one]
    exact hn

private theorem orbit_weight_scale {m j : ℕ} {f g u : Amp} {L : ℝ}
    (hR : 0 < R) (hf : Amplitude (weightAmp (labelWeight j) f))
    (hu : Amplitude (weightAmp (labelWeight m) u)) (he : g =ᵐ[volume] R^2 • u)
    (hp : normAmp (weightAmp (labelWeight m) u) ≤
      L*(ε/R)*normAmp (weightAmp (labelWeight j) f)) :
    normAmp (weightAmp (labelWeight m) g) ≤ L*ε*normAmp (weightAmp (labelWeight j) (R • f)) := by
  have h : weightAmp (labelWeight m) g =ᵐ[volume] weightAmp (labelWeight m) (R^2 • u) :=
    he.mono fun k hk => by simp only [weightAmp,hk]
  rw [normAmp_congr h,weightAmp_real_smul,weightAmp_real_smul,normAmp_real_smul _ hu,
    normAmp_real_smul _ hf,abs_of_nonneg (sq_nonneg _),abs_of_pos hR]
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg R)).trans_eq (by field_simp)

theorem orbit_speed_bound (hw : Scheduled W j₀ w) (m : ℕ)
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight 2) f) ≤ R →
        normAmp (weightAmp (labelWeight m) (openingForce C w δ a j M T hL hf)) ≤
          L*ε*normAmp (weightAmp (labelWeight m) f) ∧
        normAmp (weightAmp (labelWeight m) (openingSpeed C w δ a j M T hL hf)) ≤
          L*ε*normAmp (weightAmp (labelWeight (m+2)) f) := by
  filter_upwards [opening_force_small C hw m (div_pos hδ hR) ha hA (div_pos hε hR),
    opening_speed_small C hw m (div_pos hδ hR) ha hA (div_pos hε hR)]
    with L hForce hSpeed hL j z M T keep hTop f hf hfW hn
  obtain ⟨g,hg,hgW,hg₀,rfl⟩ := orbit_unit_input hR hf hfW hn
  obtain ⟨hF,hS⟩ := orbit_speed_scale C w δ a j M T hR hL hg
  have hBound := hForce hL keep hTop hg hgW hg₀
  exact ⟨orbit_weight_scale hR (hgW m) hBound.1 hF hBound.2,
    orbit_weight_scale hR (hgW (m+2))
      ((opening_speed_support C w (δ/R) a j M T hL hg hgW).2.1 m) hS
      (hSpeed hL keep hTop hg hgW hg₀)⟩

theorem orbit_force_interval (hw : Scheduled W j₀ w) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (δ a : ℝ) (j : ℕ) (b : Bool) (M T : Finset ℕ),
      OpeningRetained w.d j b L M T →
      ∀ {f : Amp} (hf : Amplitude f), (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 2) f) ≤ R →
      ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L^(1/100:ℝ) → hi-lo ≤ L^(-1/3:ℝ) →
      normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator
        (toEnergy c (openingForce C w δ a j M T hL hf))) ≤ L*(R^2*L^(-1/200:ℝ)) := by
  filter_upwards [opening_force_interval C hw]
    with L hInt hL δ a j b M T keep f hf hfW hn lo hi h₀ h₁ h₂ h₃
  obtain ⟨g,hg,hgW,hg₀,rfl⟩ := orbit_unit_input hR hf hfW hn
  let u := openingForce C w (δ/R) a j M T hL hg
  let S := (legEnergy c) ⁻¹' Icc lo hi
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have hU := opening_force_valid C w (δ/R) a j M T hL hg hgW
  have hv : Amplitude (S.indicator (toEnergy c u)) :=
    amplitude_indicator (opening_energy_budget c hU.1 (hU.2 1)).1 hS
  have he : S.indicator (toEnergy c (openingForce C w δ a j M T hL hf)) =ᵐ[volume]
      S.indicator (toEnergy c (R^2 • u)) := by
    filter_upwards [(orbit_speed_scale C w δ a j M T hR hL hg).1] with k hk
    by_cases hkS : k ∈ S
    · rw [indicator_of_mem hkS,indicator_of_mem hkS]
      exact congrArg (fun v => (Real.sqrt (c.hbar * ‖k‖) : ℂ) • v) hk
    rw [indicator_of_notMem hkS,indicator_of_notMem hkS]
  have hCut : S.indicator (R^2 • toEnergy c u) = R^2 • S.indicator (toEnergy c u) :=
    indicator_const_smul S (R^2) (toEnergy c u)
  rw [normAmp_congr he,← opening_energy_weight,weightAmp_real_smul,opening_energy_weight,
    hCut,normAmp_real_smul _ hv,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left
    (hInt hL (δ/R) a j b M T keep hg hgW hg₀ lo hi h₀ h₁ h₂ h₃)
    (sq_nonneg R)).trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
