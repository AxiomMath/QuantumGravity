import QG.Scalar.Fields.Flight.Grazing.FlightGrazingSecant
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingDifference
import QG.Scalar.Geometry.Flow.ForcedRelative

/-! Differentiate the projected principal action by comparing at two
backgrounds. Both evaluations use the same packet and frame. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingFlightInsertions

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem compare_secants {h : ℝ} (hh : 0 < h)
    {g g₁ g₀ u u₁ u₀ : Amp}
    (hg : Amplitude g) (hg₁ : Amplitude g₁) (hg₀ : Amplitude g₀)
    (hu : Amplitude u) (hu₁ : Amplitude u₁) (hu₀ : Amplitude u₀) :
    h * normAmp (g-u) ≤ normAmp (g₁-u₁) + normAmp (g₀-u₀) +
      (normAmp (g₁-g₀-h • g) + normAmp (u₁-u₀-h • u)) := by
  have he : h • (g-u) =
      (g₁-u₁ - (g₀-u₀)) - ((g₁-g₀-h • g) - (u₁-u₀-h • u)) := by
    rw [smul_sub]
    abel
  have hn : normAmp (h • (g-u)) = h * normAmp (g-u) := by
    have hd := amplitude_sub hg hu
    change normAmp ((h : ℂ) • (g-u)) = _
    rw [← ampLp_norm (amplitude_smul _ hd),ampLp_smul _ hd,norm_smul,ampLp_norm hd,
      Complex.norm_real,Real.norm_of_nonneg hh.le]
  rw [← hn,he]
  have h₁ := amplitude_sub hg₁ hu₁
  have h₀ := amplitude_sub hg₀ hu₀
  have hx : Amplitude (g₁-g₀-h • g) :=
    amplitude_sub (amplitude_sub hg₁ hg₀) (amplitude_smul (h:ℂ) hg)
  have hy : Amplitude (u₁-u₀-h • u) :=
    amplitude_sub (amplitude_sub hu₁ hu₀) (amplitude_smul (h:ℂ) hu)
  exact (normAmp_sub_le_add (amplitude_sub h₁ h₀) (amplitude_sub hx hy)).trans
    (add_le_add (normAmp_sub_le_add h₁ h₀) (normAmp_sub_le_add hx hy))

/-- A fixed positive parameter step suffices for any chosen normalized
velocity accuracy. Only the undifferentiated action is compared on the
two backgrounds. Its input is fixed while varying the Hessian. -/
theorem flight_grazing_variation {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0:ℝ), ∀ M ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ H > (0:ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 H →
    ∀ {y a d : ℝ → Amp},
      (∀ s ∈ Icc 0 h, SmoothEnergy (y s) ∧ xNorm 6 (y s) ≤ r ∧
        SmoothEnergy (a s) ∧ xNorm 3 (a s) ≤ M ∧ SmoothEnergy (d s) ∧ xNorm 3 (d s) ≤ M ∧
        HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (a s)) s ∧
        HasDerivAt (coordinates 2 ∘ a) (coordinates 2 (d s)) s) →
    ∀ {κ lam : ℝ}, 0 < κ → Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M →
    let l := Real.sqrt κ
    ∀ {v f : Amp}, SmoothEnergy v → normAmp v ≤ M*l →
    Amplitude (toAmp c f) → normAmp (toAmp c f) ≤ M/l →
    ∀ {q₁ q₀ m₁ m₀ q ν : ℝ}, |q₁-q₀-h*q| ≤ M*h^2 → |m₁-m₀-h*ν| ≤ M*h^2 →
    let G := fun x b => flightGrazingFrozen c κ lam x b f
    normAmp (F.gradient.linearization (y 0) v - G q₀ m₀) ≤ h^2*l →
    normAmp (F.gradient.linearization (y h) v - G q₁ m₁) ≤ h^2*l →
    normAmp (gradientRate F (y 0) (a 0) v - G q ν) ≤ ε*l := by
  obtain ⟨r,hr,hSecant⟩ := flight_grazing_secant F
  refine ⟨r,hr,?_⟩
  intro M hM ε hε
  obtain ⟨B,hB,hTaylor⟩ := hSecant M hM
  let C := 2 + B*M + 4*c.hbar*M^3
  have hq := c.quantum
  have hC : 0 < C := by unfold C; positivity
  refine ⟨ε/C,div_pos hε hC,?_⟩
  intro h hh y a d hy κ lam hκ hl hi l v f hv hSize hf hWeight q₁ q₀ m₁ m₀ q ν
    hq' hν G h₀ h₁
  obtain ⟨hG,hG'⟩ := flight_grazing_difference c hκ hl hi hf hq' hν
  have hp : 0 < l := Real.sqrt_pos.mpr hκ
  have hL (s : ℝ) : Amplitude (F.gradient.linearization (y s) v) :=
    (amplitude_norm_of_X (F.gradient.linearization_X _ _)).1
  have hR : Amplitude (gradientRate F (y 0) (a 0) v) :=
    (amplitude_norm_of_X (F.gradient.jet_X _ _)).1
  have he := compare_secants hh.1 hR (hL h) (hL 0) (hG q ν) (hG q₁ m₁) (hG q₀ m₀)
  have hRest := (hTaylor hh.1 hy hv).trans (mul_le_mul_of_nonneg_left hSize
    (by positivity : 0 ≤ B*h^2))
  have hErr := hG'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hWeight (by positivity)) (by positivity)) (by positivity))
  apply le_of_mul_le_mul_left _ hh.1
  refine he.trans ((add_le_add (add_le_add h₁ h₀) (add_le_add hRest hErr)).trans ?_)
  have hLim := (le_div_iff₀ hC).mp hh.2
  have hκ' : l^2 = κ := Real.sq_sqrt hκ.le
  calc
    _ = h * (h*C*l) := by
      rw [← hκ']
      unfold C
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLim hp.le) hh.1.le

end QG.Scalar.Fields
