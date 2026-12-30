import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLeftRow

/-! The mixed generator row on the raw series has a physical Schwartz representative. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

set_option autoImplicit false

open private grazingZeroSymbolBounds from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMatrixSymbol

private theorem grazingGeneratorRow_bounds {l c : ℝ} (hl : 0 ≤ l) {k : ℕ}
    {m : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) {P Q : Space3 × Space3 → ℂ}
    (hP : PilotGrazingSymbolBounds l c k 2 m T P) (hQ : PilotGrazingSymbolBounds l c k 0 m T Q) :
    PilotGrazingSymbolBounds l c (k+2) 0 m (fun n => l^2 * T n + T n)
      (fun v => l^2 • P v + Q v) := by
  have hSmooth : ContDiff ℝ ∞ (fun v => l^2 • P v) := hP.1.const_smul _
  have hDeriv (n : ℕ) (v : Space3 × Space3) :
      ‖iteratedFDeriv ℝ n (fun v => l^2 • P v + Q v) v‖ ≤
        l^2 * ‖iteratedFDeriv ℝ n P v‖ + ‖iteratedFDeriv ℝ n Q v‖ := by
    rw [fun_iteratedFDeriv_add_apply (hSmooth.of_le (by simp)).contDiffAt
      (hQ.1.of_le (by simp)).contDiffAt,
      iteratedFDeriv_const_smul_apply' (hP.1.of_le (by simp)).contDiffAt]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)])
  refine ⟨hSmooth.add hQ.1, ?_, ?_⟩
  · intro n v hv
    exact (hDeriv n v).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hP.2.1 n v hv) (sq_nonneg l)) (hQ.2.1 n v hv))
  · intro n v hv
    let weight := (1+‖v‖)^(k+2+1)
    have hPfar : ‖iteratedFDeriv ℝ n P v‖ ≤ l^(m n) * T n * weight := by
      simpa only [weight, add_comm 2 k] using hP.2.2 n v hv
    have hQfar : ‖iteratedFDeriv ℝ n Q v‖ ≤ l^(m n) * T n * weight := by
      refine (hQ.2.2 n v hv).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hl _) (hT n)))
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg v)) (by omega)
    simp only [zero_add]
    calc
      _ ≤ l^2 * (l^(m n) * T n * weight) + l^(m n) * T n * weight :=
        (hDeriv n v).trans (add_le_add (mul_le_mul_of_nonneg_left hPfar (sq_nonneg l)) hQfar)
      _ = l^(m n) * (l^2 * T n + T n) * weight := by ring

theorem pilotGrazingGeneratorRow {l c : ℝ} (hl : 1 ≤ l) (hc : 0 < c)
    (k : ℕ) (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i)
    (y p : Space3) (F : Space3 × Space3 → ℂ)
    (G : Component → Component → Space3 × Space3 → ℂ)
    (hF : PilotGrazingSymbolBounds l c k 2 m T F)
    (hG : ∀ a b, PilotGrazingSymbolBounds l c k 0 m T (G a b))
    (g : ℕ → Component → 𝓢(Space3, ℂ)) (f : Component → 𝓢(Space3, ℂ))
    (hg : ∀ e ≤ k, ∀ a i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i)
    (hf : ∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p)))
    (a : Component) :
    let R := fun b (v : Space3 × Space3) => l^2 • (if a = b then F v else 0) + G a b v
    ∃ D : 𝓢(Space3, ℂ), ∀ x, D x = pilotGrazingLeftRow l y p R f x := by
  intro R
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  let W (n : ℕ) := l^2 * T n + T n
  have hW (n : ℕ) : 0 ≤ W n := add_nonneg (mul_nonneg (sq_nonneg l) (hT n)) (hT n)
  have hR (b : Component) : PilotGrazingSymbolBounds l c (k+2) 0 m W (R b) := by
    by_cases hab : a = b
    · simpa only [R, ite_eq_left hab] using grazingGeneratorRow_bounds hl₀ hT hF (hG a b)
    · simpa only [R, ite_eq_right hab, Pi.zero_apply] using
        grazingGeneratorRow_bounds hl₀ hT (grazingZeroSymbolBounds l c k 2 m T hl₀ hT) (hG a b)
  obtain ⟨_, _, action⟩ := pilotGrazingLeftRow_envelope k (k+2) hc m W hW S hS
  obtain ⟨H, _, hH⟩ := action hl y p g f hg hf R hR
  let envelope (v : Fin 3 → ℝ) := H (WithLp.toLp 2 v)
  obtain ⟨D, hD, _⟩ := pilotGrazingWave_fourier (zero_lt_one.trans_le hl) y (l^2 • p)
    envelope H (fun _ => rfl)
  refine ⟨D, fun x => ?_⟩
  rw [hD x, hH x, pilotGrazingWave, pilotGrazingModulate, mul_assoc]

end QG.Scalar.Measurements.Stations
