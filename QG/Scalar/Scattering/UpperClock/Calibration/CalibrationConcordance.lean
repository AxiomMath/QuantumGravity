import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Finite row tests determine the calibration on bounded count and energy inputs. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel
open private exponential_hasDerivAt from QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

variable {c : Constants}

private theorem colour_orbit_hasDerivAt {x : Realized c} {K : ℕ → Op x.H} {i m : ℕ}
    (A : Colour K i) {v : x.H.E} (hp : past x i m v = v) (t : ℝ) :
    HasDerivAt (fun s => A.run s v) (Complex.I • generator K i m (A.run t v)) t := by
  simpa only [← A.orbit m _ v hp] using exponential_hasDerivAt (generator K i m) v t

/-- Compare each row in a finite prefix between vectors in a common
count band that contains both whole orbits. -/
theorem exists_colour_concordance (x : Realized c) (i n : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ D N : ℕ, ∀ {K L : ℕ → Op x.H}, (∀ d, Row x d (K d)) → (∀ d, Row x d (L d)) →
      ∀ (A : Colour K i) (B : Colour L i),
        (∀ d < D, ∀ v w : x.H.E, finiteCount x N v → finiteCount x N w →
          ⟪w, K d v⟫_ℂ = ⟪w, L d v⟫_ℂ) →
        ∀ (v : x.H.E), finiteCount x n v → boundedEnergy x b v → ∀ t, A.run t v = B.run t v := by
  obtain ⟨m, _, _, hPast⟩ := past_of_boundedEnergy x i b hb
  let N := n + ⌊(4096 / c.hbar) * (1 + b)^16⌋₊
  refine ⟨m*m, N, ?_⟩
  intro K L hK hL A B hRows v hn he t
  have hp := hPast m le_rfl v he
  have hMatrix (s : ℝ) : ⟪A.run s v, generator K i m (B.run s v)⟫_ℂ =
      ⟪A.run s v, generator L i m (B.run s v)⟫_ℂ := by
    simp only [generator_apply, inner_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact hRows d (Finset.mem_range.mp (Finset.mem_filter.mp hd).1) _ _
      (Colour.count hL B s n b hb v hn he) (Colour.count hK A s n b hb v hn he)
  have hZero (s : ℝ) : HasDerivAt (fun r => ⟪A.run r v, B.run r v⟫_ℂ) 0 s := by
    have hDer := (colour_orbit_hasDerivAt A hp s).inner ℂ (colour_orbit_hasDerivAt B hp s)
    rw [inner_smul_right, inner_smul_left, Complex.conj_I,
      ← (generator K i m).adjoint_inner_right, (generator_self hK i m).adjoint_eq,
      hMatrix s, neg_mul, add_neg_cancel] at hDer
    exact hDer
  have hInner := is_const_of_deriv_eq_zero (fun s => (hZero s).differentiableAt)
    (fun s => (hZero s).deriv) t 0
  rw [A.zero, B.zero] at hInner
  have hNorm : ‖A.run t v - B.run t v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hInner, inner_self_eq_norm_sq, (A.run t).norm_map,
      (B.run t).norm_map]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm))

/-- A single test band for both colours also determines the ordered product. -/
theorem exists_product_concordance (x : Realized c) (n : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ D N : ℕ, ∀ {K L : ℕ → Op x.H}, (∀ d, Row x d (K d)) → (∀ d, Row x d (L d)) →
      ∀ (A₀ : Colour K 0) (A₁ : Colour K 1) (B₀ : Colour L 0) (B₁ : Colour L 1),
        (∀ d < D, ∀ v w : x.H.E, finiteCount x N v → finiteCount x N w →
          ⟪w, K d v⟫_ℂ = ⟪w, L d v⟫_ℂ) →
        ∀ (v : x.H.E), finiteCount x n v → boundedEnergy x b v → product A₀ A₁ v = product B₀ B₁ v := by
  let n' := n + ⌊(4096 / c.hbar) * (1 + b)^16⌋₊
  let b' := 513 * (1 + b)^16
  have hb' : 0 ≤ b' := by dsimp [b']; positivity
  obtain ⟨D₀, N₀, h₀⟩ := exists_colour_concordance x 0 n b hb
  obtain ⟨D₁, N₁, h₁⟩ := exists_colour_concordance x 1 n' b' hb'
  refine ⟨max D₀ D₁, max N₀ N₁, ?_⟩
  intro K L hK hL A₀ A₁ B₀ B₁ hRows v hn he
  have hEq₀ := h₀ hK hL A₀ B₀ (fun d hd u w hu hw =>
    hRows d (hd.trans_le (le_max_left _ _)) u w
      (finiteCount_mono (le_max_left _ _) hu) (finiteCount_mono (le_max_left _ _) hw)) v hn he c.hbar⁻¹
  have hEq₁ := h₁ hK hL A₁ B₁ (fun d hd u w hu hw =>
    hRows d (hd.trans_le (le_max_right _ _)) u w
      (finiteCount_mono (le_max_right _ _) hu) (finiteCount_mono (le_max_right _ _) hw))
    (A₀.run c.hbar⁻¹ v) (Colour.count hK A₀ _ n b hb v hn he)
    (Colour.energy hK A₀ _ b hb v he) c.hbar⁻¹
  simpa only [product, LinearIsometryEquiv.trans_apply, hEq₀] using hEq₁

end QG.Scalar.Scattering.ParticleCalibration
