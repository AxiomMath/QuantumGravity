import QG.Scalar.Measurements.Stations.Pulses.StationGradedZero
import QG.Spectral.SparseDisplacement
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Weak conjugation by a quadratic Stone group on the number span. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}

/-- The sign corresponds to U(t) = exp(itA). The two generator terms
cancel the moving test derivative. -/
private theorem gradePairDeriv (hu : Stone G U) (t : ℝ) {x y : H.E}
    (hx : Graph G.operator x y) {R : ℝ → H.E} {d z : H.E}
    (hd : HasDerivAt R d t) (hg : Graph G.operator (R t) (z - Complex.I • d)) :
    HasDerivAt (fun s => ⟪R s,U s x⟫_ℂ) (Complex.I * ⟪z,U t x⟫_ℂ) t := by
  obtain ⟨ho,h⟩ := stoneAlong hu hx t
  have hs := symmetricPair (realSymmetric G (f := id) measurable_id) hg ho
  convert hd.inner ℂ h using 1
  rw [inner_smul_right, ← hs, inner_sub_left, inner_smul_left, Complex.conj_I]
  linear_combination -⟪d,U t x⟫_ℂ * Complex.I_sq

/-- Transport a family of core tests satisfying the commutator equation.
The moved columns themselves are tested weakly, with arbitrary grade. -/
theorem stationGradedTransport (D : ℕ → Submodule ℂ H.E) (E : Submodule ℂ H.E)
    (A : Module.End ℂ H.E) (he : ∀ v, v ∈ E ↔ ∃ n, v ∈ D n)
    {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n v, v ∈ D n → A v ∈ D (n+1) ∧ ‖A v‖ ≤ C * ((n:ℝ)+1) * ‖v‖)
    (hu : Stone G U) (ha : ∀ v ∈ E, Graph G.operator v (A v))
    (R R' : ℝ → Module.End ℂ H.E)
    (hs : ∀ z ∈ E, ∀ x ∈ E, ⟪R 0 z,x⟫_ℂ = ⟪z,R 0 x⟫_ℂ)
    (hr : ∀ t z, z ∈ E → R t z ∈ E ∧ A (R t z) = R t (A z) - Complex.I • R' t z)
    (hd : ∀ t z, HasDerivAt (fun s => R s z) (R' t z) t)
    (hb : ∀ a : ℝ, ∃ B ≥ (0:ℝ), ∀ t ∈ Icc (a-1) (a+1), ∀ n v, v ∈ D n →
      ‖R t v‖ ≤ B * ((n:ℝ)+1) * ‖v‖) :
    ∀ x ∈ E, ∀ z ∈ E, ∀ t, ⟪z,U t (R 0 x)⟫_ℂ = ⟪R t z,U t x⟫_ℂ := by
  intro x hx
  let f (z : H.E) (t : ℝ) := ⟪z,U t (R 0 x)⟫_ℂ - ⟪R t z,U t x⟫_ℂ
  have hzero (z : H.E) : U 0 z = z := by
    rw [show U 0 z = G.bounded (wave 0) z from hu.1 _ _, waveZero, boundedOne]
  have hstart (n : ℕ) (z : H.E) (hz : z ∈ D n) : f z 0 = 0 := by
    unfold f
    rw [hzero,hzero,hs z ((he z).mpr ⟨n,hz⟩) x hx,sub_self]
  have hder (n : ℕ) (z : H.E) (hz : z ∈ D n) (t : ℝ) :
      HasDerivAt (f z) (Complex.I * f (A z) t) t := by
    have hz' := (he z).mpr ⟨n,hz⟩
    have hleft : Graph G.operator z (A z - Complex.I • (0:H.E)) := by
      simpa only [smul_zero, sub_zero] using ha z hz'
    have hright : Graph G.operator (R t z) (R t (A z) - Complex.I • R' t z) := by
      rw [← (hr t z hz').2]
      exact ha _ (hr t z hz').1
    have h₁ := gradePairDeriv hu t (ha _ (hr 0 x hx).1) (hasDerivAt_const t z) hleft
    have h₂ := gradePairDeriv hu t (ha x hx) (hd t z) hright
    simpa only [f, mul_sub, Pi.sub_def] using h₁.sub h₂
  have hbound (a : ℝ) : ∃ M ≥ (0:ℝ), ∀ t ∈ Icc (a-1) (a+1), ∀ n v, v ∈ D n →
      ‖f v t‖ ≤ M * ((n:ℝ)+1) * ‖v‖ := by
    obtain ⟨B,hB,h⟩ := hb a
    refine ⟨‖R 0 x‖ + B*‖x‖,by positivity,?_⟩
    intro t ht n z hz
    refine (norm_sub_le _ _).trans ?_
    calc
      _ ≤ ‖z‖ * ‖U t (R 0 x)‖ + ‖R t z‖ * ‖U t x‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = ‖z‖ * ‖R 0 x‖ + ‖R t z‖ * ‖x‖ := by rw [(U t).norm_map,(U t).norm_map]
      _ ≤ ‖z‖ * ‖R 0 x‖ * ((n:ℝ)+1) + (B * ((n:ℝ)+1) * ‖z‖) * ‖x‖ :=
        add_le_add (le_mul_of_one_le_right (by positivity) (by simp))
          (mul_le_mul_of_nonneg_right (h t ht n z hz) (norm_nonneg _))
      _ = _ := by ring
  intro z hz t
  obtain ⟨n,hn⟩ := (he z).mp hz
  exact sub_eq_zero.mp (stationGradedZero D A hC hg f hstart hder hbound n z hn t)

end QG.Scalar.Measurements.Stations
