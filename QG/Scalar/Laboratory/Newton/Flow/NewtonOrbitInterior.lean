import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbit

/-! Uniform interior bounds near a signed reference orbit. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X xNorm_add_le)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- On a bounded order-six set, a uniform weak tolerance around the
reference orbit ensures strict order-two and order-five bounds. -/
theorem newton_orbit_interior {c : Constants} {r τ B H : ℝ} {q : ℝ → Amp}
    (h : NewtonOrbit c r τ q) (hr : 0 < r) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (bound : ∀ t, |t| ≤ τ → xNorm 6 (q t) ≤ B) :
    ∃ η > (0 : ℝ), ∀ t, |t| ≤ τ → ∀ {y : Amp}, X 6 y → xNorm 6 y ≤ H →
      normAmp (y - q t) ≤ η → xNorm 2 y < r ∧ xNorm 5 y < B + 1 := by
  let ε := min (r / 4) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨η, hη, hNear⟩ := newton_split_accuracy 5 (add_nonneg hH hB) hε
  refine ⟨η, hη, ?_⟩
  intro t ht y hy hyBound hWeak
  have hq := h.smooth t ht
  have hd6 := x_sub hy (hq 6)
  have hdBound := (xNorm_sub_le_add hy (hq 6)).trans (add_le_add hyBound (bound t ht))
  have hd5 := lower_X (by decide : 5 ≤ 6) hd6
  have hNear5 := hNear hd6 hdBound hWeak
  have hd2 := lower_X (by decide : 2 ≤ 5) hd5.1
  have hTriangle {k : ℕ} (hd : X k (y - q t)) :
      xNorm k y ≤ xNorm k (y - q t) + xNorm k (q t) := by
    simpa only [sub_add_cancel] using xNorm_add_le hd (hq k)
  have hNear2 := hd2.2.trans (hNear5.trans (min_le_left _ _))
  have hq5 := ((lower_X (by decide : 5 ≤ 6) (hq 6)).2).trans (bound t ht)
  refine ⟨(hTriangle hd2.1).trans_lt ?_, (hTriangle hd5.1).trans_lt ?_⟩
  · linarith only [hNear2, h.small t ht, hr]
  · linarith only [hNear5.trans (min_le_right (r / 4) (1 / 2)), hq5]

end QG.Scalar.Laboratory
