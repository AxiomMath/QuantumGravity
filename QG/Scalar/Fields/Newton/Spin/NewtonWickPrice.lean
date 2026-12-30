import QG.Scalar.Fields.Newton.Spin.NewtonWickColumn
import QG.Scalar.Fields.Newton.Spin.NewtonRealColumn

/-! The price used when the first graph and the count tail share a budget. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false

/-- The three comparisons needed before transporting one column through
the physical cuts. -/
def NewtonWickPrice {H : Hilbert} (T : Op H) (t C r N : ℝ) (u : H.E) : Prop :=
  ‖T‖ ≤ C ∧ |t| ≤ C ∧ ‖T u - t • u‖ ≤ C/r * N

/-- Enlarge the price once for both contributions, before choosing the
incident label, radius or realization. -/
theorem NewtonWickColumn.price {c : Constants} {j : ℕ} {a : ℝ}
    {T : ∀ x : Realized c, ∀ r : ℝ, 1 ≤ r → Op x.H}
    {t : {f : Amp // Amplitude f} → ℂ}
    (h : NewtonWickColumn c j a T t)
    (hT : ∀ x r hr, IsSelfAdjoint (T x r hr)) :
    ∃ K ≥ (1:ℝ), ∀ {C : ℝ}, K ≤ C →
      ∀ (x : Realized c) (S : Sectors x.H), x.F = S.fock c.hbar →
      ∀ (r : ℝ) (hr : 1 ≤ r) (f : {f : Amp // Amplitude f}),
        Amplitude (toEnergy c f.val) → normAmp (toEnergy c f.val)^2 ≤ 4*c.mass*a →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 1 v N →
          let u := S.displacement (r • f.val) v
          let W := newtonCountWindow x.F (trialPhysicalAnnulus_measurable c j 1) j a r 0
          ‖u - W u‖ ≤ N/r → NewtonWickPrice (T x r hr) (t f).re C r N u := by
  obtain ⟨B,hB,hNorm,hCol⟩ := h
  refine ⟨max 1 (2*B),le_max_left _ _,?_⟩
  intro C hC x S hFree r hr f hf hE v N hv u W hTail
  obtain ⟨y,hy,hyn⟩ := hv
  have hN := (norm_nonneg y).trans hyn
  have hr₀ := zero_lt_one.trans_le hr
  have hBC := (le_max_right _ _).trans hC
  have hb : B ≤ C := (le_mul_of_one_le_left hB (by norm_num : (1:ℝ) ≤ 2)).trans hBC
  obtain ⟨ht,hErr⟩ := hCol f hf hE
  refine ⟨(hNorm x r hr).trans hb, (Complex.abs_re_le_norm _).trans (ht.trans hb),?_⟩
  refine (newton_real_column (t := t f) (u := u) (hT x r hr)).trans
    ((hErr x S hFree r hr hy).trans ?_)
  calc
    _ ≤ B * (N/r + N/r) := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right hyn hr₀.le) hTail) hB
    _ = 2*B/r * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBC hr₀.le) hN

end QG.Scalar.Fields
