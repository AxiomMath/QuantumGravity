import QG.Scalar.Scattering.LateTime.Groups.LateLift

/-! Compare the active and principal series on a column with summably priced jets. -/

noncomputable section
open ContinuousLinearMap

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {m l n : ℕ} {B : ℝ}

/-- The bandwise column error sums at the same date and with the same occupation cut. -/
theorem late_series_compare {K : ℕ → KernelRS (2+m) (2+l)} (H : ∀ j, LateLift p (K j) B n)
    (ϑ : Cutoff) (w : ℕ → ℝ) (L : ℕ) (hw : ∀ j, WidthValid (some (w j)))
    {t N : ℝ} (hN : 1 ≤ N) (ht : N^3 ≤ |t/c.hbar|) (u : x.H.E)
    {D : ℝ} {F : ℕ → ℝ} (h : ∀ j, (H j).Jets ϑ L u D (F j))
    (hf : Summable F) (hp : Summable (fun j => (H j).price))
    (ha : Summable (fun j => (H j).active ϑ (w j) L))
    (hc : Summable (fun j => (H j).principal ϑ (w j) L t)) :
    ‖delayFreeConjugate x (∑' j, (H j).active ϑ (w j) L) t u -
      (∑' j, (H j).principal ϑ (w j) L t) u‖ ≤
      lateSpinCost (2+m) (2+l) n * (((∑' j, F j) + (∑' j, (H j).price) * D)/(4*N)) := by
  let eval : Op x.H →L[ℂ] x.H.E :=
    (x.F.free (-t)).comp (ContinuousLinearMap.apply ℂ x.H.E (x.F.free t u))
  have hactive : HasSum (fun j => delayFreeConjugate x ((H j).active ϑ (w j) L) t u)
      (delayFreeConjugate x (∑' j, (H j).active ϑ (w j) L) t u) := by
    simpa only [Function.comp_def, eval, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, delayFreeConjugate_apply] using eval.hasSum ha.hasSum
  have hprincipal : HasSum (fun j => (H j).principal ϑ (w j) L t u)
      ((∑' j, (H j).principal ϑ (w j) L t) u) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℂ x.H.E u).hasSum hc.hasSum
  have hbound := (((hf.hasSum.add (hp.hasSum.mul_right D)).div_const (4*N)).mul_left
    (lateSpinCost (2+m) (2+l) n))
  exact (hactive.sub hprincipal).norm_le_of_bounded hbound
    (fun j => (H j).compare ϑ (w j) L (hw j) hN ht u (h j))

end QG.Scalar.Scattering
