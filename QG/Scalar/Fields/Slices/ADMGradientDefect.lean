import QG.Scalar.Fields.Slices.ADMScalarWave
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Transport of the derivative constraint for the first-order ADM system. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (d4_mul d4_sum)

private theorem d4_swap_adm {u : Function4} {p : Four} (hu : ContDiffAt ℝ 2 u p) (a b : Index) :
    d4 (d4 u a) b p = d4 (d4 u b) a p := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hm := hu.isSymmSndFDerivAt (by norm_num)
  unfold d4
  simp [fderiv_clm_apply hd (differentiableAt_const _)]
  exact hm _ _

private theorem d4_sub_adm {f g : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Index) :
    d4 (fun q => f q - g q) i p = d4 f i p - d4 g i p := by
  unfold d4
  rw [fderiv_fun_sub hf hg, sub_apply]

private theorem d4_eventuallyEq_adm {f g : Function4} {p : Four}
    (h : f =ᶠ[𝓝 p] g) (i : Index) : d4 f i p = d4 g i p := by
  unfold d4
  rw [h.fderiv_eq]

/-- The spatial derivative constraint is transported with only the shift derivative as a coupling. -/
theorem admGradientDefect_transport {V : Four → Axis → ℝ} {N b u : Function4}
    {w : Axis → Function4} {p : Four}
    (hV : ∀ j, DifferentiableAt ℝ (fun q => V q j) p)
    (hN : DifferentiableAt ℝ N p) (hb : DifferentiableAt ℝ b p)
    (hu : ContDiffAt ℝ 2 u p) (hw : ∀ j, DifferentiableAt ℝ (w j) p)
    (hValue : admNormalD V u =ᶠ[𝓝 p] fun q => N q * b q)
    (hGradient : ∀ j, admNormalD V (w j) p = N p * d4 b j.succ p +
      d4 N j.succ p * b p + ∑ k, d4 (fun q => V q k) j.succ p * w k p)
    (i : Axis) :
    let D := fun j q => w j q - d4 u j.succ q
    admNormalD V (D i) p = ∑ k, d4 (fun q => V q k) i.succ p * D k p := by
  intro D
  have hdu (j : Index) : DifferentiableAt ℝ (d4 u j) p := by
    have h : ContDiffAt ℝ 1 (d4 u j) p :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h.differentiableAt one_ne_zero
  have hdy :
      d4 (admNormalD V u) i.succ p = d4 N i.succ p * b p + N p * d4 b i.succ p :=
    (d4_eventuallyEq_adm hValue _).trans (d4_mul hN hb _)
  have hsum : d4 (fun q => ∑ k, V q k * d4 u k.succ q) i.succ p =
      ∑ k, (d4 (fun q => V q k) i.succ p * d4 u k.succ p +
        V p k * d4 (d4 u i.succ) k.succ p) := by
    rw [d4_sum (f := fun k q => V q k * d4 u k.succ q) _
      (fun k _ => (hV k).mul (hdu k.succ)) i.succ]
    exact Finset.sum_congr rfl fun k _ => by
      rw [d4_mul (hV k) (hdu k.succ), d4_swap_adm hu k.succ i.succ]
  have hdy' :
      d4 (admNormalD V u) i.succ p =
        admNormalD V (d4 u i.succ) p -
          ∑ k, d4 (fun q => V q k) i.succ p * d4 u k.succ p := by
    unfold admNormalD
    have hsumDiff : DifferentiableAt ℝ (fun q => ∑ k : Axis, V q k * d4 u k.succ q) p :=
      DifferentiableAt.fun_sum fun k _ => (hV k).mul (hdu k.succ)
    rw [d4_sub_adm (hdu 0) hsumDiff, hsum, d4_swap_adm hu 0 i.succ, Finset.sum_add_distrib]
    ring
  have hsub : admNormalD V (D i) p =
      admNormalD V (w i) p - admNormalD V (d4 u i.succ) p := by
    simp only [D, admNormalD, d4_sub_adm (hw i) (hdu i.succ), mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsub, hGradient i]
  simp only [D, mul_sub, Finset.sum_sub_distrib]
  linarith only [hdy,hdy']

end QG.Scalar.Fields
