import QG.Scalar.Geometry.Normalization.VacuumQuarticJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Polarization of the mixed cubic Cartesian Taylor coefficients. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- Cubic polarization in a form suited for uniform estimates on the
mixed third derivatives. -/
theorem third_frechet_polarization {h : Function3} (hh : ContDiff ℝ 3 h)
    (z a b c : Space3) :
    let Q (v : Space3) := iteratedFDeriv ℝ 3 h z (fun _ => v)
    6 * iteratedFDeriv ℝ 3 h z ![a, b, c] =
      Q (a + b + c) - Q (a + b) - Q (a + c) - Q (b + c) + Q a + Q b + Q c := by
  let A := iteratedFDeriv ℝ 3 h z
  let T (x y w : Space3) := A ![x, y, w]
  have h01 (x y w : Space3) : T x y w = T y x w := by
    have hf : ContDiff ℝ 2 (fderiv ℝ h) := hh.fderiv_right (m := 2) (by decide)
    have hs := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by norm_num)
    change A ![x, y, w] = A ![y, x, w]
    change iteratedFDeriv ℝ 3 h z ![x, y, w] = iteratedFDeriv ℝ 3 h z ![y, x, w]
    conv_lhs => rw [iteratedFDeriv_succ_apply_right]
    conv_rhs => rw [iteratedFDeriv_succ_apply_right]
    have hInit (a b c : Space3) : Fin.init ![a, b, c] = ![a, b] := by
      funext i
      fin_cases i <;> rfl
    rw [hInit, hInit]
    change iteratedFDeriv ℝ 2 (fderiv ℝ h) z ![x, y] w =
      iteratedFDeriv ℝ 2 (fderiv ℝ h) z ![y, x] w
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L w) hs.iteratedFDeriv_cons
  have h12 (x y w : Space3) : T x y w = T x w y := by
    have hd := (hh.differentiable_iteratedFDeriv (m := 2) (by decide)) z
    change iteratedFDeriv ℝ 3 h z ![x, y, w] = iteratedFDeriv ℝ 3 h z ![x, w, y]
    rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (fun p => iteratedFDeriv ℝ 2 h p ![y, w]) z x =
      fderiv ℝ (fun p => iteratedFDeriv ℝ 2 h p ![w, y]) z x
    congr 2
    funext p
    exact (hh.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num) |>.iteratedFDeriv_cons
  have hAdd0 (x x' y w : Space3) : T (x + x') y w = T x y w + T x' y w := by
    have hu (v : Space3) : Function.update (![x, y, w] : Fin 3 → Space3) 0 v = ![v, y, w] := by
      funext i
      fin_cases i <;> simp
    simpa only [T, hu] using A.map_update_add (![x, y, w] : Fin 3 → Space3) 0 x x'
  have hAdd1 (x y y' w : Space3) : T x (y + y') w = T x y w + T x y' w := by
    rw [h01 x, hAdd0, h01 y, h01 y']
  have hAdd2 (x y w w' : Space3) : T x y (w + w') = T x y w + T x y w' := by
    rw [h12 x y, hAdd1, h12 x w, h12 x w']
  have hDiag (v : Space3) : A (fun _ => v) = T v v v := by
    congr 1
    funext i
    fin_cases i <;> rfl
  change 6 * T a b c =
    A (fun _ => a + b + c) - A (fun _ => a + b) - A (fun _ => a + c) -
      A (fun _ => b + c) + A (fun _ => a) + A (fun _ => b) + A (fun _ => c)
  simp only [hDiag, hAdd0, hAdd1, hAdd2]
  linear_combination 3 * h12 a b c + 2 * h01 a b c + h12 b a c +
    2 * h01 a c b + h12 c a b

/-- Vanishing of the complete third derivative at a vacuum zero. -/
theorem vacuum_iteratedFDeriv_three_zero {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (v : Fin 3 → Space3) :
    iteratedFDeriv ℝ 3 h z v = 0 := by
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have h := third_frechet_polarization (hh.of_le (by decide)) z (v 0) (v 1) (v 2)
  dsimp only at h
  simp only [vacuum_cubic_directional_jet_zero hh hn he hz, sub_zero, add_zero] at h
  rw [hv]
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end QG.Scalar.Geometry
