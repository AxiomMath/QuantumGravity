import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRawLower
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSynthesisBounds
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWeighted

/-! Uniform differential constants on the five fixed windows and all
polynomial moment bounds on the joined list, using the same correction. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {O : Fin 5 → Disk} {p : ℕ} (T : ∀ d, StationAngularCutoff (O d) p)
  (l A u D : ℝ)

/-- The local estimates for the actual five families of raw potentials.
The axial lower constant is common because the lattice spacing is shared. -/
theorem stationAngularFive :
    ∃ X > (0:ℝ), ∃ W ≥ (0:ℝ), ∀ {N : ℕ} {k : Scale N}
      (G : StationAngularLattice k p l A u D) (d : Fin 5) (a : Fin k.cols × Fin k.s → ℝ),
      let f := stationPotentialSum (fun i => (T d).raw N (G.m i)) a
      let q := ∑ i, (a i)^2
      (∫ n : Angle, (f n.val)^2 ∂solid) ≤ X/(N:ℝ)^4*q ∧
      (2*Real.pi^2/((p:ℝ)*p)*u^2)/(N:ℝ)^2*q ≤ (∫ n : Angle, (n.val 0 * partialD f 1 n.val -
        n.val 1 * partialD f 0 n.val)^2 ∂solid) ∧
      (∫ n : Angle, (((QG.Scalar.Laboratory.angularLaplace^[3]) f) n.val)^2 ∂solid) ≤ W*(N:ℝ)^8*q := by
  choose B hB h₀ using fun d => (T d).raw_laplace l A u D 0
  choose C hC h₃ using fun d => (T d).raw_laplace l A u D 3
  have hb : 0 ≤ ∑ d, B d := Finset.sum_nonneg fun d _ => hB d
  refine ⟨1+∑ d, B d,by positivity,∑ d, C d,Finset.sum_nonneg fun d _ => hC d,?_⟩
  intro N k G d a f q
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := Nat.cast_pos (α := ℝ) |>.mpr G.scale
  refine ⟨?_,(T d).raw_axial G a,?_⟩
  · have hd : B d ≤ 1+∑ e, B e := (Finset.single_le_sum (f := B)
      (fun e _ => hB e) (Finset.mem_univ d)).trans (le_add_of_nonneg_left zero_le_one)
    have h : (∫ n : Angle, (f n.val)^2 ∂solid) ≤ B d/(N:ℝ)^4*q := by
      simpa only [Nat.mul_zero,Function.iterate_zero_apply,pow_zero,mul_one] using h₀ d G a
    exact h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by positivity)) hq)
  · have hd := Finset.single_le_sum (f := C) (fun e _ => hC e) (Finset.mem_univ d)
    refine (h₃ d G a).trans (mul_le_mul_of_nonneg_right ?_ hq)
    calc
      _ = C d * (N:ℝ)^8 := by norm_num; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

/-- One sequence of constants works for all scales, all layouts and every
allowed real correction. Thus the menu may be fixed before the jet order. -/
theorem stationAngularFive_moments
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region) (K : ℝ) :
    ∃ W : ℕ → ℝ, (∀ r, 0 ≤ W r) ∧ ∀ {N : ℕ} {k : Scale N}
      (G : StationAngularLattice k p l A u D) (M : StationOddMenu k O)
      (R : Fin 5 → Matrix (Fin k.cols × Fin k.s) (Fin k.cols × Fin k.s) ℝ),
      (∀ d, M.test d = stationAngularMix (fun i => (T d).raw N (G.m i)) (R d)) →
      (∀ d, ‖R d‖ ≤ K) → ∀ (P : Layout k) (a : P.Ports → Bool → ℝ) (r : ℕ),
        (∑' m, (angular m)^r * M.modeMass P a m) ≤ W r*(N:ℝ)^(2*r) * ∑ i, ∑ s, (a i s)^2 := by
  choose C hC hRaw using fun r d => (T d).raw_moment l A u D r
  let c (r : ℕ) := ∑ d, C r d
  have hc (r : ℕ) : 0 ≤ c r := Finset.sum_nonneg fun d _ => hC r d
  refine ⟨fun r => c r*K^2,fun r => mul_nonneg (hc r) (sq_nonneg _),?_⟩
  intro N k G M R hR hK P a r
  have h := M.moment_bound hO hR (mul_nonneg (hc r) (pow_nonneg (Nat.cast_nonneg N) (2*r)))
    hK (Polynomial.X^r) (fun d v => (hRaw r d G v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C r)
          (fun e _ => hC r e) (Finset.mem_univ d)) (by positivity))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))) P a
  simpa only [Polynomial.eval_pow,Polynomial.eval_X,mul_right_comm (c r) K,
    mul_right_comm (c r) ((N:ℝ)^(2*r))] using h

end QG.Scalar.Measurements.Stations
