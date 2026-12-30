import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import QG.Scalar.Scattering.Transport.FieldIntegral
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Stability of field-family actions under bounded self-adjoint perturbations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel StrongVolterra

variable {c : Constants} {x : Realized c}

/-- The free group is eventually continuous at zero uniformly over each
finite field family. -/
def FieldContinuous (x : Realized c) (out : Bool) (G : BoundedInteraction.Group x.H) : Prop :=
  ∀ u ∈ fieldFamilies x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ t in times out, ∀ r : ℝ, |r| < δ → ‖G.U r (u t) - u t‖ ≤ ε

private theorem fieldVolterra_mul_le {A d ε : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d)
    (h : d ≤ ε / (A + 1)) : A * d ≤ ε := by
  calc
    A * d ≤ (A + 1) * d :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd
    _ ≤ (A + 1) * (ε / (A + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private theorem fieldContinuous_close {out : Bool} {G : BoundedInteraction.Group x.H}
    (hc : FieldContinuous x out G) {u : ℝ → x.H.E}
    (hu : u ∈ fieldClose out (fieldFamilies x)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in times out, ∀ r : ℝ, |r| < δ →
      ‖G.U r (u t) - u t‖ ≤ ε := by
  obtain ⟨v, hv, huv⟩ := hu (ε / 4) (by positivity)
  obtain ⟨δ, hδ, hvδ⟩ := hc v hv (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [huv, hvδ] with t ht hvt
  intro r hr
  have hdist : ‖G.U r (u t) - G.U r (v t)‖ = ‖u t - v t‖ := by
    rw [← map_sub, (G.U r).norm_map]
  calc
    ‖G.U r (u t) - u t‖ ≤ ‖G.U r (u t) - G.U r (v t)‖ +
        ‖G.U r (v t) - v t‖ + ‖v t - u t‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (v t) _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (G.U r (v t)) _) le_rfl)
    _ ≤ ε / 4 + ε / 2 + ε / 4 := by
      rw [hdist, norm_sub_rev (v t)]
      exact add_le_add (add_le_add ht (hvt r hr)) ht
    _ = ε := by ring

private theorem fieldGroup_difference (G : BoundedInteraction.Group x.H) (r s : ℝ)
    (v : x.H.E) : ‖G.U r v - G.U s v‖ = ‖G.U (r - s) v - v‖ := by
  calc
    _ = ‖G.U s (G.U (r - s) v - v)‖ := by
      rw [map_sub, G.add, show s + (r - s) = r by ring]
    _ = _ := (G.U s).norm_map _

private theorem fieldCoefficient_oscillation {out : Bool}
    (G : BoundedInteraction.Group x.H) (B : Op x.H) (hc : FieldContinuous x out G)
    (hg : ∀ s, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U s)))
    (hb : FieldAction out (fieldFamilies x) (fieldFamilies x) B)
    (u : ℝ → x.H.E) (hu : u ∈ fieldClose out (fieldFamilies x)) (s ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in times out, ∀ r : ℝ, |r - s| < δ →
      ‖(G.coefficient B).op r (u t) - (G.coefficient B).op s (u t)‖ ≤ ε := by
  let v (t : ℝ) := Complex.I • B (G.U s (u t))
  have hv : v ∈ fieldClose out (fieldFamilies x) :=
    (hb.smul Complex.I).close ((hg s).close hu)
  obtain ⟨d₁, hd₁, h₁⟩ := fieldContinuous_close hc hu (ε / 2 / (‖B‖ + 1)) (by positivity)
  obtain ⟨d₂, hd₂, h₂⟩ := fieldContinuous_close hc hv (ε / 2) (half_pos hε)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  intro r hr
  have hr₁ := hr.trans_le (min_le_left _ _)
  have hr₂ := hr.trans_le (min_le_right _ _)
  rw [G.coefficient_apply, G.coefficient_apply]
  change ‖G.U (-r) (Complex.I • B (G.U r (u t))) - G.U (-s) (v t)‖ ≤ ε
  calc
    _ ≤ ‖G.U (-r) (Complex.I • B (G.U r (u t))) - G.U (-r) (v t)‖ +
        ‖G.U (-r) (v t) - G.U (-s) (v t)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := by
      apply add_le_add
      · rw [← map_sub, (G.U (-r)).norm_map, show v t = Complex.I • B (G.U s (u t)) from rfl,
          ← smul_sub, norm_smul, Complex.norm_I, one_mul, ← map_sub]
        refine (B.le_opNorm _).trans (fieldVolterra_mul_le (norm_nonneg _) (norm_nonneg _) ?_)
        rw [fieldGroup_difference]
        exact ht₁ (r - s) hr₁
      · rw [fieldGroup_difference]
        apply ht₂
        rwa [show -r - -s = -(r - s) by ring, abs_neg]
    _ = ε := add_halves ε

private theorem fieldVolterra_term_oscillation (K : Coefficient x.H)
    (u : ℝ → x.H.E) {C : ℝ} (hC : ∀ t, ‖u t‖ ≤ C)
    (n : ℕ) (s ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |r - s| < δ →
      ‖K.term (u t) n r - K.term (u t) n s‖ ≤ ε := by
  cases n with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ => by simp [Coefficient.term, hε.le]⟩
  | succ n =>
    let R := |s| + 1
    let D := (K.bound : ℝ) * (((K.bound : ℝ) * R)^n / (n.factorial : ℝ) * C)
    have hC₀ := (norm_nonneg (u 0)).trans (hC 0)
    have hD : 0 ≤ D := by dsimp [D, R]; positivity
    refine ⟨min 1 (ε / (D + 1)), lt_min zero_lt_one (by positivity), ?_⟩
    intro t r hr
    have hr₁ := hr.trans_le (min_le_left _ _)
    have hrε := (hr.trans_le (min_le_right _ _)).le
    have hf := K.continuous_apply (K.continuous_term (u t) n)
    change ‖(∫ q in 0..r, K.op q (K.term (u t) n q)) -
      ∫ q in 0..s, K.op q (K.term (u t) n q)‖ ≤ ε
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 r)
      (hf.intervalIntegrable 0 s)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) ?_).trans
      (fieldVolterra_mul_le hD (abs_nonneg _) hrε)
    intro q hq
    have hqR : |q| ≤ R := by
      have hqr := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hq)
      calc
        |q| = |q - s + s| := by rw [sub_add_cancel]
        _ ≤ |q - s| + |s| := abs_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    refine ((K.op q).le_of_opNorm_le (K.norm_le q) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (K.norm_term_le (u t) n q) K.bound.coe_nonneg).trans ?_
    dsimp [D]
    gcongr
    exact hC t

private theorem fieldVolterra_solve {out : Bool}
    (G : BoundedInteraction.Group x.H) (B : Op x.H) (hc : FieldContinuous x out G)
    (hg : ∀ s, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U s)))
    (hb : FieldAction out (fieldFamilies x) (fieldFamilies x) B)
    (u : ℝ → x.H.E) (hu : u ∈ fieldFamilies x) (s : ℝ) :
    (fun t => (G.coefficient B).solve (u t) s) ∈ fieldClose out (fieldFamilies x) := by
  let K := G.coefficient B
  obtain ⟨C, hC⟩ := fieldFamilies_bounded hu
  have hK (r : ℝ) : FieldAction out (fieldFamilies x) (fieldFamilies x) (K.op r) :=
    (hg (-r)).comp ((hb.smul Complex.I).comp (hg r))
  have hterm (n : ℕ) (r : ℝ) :
      (fun t => K.term (u t) n r) ∈ fieldClose out (fieldFamilies x) := by
    induction n generalizing r with
    | zero => exact fieldClose_base out hu
    | succ n ih =>
      change (fun t => ∫ q in 0..r, K.op q (K.term (u t) n q)) ∈
        fieldClose out (fieldFamilies x)
      apply fieldClose_intervalIntegral (fun q t => K.op q (K.term (u t) n q))
        (fun t => K.continuous_apply (K.continuous_term (u t) n))
        (fun q => (hK q).close (ih q)) _ 0 r
      intro q ε hε
      obtain ⟨d₁, hd₁, h₁⟩ := fieldVolterra_term_oscillation K u hC n q
        (ε / 2 / ((K.bound : ℝ) + 1)) (by positivity)
      obtain ⟨d₂, hd₂, h₂⟩ := fieldCoefficient_oscillation G B hc hg hb
        (fun t => K.term (u t) n q) (ih q) q (ε / 2) (half_pos hε)
      refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
      filter_upwards [h₂] with t ht
      intro p hp
      calc
        ‖K.op p (K.term (u t) n p) - K.op q (K.term (u t) n q)‖ ≤
          ‖K.op p (K.term (u t) n p) - K.op p (K.term (u t) n q)‖ +
          ‖K.op p (K.term (u t) n q) - K.op q (K.term (u t) n q)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / 2 + ε / 2 := by
          apply add_le_add
          · rw [← map_sub]
            refine ((K.op p).le_of_opNorm_le (K.norm_le p) _).trans
              (fieldVolterra_mul_le K.bound.coe_nonneg (norm_nonneg _) ?_)
            exact h₁ t p (hp.trans_le (min_le_left _ _))
          · exact ht p (hp.trans_le (min_le_right _ _))
        _ = ε := add_halves ε
  let major (n : ℕ) := ((K.bound : ℝ) * |s|)^n / (n.factorial : ℝ) * C
  have hmajor : Summable major :=
    (Real.summable_pow_div_factorial ((K.bound : ℝ) * |s|)).mul_right C
  have hbound (n : ℕ) (t : ℝ) : ‖K.term (u t) n s‖ ≤ major n :=
    (K.norm_term_le (u t) n s).trans (mul_le_mul_of_nonneg_left (hC t) (by positivity))
  have hunif := tendstoUniformly_tsum_nat hmajor hbound
  apply fieldClose_approx
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif ε hε).exists
  refine ⟨∑ n ∈ Finset.range N, (fun t => K.term (u t) n s),
    (fieldClose out (fieldFamilies x)).sum_mem (fun n _ => hterm n s),
    Eventually.of_forall fun t => ?_⟩
  simpa only [Coefficient.solve, Finset.sum_apply, dist_eq_norm] using (hN t).le

private theorem fieldPerturb_continuous {out : Bool} (G : BoundedInteraction.Group x.H)
    (B : Op x.H) (hB : IsSelfAdjoint B) (hc : FieldContinuous x out G) :
    FieldContinuous x out (G.perturb B hB) := by
  intro u hu ε hε
  obtain ⟨C, hC⟩ := fieldFamilies_bounded hu
  obtain ⟨d, hd, h⟩ := hc u hu (ε / 2) (half_pos hε)
  let A := ‖B‖ * C
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) ((norm_nonneg (u 0)).trans (hC 0))
  refine ⟨min d (ε / 2 / (A + 1)), lt_min hd (by positivity), ?_⟩
  filter_upwards [h] with t ht
  intro r hr
  have hsmall :
      ‖∫ s in 0..r, G.U (r - s) (Complex.I • B (G.orbit B s (u t)))‖ ≤ ε / 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) ?_).trans ?_
    · intro s _
      rw [norm_map, norm_smul, Complex.norm_I, one_mul]
      refine (B.le_opNorm _).trans ?_
      rw [G.orbit_norm hB]
      exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)
    · rw [sub_zero]
      exact fieldVolterra_mul_le hA (abs_nonneg _) (hr.trans_le (min_le_right _ _)).le
  rw [G.perturb_apply, G.orbit_duhamel, add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add (ht r (hr.trans_le (min_le_left _ _))) hsmall).trans_eq
    (add_halves ε))

/-- Bounded self-adjoint perturbation preserves eventual continuity and the
field-family action of a strongly continuous unitary group. -/
theorem fieldPerturb {out : Bool} (G : BoundedInteraction.Group x.H) (B : Op x.H)
    (hB : IsSelfAdjoint B) (hc : FieldContinuous x out G)
    (hg : ∀ s, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U s)))
    (hb : FieldAction out (fieldFamilies x) (fieldFamilies x) B) :
    FieldContinuous x out (G.perturb B hB) ∧ ∀ s,
      FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp ((G.perturb B hB).U s)) := by
  refine ⟨fieldPerturb_continuous G B hB hc, fun s u hu => ?_⟩
  change (fun t => G.U s ((G.coefficient B).solve (u t) s)) ∈ fieldClose out (fieldFamilies x)
  exact (hg s).close (fieldVolterra_solve G B hc hg hb u hu s)

end QG.Scalar.Scattering
