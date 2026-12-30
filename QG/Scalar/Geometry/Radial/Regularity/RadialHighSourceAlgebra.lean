import QG.Scalar.Geometry.Radial.Evolution.RadialScalarJetAlgebra
import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarJetRays

/-! Fixed-order prices for the pointwise polynomial expressions in the
normalized scalar constraint and the normalized lapse trace. -/

noncomputable section
open Matrix Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar

open QG.ScalarModel QG.Geometry
open private gammaJet from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι : Type*} {m : ℕ} {N : ι → ℝ}

def BaseRate (m : ℕ) (f : ScalarRay ι) : Prop :=
  ∃ B ≥ 0, ∀ a, CoefficientJets m B (f a 0) ∧ RateJets m B (f a 0)

theorem BaseRate.of_rate {f : ScalarRay ι} (hf : RateRay m N f) : BaseRate m f := by
  obtain ⟨B, hB, d, h⟩ := hf
  exact ⟨B, hB, fun a => ⟨(h a).2.1, (h a).2.2.1⟩⟩

theorem BaseRate.sub {f g : ScalarRay ι} (hf : BaseRate m f) (hg : BaseRate m g) :
    BaseRate m (f - g) := by
  obtain ⟨B, hB, h⟩ := hf
  obtain ⟨C, hC, k⟩ := hg
  refine ⟨B + C, add_nonneg hB hC, fun a => ⟨?_, ?_⟩⟩
  · simpa only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, neg_one_smul, norm_neg, norm_one, one_mul] using
      (h a).1.add ((k a).1.scale (-1))
  · simpa only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, neg_one_smul, norm_neg, norm_one, one_mul] using
      (h a).2.add ((k a).2.scale (-1))

theorem CoefficientRay.sub {f g : ScalarRay ι} (hf : CoefficientRay m N f) (hg : CoefficientRay m N g) :
    CoefficientRay m N (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hf.add (hg.scale (-1))

theorem CoefficientRay.frozen (hN : ∀ a, 0 ≤ N a) {F : ι → Function3}
    (hF : ∃ B ≥ 0, ∀ a, CoefficientJets m B (F a) ∧ ValueJets m B (F a)) :
    CoefficientRay m N (fun a _ x => F a x) := by
  obtain ⟨B, hB, h⟩ := hF
  refine ⟨B, hB, 0, fun a => ⟨fun x => hasDerivAt_const 0 (F a x), (h a).1, (h a).2, ?_⟩⟩
  refine ⟨fun _ => contDiff_const, fun _ => ?_, fun l _ _ => ?_⟩
  · change ‖(0 : ℝ)‖ ≤ B * N a
    simpa using mul_nonneg hB (hN a)
  · change MemLp (spatialDerivative (0 : Function3) l) 2 volume ∧
      lpNorm (spatialDerivative (0 : Function3) l) 2 volume ≤ B * N a
    simpa only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and] using mul_nonneg hB (hN a)

theorem CoefficientRay.zero_mul_frozen {f g : ScalarRay ι} (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay m N f) (hzero : ∀ a x, f a 0 x = 0)
    (hd : ∀ a x, DifferentiableAt ℝ (fun s => g a s x) 0)
    (hg : ∃ C ≥ 0, ∀ a, CoefficientJets m C (g a 0) ∧ RateJets m C (g a 0)) :
    RateRay m N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, hv⟩ := hg
  let D := (2 ^ m) * (B * C)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, fun a x => g a 0 x * u a x, fun a => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · simpa only [hzero, zero_mul, add_zero, mul_comm (g a 0 x)] using ((hu a).1 x).fun_mul (hd a x).hasDerivAt
  · change CoefficientJets m D (fun x => f a 0 x * g a 0 x)
    rw [show (fun x => f a 0 x * g a 0 x) = 0 by funext x; simp [hzero]]
    exact ⟨fun _ => contDiff_const, fun l _ x => by rw [spatialDerivative_zero]; simpa using hD⟩
  · change RateJets m D (fun x => f a 0 x * g a 0 x)
    rw [show (fun x => f a 0 x * g a 0 x) = 0 by funext x; simp [hzero]]
    exact ⟨fun _ => contDiff_const, fun l _ => by
      simpa only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and] using hD⟩
  · have h := (hv a).1.mul_value (hv a).2 (hu a).2.2.2 hC (mul_nonneg hB (hN a))
    convert h using 1
    dsimp only [D]
    ring

theorem coefficient_matrix_mul_rate {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (B a s x * P a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ (fun k _ => (hB i k).mul_rate hN (hP k j))

theorem rate_matrix_mul_coefficient {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j))
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (P a s x * B a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ (fun k _ => (hP i k).mul_coefficient hN (hB k j))

theorem rate_matrix_mul_rate {P Q : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j))
    (hQ : ∀ i j, RateRay m N (fun a s x => Q a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (P a s x * Q a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ (fun k _ => (hP i k).mul hN (hQ k j))

theorem coefficient_dot_rate {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j)) :
    RateRay m N (fun a s x => dot3 (B a s x) (P a s x)) := by
  exact RateRay.fun_sum Finset.univ (fun i _ =>
    RateRay.fun_sum Finset.univ (fun j _ => (hB i j).mul_rate hN (hP i j)))

theorem rate_dot_rate {P Q : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j))
    (hQ : ∀ i j, RateRay m N (fun a s x => Q a s x i j)) :
    RateRay m N (fun a s x => dot3 (P a s x) (Q a s x)) := by
  exact RateRay.fun_sum Finset.univ (fun i _ =>
    RateRay.fun_sum Finset.univ (fun j _ => (hP i j).mul hN (hQ i j)))

private theorem rate_square {f : ScalarRay ι} (hN : ∀ a, 0 ≤ N a) (hf : RateRay m N f) :
    RateRay m N (fun a s x => f a s x ^ 2) := by
  simpa only [pow_two] using hf.mul hN hf

private theorem rate_div_const {f : ScalarRay ι} (hf : RateRay m N f) (r : ℝ) :
    RateRay m N (fun a s x => f a s x / r) := by
  have he : (fun a s x => f a s x / r) = r⁻¹ • f := by
    funext a s x
    change f a s x / r = r⁻¹ * f a s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

private theorem coefficient_div_const {f : ScalarRay ι} (hf : CoefficientRay m N f) (r : ℝ) :
    CoefficientRay m N (fun a s x => f a s x / r) := by
  have he : (fun a s x => f a s x / r) = r⁻¹ • f := by
    funext a s x
    change f a s x / r = r⁻¹ * f a s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

theorem radial_flat_connection_price {D : MetricJetRay ι}
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j))
    (a i j : Axis) :
    RateRay m N (fun t s x =>
      (D t s x i a j + D t s x j a i - D t s x a i j) / 2) :=
  rate_div_const (((hD i a j).add (hD j a i)).sub (hD a i j)) 2

theorem radial_christoffel_rate_price {B : MatrixRay ι} {D : MetricJetRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j)) (a i j : Axis) :
    RateRay m N (fun t s x => gammaJet (B t s x) (D t s x) a i j) :=
  RateRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul_rate hN (radial_flat_connection_price hD b i j)

private theorem radial_christoffel_product_price {B : MatrixRay ι} {D : MetricJetRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, RateRay m N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j)) (a i j : Axis) :
    RateRay m N (fun t s x => gammaJet (B t s x) (D t s x) a i j) :=
  RateRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul hN (radial_flat_connection_price hD b i j)

theorem radial_ricci_first_price {B : MatrixRay ι} {D : MetricJetRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j)) (i j : Axis) :
    RateRay m N (fun t s x => radialRicciFirst (B t s x) (D t s x) i j) := by
  have h1 (k a b : Axis) : RateRay m N (fun t s x => (-(B t s x * D t s x k * B t s x)) a b) := by
    simp only [Matrix.neg_apply]
    change RateRay m N (-(fun t s x => (B t s x * D t s x k * B t s x) a b))
    simpa only [neg_one_smul] using
      (rate_matrix_mul_coefficient hN (coefficient_matrix_mul_rate hN hB (hD k)) hB a b).scale (-1)
  exact RateRay.fun_sum Finset.univ fun k _ =>
    ((radial_christoffel_product_price hN (h1 k) hD k i j).sub
      (radial_christoffel_product_price hN (h1 j) hD k i k)).add
      (RateRay.fun_sum Finset.univ fun l _ =>
        ((radial_christoffel_rate_price hN hB hD k k l).mul hN
          (radial_christoffel_rate_price hN hB hD l i j)).sub
        ((radial_christoffel_rate_price hN hB hD k j l).mul hN
          (radial_christoffel_rate_price hN hB hD l i k)))

theorem radial_kinetic_quadratic_price {H P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hH : ∀ i j, CoefficientRay m N (fun a s x => H a s x i j))
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j)) :
    RateRay m N (fun a s x => radialKineticQuadratic (H a s x) (P a s x)) :=
  (rate_dot_rate hN hP (rate_matrix_mul_coefficient hN
    (coefficient_matrix_mul_rate hN hH hP) hH)).sub
      (rate_div_const (rate_square hN (coefficient_dot_rate hN hH hP)) 2)

theorem radial_gradPair_price {B : MatrixRay ι} {a : Axis → ScalarRay ι}
    (hN : ∀ t, 0 ≤ N t)
    (hB : ∀ i j, CoefficientRay m N (fun t s x => B t s x i j))
    (ha : ∀ i, RateRay m N (a i)) :
    RateRay m N (fun t s x => gradPair (B t s x) (fun i => a i t s x)) :=
  RateRay.fun_sum Finset.univ fun i _ => RateRay.fun_sum Finset.univ fun j _ =>
    ((hB i j).mul_rate hN (ha i)).mul hN (ha j)

theorem radial_shell_curvature_price {H B P : MatrixRay ι}
    {dInv q : ScalarRay ι} {a : Axis → ScalarRay ι} (γ : ℝ)
    (hN : ∀ t, 0 ≤ N t)
    (hH : ∀ i j, CoefficientRay m N (fun t s x => H t s x i j))
    (hB : ∀ i j, CoefficientRay m N (fun t s x => B t s x i j))
    (hP : ∀ i j, RateRay m N (fun t s x => P t s x i j))
    (hdInv : CoefficientRay m N dInv) (hq : RateRay m N q) (ha : ∀ i, RateRay m N (a i)) :
    RateRay m N (fun t s x => radialOnShellCurvature γ (dInv t s x) (H t s x)
      (B t s x) (P t s x) (q t s x) (fun i => a i t s x)) := by
  simp only [radialOnShellCurvature, show ∀ r : ℝ, γ * r / 2 = (γ / 2) * r
    from fun r => by ring]
  exact ((((radial_kinetic_quadratic_price hN hH hP).scale (γ ^ 2)).add
    ((rate_square hN hq).scale (γ / 2))).mul_coefficient hN hdInv).add
      ((radial_gradPair_price hN hB ha).scale (γ / 2))

theorem radial_scalar_remainder_price {B : MatrixRay ι} {D : MetricJetRay ι}
    {F : SecondConnectionRay ι} {b : ι → Function3} (hN : ∀ t, 0 ≤ N t)
    (hB : ∀ i j, CoefficientRay m N (fun t s x => B t s x i j))
    (hD : ∀ k i j, RateRay m N (fun t s x => D t s x k i j))
    (hb : CoefficientRay m N (fun t _ x => b t x))
    (hzero : ∀ t x, B t 0 x = b t x • (1 : Mat3))
    (hF : ∀ k a i j, BaseRate m (fun t s x => F t s x k a i j))
    (hFd : ∀ k a i j t x, DifferentiableAt ℝ (fun s => F t s x k a i j) 0) :
    RateRay m N (fun t s x => radialScalarRemainder (b t x) (B t s x) (D t s x) (F t s x)) := by
  have h₁ : RateRay m N (fun t s x =>
      ∑ i, ∑ j, B t s x i j * radialRicciFirst (B t s x) (D t s x) i j) :=
    RateRay.fun_sum Finset.univ fun i _ => RateRay.fun_sum Finset.univ fun j _ =>
      (hB i j).mul_rate hN (radial_ricci_first_price hN hB hD i j)
  have h₂ (i j k a : Axis) : RateRay m N (fun t s x =>
      (B t s x i j * B t s x k a - (b t x * kr i j) * (b t x * kr k a)) *
      (F t s x k a i j - F t s x j a i k)) := by
    have hc (i j : Axis) : CoefficientRay m N (fun t _ x => b t x * kr i j) :=
      hb.mul hN (CoefficientRay.const hN _)
    have hd := ((hB i j).mul hN (hB k a)).sub ((hc i j).mul hN (hc k a))
    apply hd.zero_mul_frozen hN
    · intro t x
      simp [hzero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, kr]
    · exact fun t x => (hFd k a i j t x).sub (hFd j a i k t x)
    · exact (hF k a i j).sub (hF j a i k)
  exact h₁.add (RateRay.fun_sum Finset.univ fun i _ =>
    RateRay.fun_sum Finset.univ fun j _ => RateRay.fun_sum Finset.univ fun k _ =>
      RateRay.fun_sum Finset.univ fun a _ => h₂ i j k a)

theorem radial_normalized_pressure_price {H B P : MatrixRay ι}
    {dInv q : ScalarRay ι} {a : Axis → ScalarRay ι} (γ : ℝ)
    (hN : ∀ t, 0 ≤ N t)
    (hH : ∀ i j, CoefficientRay m N (fun t s x => H t s x i j))
    (hB : ∀ i j, CoefficientRay m N (fun t s x => B t s x i j))
    (hP : ∀ i j, RateRay m N (fun t s x => P t s x i j))
    (hdInv : CoefficientRay m N dInv) (hq : RateRay m N q) (ha : ∀ i, RateRay m N (a i)) :
    RateRay m N (fun t s x => radialNormalizedPressureTrace γ (dInv t s x)
      (H t s x) (B t s x) (P t s x) (q t s x) (fun i => a i t s x)) := by
  have hPHP := rate_matrix_mul_rate hN (rate_matrix_mul_coefficient hN hP hH) hP
  have hHP := coefficient_dot_rate hN hH hP
  have hQ := radial_kinetic_quadratic_price hN hH hP
  have hgrad := radial_gradPair_price hN hB ha
  have hπ := (rate_square hN hq).mul_coefficient hN hdInv
  have hBa (i : Axis) : RateRay m N (fun t s x => ∑ k, B t s x i k * a k t s x) :=
    RateRay.fun_sum Finset.univ fun k _ => (hB i k).mul_rate hN (ha k)
  have hg (i : Axis) :=
    ((hPHP i i).scale 2).sub (hHP.mul hN (hP i i)) |>.sub
      (rate_div_const ((hB i i).mul_rate hN hQ) 2)
  have h1 (i : Axis) := ((hdInv.scale (γ ^ 2)).mul_rate hN (hg i))
  have h2 (i : Axis) :=
    ((rate_div_const ((hgrad.sub hπ).mul_coefficient hN (hB i i)) 4).sub
      (rate_div_const (rate_square hN (hBa i)) 2)).scale γ
  exact RateRay.fun_sum Finset.univ fun i _ => (h1 i).add (h2 i)

theorem radial_trace_lapse_coefficient_price {B : MatrixRay ι} (hN : ∀ t, 0 ≤ N t)
    (hB : ∀ i j, CoefficientRay m N (fun t s x => B t s x i j)) (k l : Axis) :
    CoefficientRay m N (fun t s x => radialTraceLapseCoefficient (B t s x) k l) :=
  CoefficientRay.fun_sum hN Finset.univ fun i _ =>
    ((hB i i).mul hN (hB k l)).sub ((hB i k).mul hN (hB i l))

theorem radial_normalized_gauge_price {H B P R EN : MatrixRay ι} {D : MetricJetRay ι}
    {dInv vInv q n S L : ScalarRay ι} {a dN : Axis → ScalarRay ι} {b : ι → Function3}
    (γ : ℝ) (hN : ∀ t, 0 ≤ N t)
    (hH : ∀ i j, CoefficientRay m N (fun t s x => H t s x i j))
    (hB : ∀ i j, CoefficientRay m N (fun t s x => B t s x i j))
    (hP : ∀ i j, RateRay m N (fun t s x => P t s x i j))
    (hD : ∀ k i j, RateRay m N (fun t s x => D t s x k i j))
    (hb : CoefficientRay m N (fun t _ x => b t x))
    (hzero : ∀ t x, B t 0 x = b t x • (1 : Mat3))
    (hdInv : CoefficientRay m N dInv) (hvInv : CoefficientRay m N vInv)
    (hq : RateRay m N q) (ha : ∀ i, RateRay m N (a i))
    (hn : CoefficientRay m N n) (hdN : ∀ i, RateRay m N (dN i))
    (hR : ∀ k l, BaseRate m (fun t s x => R t s x k l))
    (hRd : ∀ k l t x, DifferentiableAt ℝ (fun s => R t s x k l) 0)
    (hEN : ∀ k l, BaseRate m (fun t s x => EN t s x k l))
    (hENd : ∀ k l t x, DifferentiableAt ℝ (fun s => EN t s x k l) 0)
    (hS : RateRay m N S) (hL : RateRay m N L) :
    RateRay m N (fun t s x => radialNormalizedGaugeSource γ (b t x) (dInv t s x) (vInv t s x)
      (H t s x) (B t s x) (P t s x) (D t s x) (q t s x) (fun k => a k t s x)
      (n t s x) (fun k => dN k t s x) (EN t s x) (R t s x) (S t s x) (L t s x)) := by
  have hp := radial_normalized_pressure_price γ hN hH hB hP hdInv hq ha
  have hLB := radial_trace_lapse_coefficient_price hN hB
  have hBS : RateRay m N (fun t s x => (b t x - (∑ i, B t s x i i) / 2) * S t s x) :=
    (hb.sub (coefficient_div_const (CoefficientRay.fun_sum hN Finset.univ (fun i _ => hB i i)) 2)).mul_rate hN hS
  have hRD (k l : Axis) : RateRay m N (fun t s x =>
      radialTraceRicciDefect (b t x) (B t s x) k l * R t s x k l) := by
    have hd : CoefficientRay m N (fun t s x => radialTraceRicciDefect (b t x) (B t s x) k l) :=
      (CoefficientRay.fun_sum hN Finset.univ (fun i _ => (hB i k).mul hN (hB i l))).sub
        (hb.mul hN (hB k l))
    refine hd.zero_mul_frozen hN (fun t x => ?_) (hRd k l) (hR k l)
    rw [hzero]
    exact radial_trace_ricci_defect_zero _ _ _
  have hLD (k l : Axis) : RateRay m N (fun t s x =>
      (radialTraceLapseCoefficient (B t s x) k l - 2 * b t x ^ 2 * kr k l) * EN t s x k l) := by
    have hb2 (k l : Axis) : CoefficientRay m N (fun t _ x => 2 * b t x ^ 2 * kr k l) := by
      simp only [pow_two]
      exact ((CoefficientRay.const hN 2).mul hN (hb.mul hN hb)).mul hN (CoefficientRay.const hN _)
    refine ((hLB k l).sub (hb2 k l)).zero_mul_frozen hN (fun t x => ?_) (hENd k l) (hEN k l)
    rw [hzero, radial_trace_lapse_coefficient_conformal, sub_self]
  have hGC (k l : Axis) : RateRay m N (fun t s x => radialTraceLapseCoefficient (B t s x) k l *
      (∑ j, gammaJet (B t s x) (D t s x) j k l * dN j t s x)) :=
    (hLB k l).mul_rate hN (RateRay.fun_sum Finset.univ (fun j _ =>
      (radial_christoffel_rate_price hN hB hD j k l).mul hN (hdN j)))
  have h₂ := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ => hRD k l
  have h₃ := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ => hLD k l
  have h₄ := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ => hGC k l
  exact ((((hvInv.scale γ).mul_rate hN hL).sub (hn.mul_rate hN ((hBS.add h₂).add hp))).sub h₃).add h₄

theorem CoefficientRay.base_frozen {f : ScalarRay ι} (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay m N f) : CoefficientRay m N (fun a _ => f a 0) := by
  obtain ⟨B,hB,_,h⟩ := hf
  exact CoefficientRay.frozen hN ⟨B,hB,fun a => ⟨(h a).2.1,(h a).2.2.1⟩⟩

theorem CoefficientRay.sub_base_mul {f g : ScalarRay ι} (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay m N f) (hg : BaseRate m g)
    (hd : ∀ a x, DifferentiableAt ℝ (fun s => g a s x) 0) :
    RateRay m N (fun a s x => (f a s x - f a 0 x) * g a s x) := by
  exact (hf.sub (hf.base_frozen hN)).zero_mul_frozen hN (fun _ _ => sub_self _) hd hg

theorem BaseRate.of_zero {f : ScalarRay ι} (hf : ∀ a, f a 0 = 0) : BaseRate m f := by
  obtain ⟨B,hB,h⟩ := BaseRate.of_rate (RateRay.zero (ι := ι) (m := m) (N := fun _ => 0))
  exact ⟨B,hB,fun a => (hf a).symm ▸ h a⟩

end QG.Scalar.Geometry.Dirichlet.HighScalar
