import QG.Geometry.Constraints.LocalGenerator
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! The lapse–lapse Hamiltonian bracket in the spatial coordinate chart. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity
open scoped ContDiff Topology

private theorem dot3_scale_right (r : ℝ) (A B : Mat3) :
    dot3 A (r • B) = r * dot3 A B := by
  rw [dot3_comm, dot3_scale, dot3_comm B A]

private theorem dot3_sub_right (A B C : Mat3) :
    dot3 A (B - C) = dot3 A B - dot3 A C := by
  rw [dot3_comm, dot3_sub_left, dot3_comm B A, dot3_comm C A]

/-- The trace correction in the kinetic speed cancels the trace part of
the covariant lapse Hessian in dimension three. -/
private theorem hessian_speed (c : Constants) {h P S : Mat3} (hs : h.IsSymm)
    (hp : 0 < h.det) :
    Real.sqrt h.det / c.gamma *
      dot3 (dot3 h⁻¹ S • h⁻¹ - raised h⁻¹ S) (speed c.gamma h P) =
      -2 * dot3 P S := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hp.ne'
  have hl : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul _ hu
  have hr : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hh : dot3 h⁻¹ h = 3 := by
    rw [dot3_trace, hs.inv.eq, hl]
    simp [Axis]
  have hph : dot3 h⁻¹ (h * P * h) = dot3 h P := by
    rw [dot3_mul_right, hs.eq, hl, dot3_mul_left, hs.eq, Matrix.mul_one]
  have hP : dot3 (raised h⁻¹ S) (h * P * h) = dot3 P S := by
    rw [← raised_pair hs.inv]
    simp only [Matrix.mul_assoc, hr, Matrix.mul_one]
    rw [← Matrix.mul_assoc h⁻¹ h P, hl, one_mul]
  have hH : dot3 (raised h⁻¹ S) h = dot3 h⁻¹ S := by
    rw [← raised_pair hs.inv, hl, one_mul]
  simp only [speed, dot3_scale_right (2 * c.gamma / Real.sqrt h.det), dot3_sub_left,
    dot3_sub_right, dot3_scale, dot3_scale_right, hh, hph, hP, hH]
  field_simp [(Real.sqrt_pos.mpr hp).ne', (gamma_pos c).ne']
  ring

private def normalScalarCurrent (h : Metric3) (z : Fields) (i : Axis) (x : Space3) :=
  ∑ j, densInv h x i j * partialD z.phi j x

private theorem normalScalarCurrent_smooth {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) : Current (normalScalarCurrent (z.metric c p) z) := by
  intro i
  exact ContDiff.sum fun j _ => (densInv_smooth H.metric.smooth H.metric.pos i j).mul
    (partialD_smooth (m := 1) H.scalar j)

private theorem generator_lapse {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (m : Function3) (hm : ContDiff ℝ 1 m) (x : Space3) :
    generator c z p m 0 x =
      ⟨m x • speed c.gamma (z.metric c p x) (z.momentum c p x),
        -stress c z p m x, m x * (z.pi x / Real.sqrt (z.metric c p x).det),
        m x * divergence (normalScalarCurrent (z.metric c p) z) x +
          ∑ i, normalScalarCurrent (z.metric c p) z i x * partialD m i x⟩ := by
  have hf : scalarFlow (z.metric c p) z m 0 = transport (normalScalarCurrent (z.metric c p) z) m := by
    funext i y
    simp [scalarFlow, transport, normalScalarCurrent, mul_comm]
  simp only [generator, hf, transport_div _ (normalScalarCurrent_smooth H) hm,
    Pi.zero_apply, zero_mul, add_zero, Finset.sum_const_zero]
  congr 1
  · ext i j
    simp [metricLie, lieMetric]
  · ext i j
    simp [momentumLie]
  · ring

/-- The covector (m,dn-n,dm). -/
def lapseWedge (m n : Function3) (j : Axis) (x : Space3) :=
  m x * partialD n j x - n x * partialD m j x

private theorem lapse_bracket_terms {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {m n : Function3} (hm : ContDiff ℝ 1 m)
    (hn : ContDiff ℝ 1 n) (x : Space3) :
    let h := z.metric c p
    let P := z.momentum c p
    pairing (generator c z p m 0 x) (generator c z p n 0 x) =
      2 * (m x * dot3 (P x) (CurvatureChange.hessian h n x) -
        n x * dot3 (P x) (CurvatureChange.hessian h m x)) +
      ∑ j, z.pi x * (∑ i, (h x)⁻¹ j i * partialD z.phi i x) * lapseWedge m n j x := by
  intro h P
  let v := Real.sqrt (h x).det
  let S := speed c.gamma (h x) (P x)
  let K := fun q => CurvatureChange.hessian h q x
  let B := (h x)⁻¹
  let T := fun q => dot3 B (K q) • B - raised B (K q)
  let A := (v / c.gamma) • (raised B (Matrix.of (ricci3 h x)) - (scalar3 h x / 2) • B) +
    pressure c.gamma (h x) (P x) (z.pi x) (fun i => partialD z.phi i x)
  have hStress (q : Function3) : stress c z p q x = q x • A + (v / c.gamma) • T q := by
    simp only [stress, CurvatureChange.load, A, T, K, B, v, h, P, smul_add, smul_smul]
    rw [mul_comm (Real.sqrt _ / c.gamma)]
    abel
  have hT (q : Function3) : v / c.gamma * dot3 (T q) S = -2 * dot3 (P x) (K q) :=
    hessian_speed c (H.metric.symm x) (H.metric.pos x)
  have hScalar (q : Function3) :
      ∑ i, normalScalarCurrent h z i x * partialD q i x =
        v * ∑ i, (∑ j, B i j * partialD z.phi j x) * partialD q i x := by
    simp only [normalScalarCurrent, densInv, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, B, v]
  have hNegL (D E : Mat3) : dot3 (-D) E = -dot3 D E := by
    simpa only [neg_one_smul, neg_one_mul] using dot3_scale (-1) D E
  have hNegR (D E : Mat3) : dot3 D (-E) = -dot3 D E := by
    rw [dot3_comm, hNegL, dot3_comm E D]
  rw [generator_lapse H m hm, generator_lapse H n hn]
  simp only [pairing, hNegL, hNegR, hStress, dot3_scale, dot3_scale_right,
    dot3_add_left, dot3_add_right]
  rw [dot3_comm S A, dot3_comm S (T n)]
  have hTv (q : Function3) (r : ℝ) :
      v / c.gamma * (r * dot3 (T q) S) = r * (-2 * dot3 (P x) (K q)) := by
    rw [mul_left_comm, hT]
  change -(n x * (m x * dot3 A S) + v / c.gamma * (m x * dot3 (T n) S)) -
      -(n x * (m x * dot3 A S + v / c.gamma * dot3 (T m) S)) +
      m x * (z.pi x / v) * (n x * divergence (normalScalarCurrent h z) x +
        ∑ i, normalScalarCurrent h z i x * partialD n i x) -
      (m x * divergence (normalScalarCurrent h z) x +
        ∑ i, normalScalarCurrent h z i x * partialD m i x) * (n x * (z.pi x / v)) = _
  rw [hTv n, hT m]
  have hs : (∑ j, z.pi x * (∑ i, B j i * partialD z.phi i x) * lapseWedge m n j x) =
      z.pi x * (m x * (∑ i, (∑ j, B i j * partialD z.phi j x) * partialD n i x) -
        n x * (∑ i, (∑ j, B i j * partialD z.phi j x) * partialD m i x)) := by
    simp only [lapseWedge, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum]; ring
  change _ = 2 * (m x * dot3 (P x) (K n) - n x * dot3 (P x) (K m)) + _
  rw [hs]
  rw [hScalar n, hScalar m]
  field_simp [(show v ≠ 0 from (Real.sqrt_pos.mpr (H.metric.pos x)).ne')]
  ring

/-- The raised lapse wedge that tests the momentum constraint. -/
def lapseWedgeShift (h : Metric3) (m n : Function3) (i : Axis) (x : Space3) :=
  ((h x)⁻¹ *ᵥ (fun j => lapseWedge m n j x)) i

/-- The spatial current from the second derivatives of the two lapses. -/
def lapseBracketCurrent (P : Metric3) (m n : Function3) : Vector3 :=
  fun i x => ∑ j, P x i j * lapseWedge m n j x

private theorem lapseWedge_smooth {m n : Function3} (hm : ContDiff ℝ 2 m)
    (hn : ContDiff ℝ 2 n) (j : Axis) : ContDiff ℝ 1 (lapseWedge m n j) :=
  ((hm.of_le (by norm_num)).mul (partialD_smooth (m := 1) hn j)).sub
    ((hn.of_le (by norm_num)).mul (partialD_smooth (m := 1) hm j))

private theorem lapseWedge_compact_left {m n : Function3} (hm : HasCompactSupport m)
    (j : Axis) : HasCompactSupport (lapseWedge m n j) :=
  hm.mul_right.sub ((hm.fderiv_apply ℝ (axis j)).mul_left)

private theorem lapseBracketCurrent_smooth {P : Metric3} {m n : Function3}
    (hP : MatSmooth 1 P) (hm : ContDiff ℝ 2 m) (hn : ContDiff ℝ 2 n) :
    Current (lapseBracketCurrent P m n) :=
  fun i => ContDiff.sum fun j _ => (hP i j).mul (lapseWedge_smooth hm hn j)

private theorem lapseBracketCurrent_compact {P : Metric3} {m n : Function3}
    (hm : HasCompactSupport m) (i : Axis) : HasCompactSupport (lapseBracketCurrent P m n i) :=
  by
    change HasCompactSupport (∑ j, fun x => P x i j * lapseWedge m n j x)
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun j _ => (lapseWedge_compact_left hm j).mul_left

private def covMomentumDiv (h P : Metric3) (x : Space3) (j : Axis) :=
  ∑ i, (entryD P i j i x + ∑ k, gamma3 h x j i k * P x i k)

private theorem lapseWedge_partial {m n : Function3} (hm : ContDiff ℝ 2 m)
    (hn : ContDiff ℝ 2 n) (i j : Axis) (x : Space3) :
    partialD (lapseWedge m n j) i x =
      (m x * partialD (partialD n j) i x - n x * partialD (partialD m j) i x) +
      (partialD m i x * partialD n j x - partialD n i x * partialD m j x) := by
  have hM := (hm.differentiable (by decide)) x
  have hN := (hn.differentiable (by decide)) x
  have hMj := ((partialD_smooth (m := 1) hm j).differentiable one_ne_zero) x
  have hNj := ((partialD_smooth (m := 1) hn j).differentiable one_ne_zero) x
  have hsub : ∀ {f g : Function3}, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      partialD (f - g) i x = partialD f i x - partialD g i x := by
    intro f g hf hg
    simp only [partialD, fderiv_sub hf hg, _root_.sub_apply]
  change partialD ((fun y => m y * partialD n j y) -
    (fun y => n y * partialD m j y)) i x = _
  rw [hsub (f := fun y => m y * partialD n j y) (g := fun y => n y * partialD m j y)
    (hM.mul hNj) (hN.mul hMj), partialD_mul hM hNj, partialD_mul hN hMj]
  ring

private theorem lapseBracketCurrent_div {h P : Metric3} {m n : Function3}
    (hP : MatSmooth 1 P) (hs : ∀ x, (P x).IsSymm)
    (hm : ContDiff ℝ 2 m) (hn : ContDiff ℝ 2 n) (x : Space3) :
    divergence (lapseBracketCurrent P m n) x =
      (m x * dot3 (P x) (CurvatureChange.hessian h n x) -
        n x * dot3 (P x) (CurvatureChange.hessian h m x)) +
      ∑ j, covMomentumDiv h P x j * lapseWedge m n j x := by
  let w := fun j => lapseWedge m n j x
  let K := fun q : Function3 => ∑ i, ∑ j, P x i j * partialD (partialD q j) i x
  let G := fun a : Axis => ∑ i, ∑ j, gamma3 h x a i j * P x i j
  let D := fun j : Axis => ∑ i, entryD P i j i x
  have hdiff (i : Axis) :
      partialD (lapseBracketCurrent P m n i) i x =
        ∑ j, (P x i j * partialD (lapseWedge m n j) i x + w j * entryD P i j i x) := by
    change partialD (fun y => ∑ j, P y i j * lapseWedge m n j y) i x = _
    have hp (j : Axis) := hP.differentiable le_rfl i j x
    have hw (j : Axis) := (lapseWedge_smooth hm hn j).differentiable one_ne_zero x
    rw [partialD_sum _ (f := fun j y => P y i j * lapseWedge m n j y)
      (fun j _ => (hp j).mul (hw j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialD_mul (hp j) (hw j)]
    have he : (fun y => P y i j) = fun y => P y j i :=
      funext fun y => (hs y).apply j i
    rw [he]
    rfl
  have hcross :
      (∑ i, ∑ j, P x i j * (partialD m i x * partialD n j x -
        partialD n i x * partialD m j x)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => P x i j * (partialD n i x * partialD m j x))]
    apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [(hs x).apply j i]
      ring
  have hflat :
      (∑ i, ∑ j, P x i j * (m x * partialD (partialD n j) i x -
        n x * partialD (partialD m j) i x)) = m x * K n - n x * K m := by
    simp only [K, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hD : (∑ i, ∑ j, w j * entryD P i j i x) = ∑ j, D j * w j := by
    rw [Finset.sum_comm]
    simp only [D, Finset.sum_mul, mul_comm (w _)]
  have hcov (q : Function3) :
      dot3 (P x) (CurvatureChange.hessian h q x) =
        K q - ∑ a, G a * partialD q a x := by
    simp only [dot3, CurvatureChange.hessian, Matrix.of_apply, covHess, K, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.mul_sum, G, Finset.sum_mul]
    rw [sum_cycle]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hKG : ∀ j, covMomentumDiv h P x j = D j + G j := by
    intro j
    simp only [covMomentumDiv, Finset.sum_add_distrib, D, G]
  have hwG : (∑ j, G j * w j) =
      m x * (∑ a, G a * partialD n a x) - n x * (∑ a, G a * partialD m a x) := by
    simp only [w, lapseWedge, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [divergence, hdiff, lapseWedge_partial hm hn, mul_add, Finset.sum_add_distrib,
    hcross, hflat, hD, add_zero, hcov, hKG, add_mul]
  rw [show (∑ j, G j * lapseWedge m n j x) = _ from hwG]
  change m x * K n - n x * K m + (∑ j, D j * w j) = _
  ring

private theorem lapseWedgeShift_density {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (m n : Function3) (x : Space3) :
    let h := z.metric c p
    shiftDensity c z p (lapseWedgeShift h m n) x =
      -2 * (∑ j, covMomentumDiv h (z.momentum c p) x j * lapseWedge m n j x) +
      ∑ j, z.pi x * (∑ i, (h x)⁻¹ j i * partialD z.phi i x) * lapseWedge m n j x := by
  intro h
  let w := fun j => lapseWedge m n j x
  let a := fun j => partialD z.phi j x
  let B := (h x)⁻¹
  let D := covMomentumDiv h (z.momentum c p) x
  have hu : IsUnit (h x).det := isUnit_iff_ne_zero.mpr (H.metric.pos x).ne'
  have hB : B.IsSymm := (H.metric.symm x).inv
  have hgrav : (B *ᵥ w) ⬝ᵥ ((h x) *ᵥ D) = D ⬝ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hB.eq, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have hmat : (B *ᵥ w) ⬝ᵥ a = (B *ᵥ a) ⬝ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hB.eq]
  change (∑ i, (B *ᵥ w) i * ((-2 : ℝ) * ((h x) *ᵥ D) i + z.pi x * a i)) =
    -2 * (D ⬝ᵥ w) + ∑ j, z.pi x * (B *ᵥ a) j * w j
  calc
    _ = -2 * ((B *ᵥ w) ⬝ᵥ ((h x) *ᵥ D)) + z.pi x * ((B *ᵥ w) ⬝ᵥ a) := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hgrav, hmat]; simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- Pointwise lapse–lapse bracket with its divergence displayed. -/
theorem lapse_bracket_pointwise {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {m n : Function3} (hm : ContDiff ℝ 2 m)
    (hn : ContDiff ℝ 2 n) (x : Space3) :
    pairing (generator c z p m 0 x) (generator c z p n 0 x) =
      shiftDensity c z p (lapseWedgeShift (z.metric c p) m n) x +
        2 * divergence (lapseBracketCurrent (z.momentum c p) m n) x := by
  rw [lapse_bracket_terms H (hm.of_le (by norm_num)) (hn.of_le (by norm_num)),
    lapseWedgeShift_density H m n, lapseBracketCurrent_div H.momentum H.symmetric hm hn]
  ring

theorem momentumResidual_continuous {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (i : Axis) :
    Continuous (fun x => momentumResidual c z p x i) := by
  let h := z.metric c p
  let P := z.momentum c p
  have hh := H.metric.smooth.of_le (m := 1) (by decide)
  change Continuous (fun x => (-2 : ℝ) * (∑ j, h x i j *
    (∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l))) +
    z.pi x * partialD z.phi i x)
  exact ((continuous_finsetSum _ fun j _ => (hh i j).continuous.mul
    (continuous_finsetSum _ fun k _ => (partialD_continuous (H.momentum j k) k).add
      (continuous_finsetSum _ fun l _ =>
        (christ_smooth H.metric.smooth H.metric.pos k j l).continuous.mul
          (H.momentum k l).continuous))).const_mul _).add
    (H.pi.continuous.mul (partialD_smooth (m := 1) H.scalar i).continuous)

private theorem lapseWedgeShift_integrable {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {m n : Function3} (hm : ContDiff ℝ 2 m)
    (hn : ContDiff ℝ 2 n) (hmK : HasCompactSupport m) :
    Integrable (shiftDensity c z p (lapseWedgeShift (z.metric c p) m n)) := by
  let h := z.metric c p
  have hInv (i j : Axis) : Continuous (fun x => (h x)⁻¹ i j) := by
    convert (densInv_smooth H.metric.smooth H.metric.pos i j).continuous.div
      H.metric.volume.continuous (fun x => (Real.sqrt_pos.mpr (H.metric.pos x)).ne') using 1
    funext x
    simp only [Pi.div_apply, densInv, Matrix.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (H.metric.pos x)).ne', h]
  apply integrable_finsetSum
  intro i hi
  change Integrable (fun x => (∑ j, (h x)⁻¹ i j * lapseWedge m n j x) *
    momentumResidual c z p x i)
  have hc : Continuous (fun x => ∑ j, (h x)⁻¹ i j * lapseWedge m n j x) :=
    continuous_finsetSum _ fun j _ => (hInv i j).mul (lapseWedge_smooth hm hn j).continuous
  have hK : HasCompactSupport (fun x => ∑ j, (h x)⁻¹ i j * lapseWedge m n j x) := by
    change HasCompactSupport (∑ j, fun x => (h x)⁻¹ i j * lapseWedge m n j x)
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun j _ => (lapseWedge_compact_left hmK j).mul_left
  exact (hc.mul (momentumResidual_continuous H i)).integrable_of_hasCompactSupport hK.mul_right

/-- The lapse–lapse bracket under Lebesgue integration. Compactness of the
first lapse suffices even when the generator's lapse is only smooth. -/
theorem lapse_bracket_integral {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {m n : Function3} (hm : ContDiff ℝ 2 m)
    (hn : ContDiff ℝ 2 n) (hmK : HasCompactSupport m) :
    Integrable (fun x => pairing (generator c z p m 0 x) (generator c z p n 0 x)) ∧
      (∫ x, pairing (generator c z p m 0 x) (generator c z p n 0 x)) =
        ∫ x, shiftDensity c z p (lapseWedgeShift (z.metric c p) m n) x := by
  have hJ := QG.Scalar.Geometry.compact_current_integral
    (lapseBracketCurrent_smooth H.momentum hm hn) (lapseBracketCurrent_compact hmK)
  have hD := lapseWedgeShift_integrable H hm hn hmK
  simp only [lapse_bracket_pointwise H hm hn]
  refine ⟨hD.add (hJ.1.const_mul 2), ?_⟩
  rw [integral_add hD (hJ.1.const_mul 2), integral_const_mul, hJ.2, mul_zero, add_zero]

/-- The Hamiltonian constraint tested by a compact lapse has vanishing
lapse–lapse bracket at any smooth solution of the ADM constraints. -/
theorem lapse_bracket_zero {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) (he : z.AdmEquations c p) {m n : Function3}
    (hm : ContDiff ℝ 2 m) (hn : ContDiff ℝ 2 n) (hmK : HasCompactSupport m) :
    (∫ x, pairing (generator c z p m 0 x) (generator c z p n 0 x)) = 0 := by
  rw [(lapse_bracket_integral H hm hn hmK).2]
  simp only [shiftDensity, (he _).2, mul_zero, Finset.sum_const_zero, integral_zero]

end QG.Geometry.Hamiltonian
