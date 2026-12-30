import QG.ScalarModel.Causal
import QG.Scalar.Geometry.Spacetime.GaugeConnection
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Geodesic spray for the actual connection and its local metric identities. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped NNReal ContDiff Topology Interval Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.Gauge

private theorem coordinate_unit (i j : Index) : coordinate i (unit4 j) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun matrixOf_id i) j
  simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, coordinate_apply] using h

/-- Apply the connection in the given direction, keeping its ordinary
coordinate matrix. -/
def gammaAlong (g : Metric4) (x v : Four) : Tensor :=
  ∑ j, at4 v j • gamma g j x

/-- The connection term in the derivative of a vector field along a curve. -/
def connectionAlong (g : Metric4) (x v w : Four) : Four :=
  ∑ i, ((gammaAlong g x v) *ᵥ at4 w) i • unit4 i

@[simp] theorem connectionAlong_at4 (g : Metric4) (x v w : Four) (i : Index) :
    at4 (connectionAlong g x v w) i = (gammaAlong g x v *ᵥ at4 w) i := by
  rw [← coordinate_apply, connectionAlong, map_sum]
  simp only [map_smul, coordinate_unit, smul_eq_mul]
  simp [mul_ite]

/-- The connection coefficient contracted with both velocity slots. -/
theorem connectionAlong_entries (g : Metric4) (x v w : Four) (i : Index) :
    at4 (connectionAlong g x v w) i =
      ∑ j, ∑ k, connection g x i j k * at4 v j * at4 w k := by
  simp only [connectionAlong_at4, gammaAlong, mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, gamma_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The first-order system underlying the affine geodesic equation. -/
def geodesicSpray (g : Metric4) (z : Four × Four) : Four × Four :=
  (z.2, -connectionAlong g z.1 z.2 z.2)

@[simp] theorem geodesicSpray_zero_velocity (g : Metric4) (x : Four) : geodesicSpray g (x, 0) = 0 := by
  have h0 : at4 (0 : Four) = 0 := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp [geodesicSpray, connectionAlong, h0]

private theorem d4_contDiffOn {U : Set Four} (hU : IsOpen U) {n : ℕ} {f : Function4}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (i : Index) : ContDiffOn ℝ n (d4 f i) U := by
  apply ((hf.fderivWithin hU.uniqueDiffOn (by exact_mod_cast Nat.le_refl (n + 1))).clm_apply
    (contDiffOn_const (c := unit4 i))).congr
  intro x hx
  rw [d4, fderivWithin_of_isOpen hU hx]

private theorem det_contDiffOn {U : Set Four} {n : ℕ} {g : Metric4}
    (hg : ∀ i j, ContDiffOn ℝ n (fun p => g p i j) U) :
    ContDiffOn ℝ n (fun p => (g p).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro e _
  apply contDiffOn_const.mul
  exact contDiffOn_prod fun i _ => hg (e i) i

private theorem inverse_contDiffOn {U : Set Four} {n : ℕ} {g : Metric4}
    (hg : ∀ i j, ContDiffOn ℝ n (fun p => g p i j) U)
    (hn : ∀ p ∈ U, (g p).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ n (fun p => (g p)⁻¹ i j) U := by
  have hminor (a b : Index) : ContDiffOn ℝ n (fun p => ((g p).updateRow j (Pi.single i 1)) a b) U := by
    by_cases ha : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using (contDiffOn_const (c := (Pi.single i (1 : ℝ) : Index → ℝ) b))
    · simpa only [Matrix.updateRow_ne ha] using hg a b
  apply (((det_contDiffOn hg).inv hn).mul (det_contDiffOn hminor)).congr
  intro p _
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rfl

/-- Smoothness of the genuine local Christoffel symbols needs only metric
regularity and nondegeneracy on the given open set. -/
theorem connection_contDiffOn {U : Set Four} (hU : IsOpen U) {n : ℕ} {g : Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (n + 1 : ℕ) (fun p => g p i j) U)
    (hn : ∀ p ∈ U, (g p).det ≠ 0) (i j k : Index) :
    ContDiffOn ℝ n (fun p => connection g p i j k) U := by
  have hinv := inverse_contDiffOn (fun a b => (hg a b).of_le (by exact_mod_cast Nat.le_succ n)) hn
  simp only [connection]
  apply ContDiffOn.div_const
  apply ContDiffOn.sum
  intro a _
  exact (hinv i a).mul
    (((d4_contDiffOn hU (hg a k) j).add (d4_contDiffOn hU (hg a j) k)).sub
      (d4_contDiffOn hU (hg j k) a))

/-- The affine geodesic spray is smooth on the tangent bundle over the
open regular set. -/
theorem geodesicSpray_contDiffOn {U : Set Four} (hU : IsOpen U) {n : ℕ} {g : Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (n + 1 : ℕ) (fun p => g p i j) U)
    (hn : ∀ p ∈ U, (g p).det ≠ 0) : ContDiffOn ℝ n (geodesicSpray g) (U ×ˢ univ) := by
  refine contDiff_snd.contDiffOn.prodMk ?_
  apply ContDiffOn.neg
  have hΓ (i j k : Index) : ContDiffOn ℝ n (fun p : Four × Four => connection g p.1 i j k) (U ×ˢ univ) :=
    (connection_contDiffOn hU hg hn i j k).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hv (j : Index) : ContDiffOn ℝ n (fun p : Four × Four => at4 p.2 j) (U ×ˢ univ) := by
    simp_rw [← coordinate_apply]
    exact ((coordinate j).contDiff.comp contDiff_snd).contDiffOn
  have hsum (i : Index) : ContDiffOn ℝ n (fun p : Four × Four =>
      ∑ j, ∑ k, connection g p.1 i j k * at4 p.2 j * at4 p.2 k) (U ×ˢ univ) := by
    exact ContDiffOn.sum (fun j _ => ContDiffOn.sum (fun k _ => ((hΓ i j k).mul (hv j)).mul (hv k)))
  unfold connectionAlong
  apply ContDiffOn.sum
  intro i _
  simp_rw [← connectionAlong_at4, connectionAlong_entries]
  exact (hsum i).smul (contDiffOn_const (c := unit4 i))

/-- The acceleration has zero first variation at a stationary geodesic,
since each component contains two factors of velocity. -/
theorem geodesicSpray_acceleration_hasStrictFDerivAt_zero {U : Set Four} (hU : IsOpen U)
    {g : Metric4} {p : Four} (hp : p ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun x => g x i j) U)
    (hn : ∀ x ∈ U, (g x).det ≠ 0) :
    HasStrictFDerivAt (𝕜 := ℝ) (fun z => (geodesicSpray g z).2) 0 (p, 0) := by
  have hnhds : U ×ˢ (univ : Set Four) ∈ 𝓝 (p, 0) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  have hs : ContDiffAt ℝ 1 (geodesicSpray g) (p, 0) :=
    (geodesicSpray_contDiffOn hU (n := 1) hg hn (p, 0) ⟨hp, mem_univ _⟩).contDiffAt hnhds
  apply (contDiff_snd.contDiffAt.comp (p, 0) hs).hasStrictFDerivAt' _ one_ne_zero
  have hcoord (i : Index) :
      HasFDerivAt (fun z : Four × Four => at4 z.2 i)
        ((coordinate i).comp (ContinuousLinearMap.snd ℝ Four Four)) (p, 0) := by
    have h := ((coordinate i).comp (ContinuousLinearMap.snd ℝ Four Four)).hasFDerivAt
      (x := (p, 0))
    change HasFDerivAt (fun z : Four × Four => coordinate i z.2) _ _ at h
    simpa only [coordinate_apply] using h
  have hterm (i j k : Index) : HasFDerivAt (𝕜 := ℝ)
      (fun z : Four × Four => connection g z.1 i j k * (at4 z.2 j * at4 z.2 k)) 0 (p, 0) := by
    have hv : HasFDerivAt (𝕜 := ℝ) (fun z : Four × Four => at4 z.2 j * at4 z.2 k) 0 (p, 0) := by
      simpa [← coordinate_apply] using (hcoord j).fun_mul (hcoord k)
    have hΓOn : ContDiffOn ℝ 1 (fun z : Four × Four => connection g z.1 i j k)
        (U ×ˢ univ) :=
      (connection_contDiffOn hU (n := 1) hg hn i j k).comp contDiff_fst.contDiffOn
        (fun _ hz => hz.1)
    have hΓ : DifferentiableAt ℝ (fun z : Four × Four => connection g z.1 i j k) (p, 0) :=
      ((hΓOn (p, 0) ⟨hp, mem_univ _⟩).contDiffAt hnhds).differentiableAt one_ne_zero
    simpa [← coordinate_apply] using hΓ.hasFDerivAt.fun_mul hv
  have hsum (i : Index) : HasFDerivAt (𝕜 := ℝ) (fun z : Four × Four =>
      ∑ j, ∑ k, connection g z.1 i j k * at4 z.2 j * at4 z.2 k) 0 (p, 0) := by
    have hinner (j : Index) : HasFDerivAt (𝕜 := ℝ) (fun z : Four × Four =>
        ∑ k, connection g z.1 i j k * at4 z.2 j * at4 z.2 k) 0 (p, 0) := by
      simpa only [Finset.sum_const_zero, ← mul_assoc] using
        (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm i j k)
    simpa only [Finset.sum_const_zero] using
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hinner j)
  have hcomponent (i : Index) : HasFDerivAt (𝕜 := ℝ) (fun z : Four × Four =>
      ((gammaAlong g z.1 z.2) *ᵥ at4 z.2) i • unit4 i) 0 (p, 0) := by
    simp_rw [← connectionAlong_at4, connectionAlong_entries]
    simpa using (hsum i).smul_const (unit4 i)
  have htotal : HasFDerivAt (𝕜 := ℝ) (fun z : Four × Four => connectionAlong g z.1 z.2 z.2) 0 (p, 0) := by
    simpa only [connectionAlong, Finset.sum_const_zero] using
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hcomponent i)
  simpa only [Function.comp_def, geodesicSpray, neg_zero] using htotal.fun_neg

/-- Uniform short-time solutions around a zero section, with Lipschitz
initial-data dependence. Both phase-space components follow the same spray. -/
theorem geodesicSpray_local_flow {U : Set Four} (hU : IsOpen U) {g : Metric4} {p : Four}
    (hp : p ∈ U) (hg : ∀ i j, ContDiffOn ℝ 2 (fun x => g x i j) U)
    (hn : ∀ x ∈ U, (g x).det ≠ 0) :
    ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ L : ℝ≥0, ∃ A : (Four × Four) → ℝ → Four × Four,
      (∀ z ∈ Metric.closedBall (p, 0) r, A z 0 = z ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (A z) (geodesicSpray g (A z t)) t) ∧
      ∀ t ∈ Icc (-T) T, LipschitzOnWith L (fun z => A z t) (Metric.closedBall (p, 0) r) := by
  have hs : ContDiffAt ℝ 1 (geodesicSpray g) (p, 0) :=
    (geodesicSpray_contDiffOn hU (n := 1) hg hn (p, 0) ⟨hp, mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  obtain ⟨T, hT, _, r, _, _, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hs
  obtain ⟨A, hA, L, hL⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  simp only [zero_sub, zero_add] at hA hL
  refine ⟨r, by exact_mod_cast hr, T, hT, L, A, fun z hz => ⟨(hA z hz).1, ?_⟩, hL⟩
  intro t ht
  exact ((hA z hz).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The metric-compatibility identity contracted with an arbitrary direction.
The matrix is the derivative of the metric along that direction. -/
theorem gammaAlong_compatible {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hs : ∀ x ∈ U, (g x)ᵀ = g x) {p : Four} (hp : p ∈ U) (hn : IsUnit (g p).det) (v : Four) :
    (∑ i, at4 v i • matrixD g i p) =
      (gammaAlong g p v)ᵀ * g p + g p * gammaAlong g p v := by
  let G : Metric4 := fun x => (2 : ℝ)⁻¹ • (g x + (g x)ᵀ)
  have hsym (x : Four) : (G x)ᵀ = G x := by
    simp only [G, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have he : G =ᶠ[𝓝 p] g := by
    filter_upwards [hU.mem_nhds hp] with x hx
    ext i j
    rw [show G x = (2 : ℝ)⁻¹ • (g x + (g x)ᵀ) from rfl, hs x hx, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    ring
  have he₀ := he.eq_of_nhds
  have hd (i a b : Index) : d4 (fun x => G x a b) i p = d4 (fun x => g x a b) i p := by
    have hab : (fun x => G x a b) =ᶠ[𝓝 p] (fun x => g x a b) :=
      he.mono fun x hx => congrFun (congrFun hx a) b
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hab.fderiv_eq
  have hm (i : Index) : matrixD G i p = matrixD g i p := by
    ext a b
    exact hd i a b
  have hΓ (i : Index) : gamma G i p = gamma g i p := by
    ext a b
    simp only [gamma_apply, connection, he₀, hd]
  simp only [gammaAlong, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := gamma_compatible hsym i p (by simpa only [he₀] using hn)
  rw [hm, hΓ, he₀] at h
  rw [h, smul_add]

private theorem metricPair_dot (M : Tensor) (v w : Four) :
    metricPair M v w = at4 v ⬝ᵥ (M *ᵥ at4 w) := by
  simp only [metricPair, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem metricPair_add_left (M : Tensor) (v w z : Four) :
    metricPair M (v + w) z = metricPair M v z + metricPair M w z := by
  have he : at4 (v + w) = at4 v + at4 w := by
    funext i
    simpa only [coordinate_apply, Pi.add_apply] using (coordinate i).map_add v w
  simp only [metricPair_dot, he, add_dotProduct]

private theorem metricPair_add_right (M : Tensor) (v w z : Four) :
    metricPair M v (w + z) = metricPair M v w + metricPair M v z := by
  have he : at4 (w + z) = at4 w + at4 z := by
    funext i
    simpa only [coordinate_apply, Pi.add_apply] using (coordinate i).map_add w z
  simp only [metricPair_dot, he, mulVec_add, dotProduct_add]

private theorem metricPair_compatibility {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hs : ∀ x ∈ U, (g x)ᵀ = g x) {p : Four} (hp : p ∈ U) (hn : IsUnit (g p).det)
    (v w z : Four) :
    metricPair (∑ i, at4 v i • matrixD g i p) w z =
      metricPair (g p) (connectionAlong g p v w) z + metricPair (g p) w (connectionAlong g p v z) := by
  rw [gammaAlong_compatible hU hs hp hn v]
  simp only [metricPair_dot, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  have hc (a : Four) : at4 (connectionAlong g p v a) = gammaAlong g p v *ᵥ at4 a :=
    funext (connectionAlong_at4 g p v a)
  rw [hc w, hc z]
  rw [dotProduct_mulVec, vecMul_transpose]

/-- Product rule along an arbitrary smooth curve. The connection terms give
covariant derivatives in both slots, as used in the Lorentzian Gauss lemma. -/
theorem hasDerivAt_metricPair_covariant {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hs : ∀ x ∈ U, (g x)ᵀ = g x) {x v w : ℝ → Four} {dx dv dw : Four} {t : ℝ}
    (hx : x t ∈ U) (hn : IsUnit (g (x t)).det)
    (hg : ∀ i j, DifferentiableAt ℝ (fun p => g p i j) (x t))
    (hxd : HasDerivAt x dx t) (hvd : HasDerivAt v dv t) (hwd : HasDerivAt w dw t) :
    HasDerivAt (fun s => metricPair (g (x s)) (v s) (w s))
      (metricPair (g (x t)) (dv + connectionAlong g (x t) dx (v t)) (w t) +
        metricPair (g (x t)) (v t) (dw + connectionAlong g (x t) dx (w t))) t := by
  let D := ∑ i, at4 dx i • matrixD g i (x t)
  have hD (i j : Index) : HasDerivAt (fun s => g (x s) i j) (D i j) t := by
    have hd : D i j = (fderiv ℝ (fun p => g p i j) (x t)) dx := by
      rw [linear_expansion (fderiv ℝ (fun p => g p i j) (x t)) dx]
      simp only [D, Matrix.sum_apply, Matrix.smul_apply, matrixD_apply, d4, smul_eq_mul]
    rw [hd]
    exact (hg i j).hasFDerivAt.comp_hasDerivAt t hxd
  have hv (i : Index) : HasDerivAt (fun s => at4 (v s) i) (at4 dv i) t := by
    simpa only [Function.comp_def, coordinate_apply] using
      (coordinate i).hasFDerivAt.comp_hasDerivAt t hvd
  have hw (i : Index) : HasDerivAt (fun s => at4 (w s) i) (at4 dw i) t := by
    simpa only [Function.comp_def, coordinate_apply] using
      (coordinate i).hasFDerivAt.comp_hasDerivAt t hwd
  have H := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Index)) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset Index)) => ((hD i j).mul (hv i)).mul (hw j)))
  have he : (∑ i : Index, ∑ j : Index,
      ((D i j * at4 (v t) i + g (x t) i j * at4 dv i) * at4 (w t) j +
        g (x t) i j * at4 (v t) i * at4 dw j)) =
      metricPair D (v t) (w t) + metricPair (g (x t)) dv (w t) + metricPair (g (x t)) (v t) dw := by
    simp only [metricPair, add_mul, Finset.sum_add_distrib]
  simp only [Pi.mul_apply] at H
  rw [he, metricPair_compatibility hU hs hx hn] at H
  rw [metricPair_add_left, metricPair_add_right]
  convert H using 1 <;> abel

/-- Affinely parameterized geodesic motion preserves the metric norm of its
velocity, including a null initial velocity. -/
theorem geodesicSpray_metric_derivative_zero {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hs : ∀ x ∈ U, (g x)ᵀ = g x) {A : ℝ → Four × Four} {t : ℝ}
    (hx : (A t).1 ∈ U) (hn : IsUnit (g (A t).1).det)
    (hg : ∀ i j, DifferentiableAt ℝ (fun p => g p i j) (A t).1)
    (hA : HasDerivAt A (geodesicSpray g (A t)) t) :
    HasDerivAt (fun s => metricPair (g (A s).1) (A s).2 (A s).2) 0 t := by
  have h := hasDerivAt_metricPair_covariant hU hs hx hn hg hA.fst hA.snd hA.snd
  convert h using 1
  simp [geodesicSpray, metricPair, ← coordinate_apply]

end QG.Scalar.Fields
