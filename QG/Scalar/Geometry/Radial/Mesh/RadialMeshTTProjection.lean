import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTT
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarOperator
import QG.Boson.TensorTests.Screen

/-! The Cartesian TT columns act through the orthogonal screen
projection, with the scalar coordinate unchanged. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Boson.TensorTests

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048

open private plane kronecker momentumSquare tensorCoeff plane_symm from QG.Boson.TensorTests.Screen

private theorem screenCoordinate_conj (a b : Component) (k : Space3) :
    conj (screenCoordinate a k b) = screenCoordinate a k b := by
  rcases a with ⟨a, a'⟩ | a <;> rcases b with ⟨b, b'⟩ | b <;>
    simp [screenCoordinate, apply_ite (starRingEnd ℂ)]

private theorem screenCoordinate_symmetric (a b : Component) (k : Space3) :
    screenCoordinate a k b = screenCoordinate b k a := by
  rcases a with ⟨a, a'⟩ | a <;> rcases b with ⟨b, b'⟩ | b
  · by_cases hk : k = 0
    · simp [screenCoordinate, hk]
    · simp only [screenCoordinate, ite_eq_right hk]
      congr 1
      unfold tensorCoeff
      rw [plane_symm k a b, plane_symm k a' b, plane_symm k a b', plane_symm k a' b']
      ring
  all_goals rfl

/-- The pointwise orthogonal compression, acting on all Cartesian
components, in the ordered component coordinates used by amplitudes. -/
def radialMeshFibreProjection (k : Space3) (w : Fibre) : Fibre :=
  fun a => ∑ b, w b * screenCoordinate b k a

theorem radialMeshFibreProjection_screen (k : Space3) (w : Fibre) :
    Screen k (radialMeshFibreProjection k w) := by
  change Screen k (∑ b, w b • screenCoordinate b k)
  exact Finset.sum_induction _ (Screen k) (fun _ _ => screen_add) (screen_zero k)
    (fun b _ => screen_smul _ (screenCoordinate_screen b k))

theorem radialMeshFibreProjection_eq_of_screen {k : Space3} (hk : k ≠ 0)
    {w : Fibre} (hw : Screen k w) : radialMeshFibreProjection k w = w := by
  funext a
  simpa only [radialMeshFibreProjection, screenCoordinate_conj, screenCoordinate_symmetric a _ k, mul_comm]
    using (screenCoordinate_pair hk hw a)

theorem radialMeshFibreProjection_scalar (k : Space3) (w : Fibre) :
    radialMeshFibreProjection k w sc = w sc := by
  simp [radialMeshFibreProjection, sc, Fintype.sum_sum_type, screenCoordinate]

private theorem radialMeshFibreProjection_inner (k : Space3) (x y : Fibre) :
    (∑ a, conj (radialMeshFibreProjection k x a) * y a) =
      ∑ a, conj (x a) * radialMeshFibreProjection k y a := by
  unfold radialMeshFibreProjection
  simp only [map_sum, map_mul, screenCoordinate_conj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [screenCoordinate_symmetric a b k]
  ring

private theorem ttZero_exists (w : Fibre) :
    radialMeshFibreProjection 0 w = fun a => Sum.elim (fun _ => 0) (fun _ => w sc) a := by
  funext a
  rcases a with ⟨a, a'⟩ | a
  · simp [radialMeshFibreProjection, Fintype.sum_sum_type, screenCoordinate]
  · cases a
    exact radialMeshFibreProjection_scalar 0 w

/-- The Cartesian screen projector does not increase the pointwise
Frobenius energy (with the scalar slot included). -/
theorem radialMeshFibreProjection_sum_norm_sq_le (k : Space3) (w : Fibre) :
    (∑ a, ‖radialMeshFibreProjection k w a‖ ^ 2) ≤ ∑ a, ‖w a‖ ^ 2 := by
  by_cases hk : k = 0
  · subst k
    rw [ttZero_exists, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, Fintype.sum_unique, zero_add]
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset Component)) (f := fun b => ‖w b‖ ^ 2)
      (fun b _ => sq_nonneg ‖w b‖) (Finset.mem_univ sc)
  let wP : Fibre := radialMeshFibreProjection k w
  have hId : radialMeshFibreProjection k wP = wP :=
    radialMeshFibreProjection_eq_of_screen hk (radialMeshFibreProjection_screen k w)
  have hOrth := radialMeshFibreProjection_inner k wP w
  rw [hId] at hOrth
  change (∑ a, conj (wP a) * w a) = ∑ a, conj (wP a) * wP a at hOrth
  let X : EuclideanSpace ℂ Component := WithLp.toLp 2 wP
  let Y : EuclideanSpace ℂ Component := WithLp.toLp 2 w
  have hXY : ⟪X, Y⟫_ℂ = ⟪X, X⟫_ℂ := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply', X, Y, WithLp.ofLp_toLp] using hOrth
  have hNorm : ‖X‖ ≤ ‖Y‖ := by
    have hCS := norm_inner_le_norm (𝕜 := ℂ) X Y
    rw [hXY, inner_self_eq_norm_sq_to_K] at hCS
    rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hCS
    nlinarith [norm_nonneg X, norm_nonneg Y]
  exact (EuclideanSpace.norm_sq_eq X).symm.le.trans
    ((pow_le_pow_left₀ (norm_nonneg X) hNorm 2).trans_eq (EuclideanSpace.norm_sq_eq Y))

private theorem project_plane (k : Space3) (i j : Axis) : Project k i j = plane k i j := by
  have hn := EuclideanSpace.real_norm_sq_eq k
  unfold Project plane momentumSquare kronecker
  rw [hn]
  simp only [Matrix.of_apply, kr]
  by_cases h : i = j
  · simp [h, mul_div_assoc]
  · simp [h, mul_div_assoc]
    ring

private theorem polarCoeff (k : Space3) (a b i j : Axis) :
    DS.polar (.inl (a, b)) k (.inl (i, j)) = tensorCoeff k a b i j := by
  let A : Mat3 := Matrix.of fun r s => (kr r a * kr s b + kr r b * kr s a) / 2
  let P := Project k
  have entry (r s x y : Axis) :
      kr r x * kr s y / 2 = (if s = y then if r = x then (1/2 : ℝ) else 0 else 0) := by
    by_cases hr : r = x <;> by_cases hs : s = y <;> norm_num [kr, hr, hs]
  have hA (r s : Axis) :
      A r s = (if s = b then if r = a then (1/2 : ℝ) else 0 else 0) +
        (if s = a then if r = b then (1/2 : ℝ) else 0 else 0) := by
    change (kr r a * kr s b + kr r b * kr s a) / 2 = _
    rw [add_div, entry, entry]
  have hPA (r s : Axis) :
      (P * A) r s = (if s = b then P r a / 2 else 0) +
        (if s = a then P r b / 2 else 0) := by
    rw [Matrix.mul_apply]
    simp only [hA, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    by_cases hsb : s = b <;> by_cases hsa : s = a <;>
      simp [hsb, hsa] <;> ring
  have hPAP : (P * A * P) i j = (P i a * P b j + P i b * P a j) / 2 := by
    rw [Matrix.mul_apply]
    simp only [hPA, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have hTrace : (P * A).trace = P a b := by
    simp only [Matrix.trace, Matrix.diag_apply, hPA, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    change Project k b a / 2 + Project k a b / 2 = Project k a b
    rw [project_plane, project_plane, plane_symm k b a]
    ring
  change TTproject k A i j = _
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show Project k = P from rfl, hPAP, hTrace]
  simp only [P, project_plane, tensorCoeff]
  rw [plane_symm k i a, plane_symm k i b]
  ring

theorem nativeRadialMeshTTMode_screenCoordinate {s : ScalarModel.BH.Schedule} {j : ℕ}
    (q : NativeRadialMeshTTIndex s j) (k : Space3) (a : Component) :
    nativeRadialMeshTTMode q k a =
      (nativeRadialMeshWindows s j).mode q.1 k sc * screenCoordinate (.inl q.2) k a := by
  rcases a with ⟨a, b⟩ | a
  · by_cases hk : k = 0
    · subst k
      rw [nativeRadialMeshTTMode]
      have hz := (nativeRadialMeshWindows s j).supported q.1.1 0 fun h => by
        have hn := h.1
        rw [norm_zero] at hn
        exact (radialMeshRadius_pos _).not_gt hn
      simp [RadialMeshWindows.mode, radialMeshWindowMode, hz]
    · rcases hq : q.2 with ⟨x, y⟩
      simp only [nativeRadialMeshTTMode, hq, screenCoordinate, ite_eq_right hk, polarCoeff]
  · cases a
    change nativeRadialMeshTTMode q k sc = _
    rw [nativeRadialMeshTTMode_scalar]
    rcases q.2 with ⟨x, y⟩
    simp [screenCoordinate]

/-- On physical amplitudes the coordinate recovered by a TT column is
the corresponding Cartesian scalar coefficient. -/
theorem nativeRadialMeshTTMode_pair {s : ScalarModel.BH.Schedule} {j : ℕ}
    (q : NativeRadialMeshTTIndex s j) {z : Amp} (hz : Amplitude z) :
    pairAmp (nativeRadialMeshTTMode q) z =
      ∫ k, conj ((nativeRadialMeshWindows s j).mode q.1 k sc) * z k (.inl q.2) := by
  apply integral_congr_ae
  filter_upwards [hz.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hs hk
  simp only [nativeRadialMeshTTMode_screenCoordinate, map_mul, mul_assoc, ← Finset.mul_sum,
    screenCoordinate_pair hk hs]

end QG.Scalar.Geometry
