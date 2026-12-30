import QG.Scalar.Geometry.Spacetime.EinsteinProjections
import QG.Scalar.Geometry.Spacetime.FrameCurvature
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! The ADM normal frame, with the time vector scaled by the lapse. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

def shiftFrame (V : Axis → ℝ) : Tensor :=
  Matrix.of (Fin.cases (Fin.cases 1 0)
    fun i => Fin.cases (-V i) ((1 : Mat3) i))

def admFrame (V : Axis → Function4) (x : Four) : Tensor := shiftFrame (fun i => V i x)

def admMetric (h : Four → Mat3) (N : Function4) (V : Axis → Function4) (x : Four) : Tensor :=
  assemble (h x) (N x) (fun i => V i x)

private theorem shiftFrame_mulVec (V : Axis → ℝ) (w : Form4) :
    shiftFrame V *ᵥ w = Fin.cases (w 0) (fun i => -V i * w 0 + w i.succ) := by
  funext i
  simp only [mulVec, dotProduct, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) i
  · change 1 * w 0 + ∑ k : Axis, (0 : ℝ) * w k.succ = w 0
    simp
  · change -V j * w 0 + ∑ k, (1 : Mat3) j k * w k.succ = _
    rw [show (∑ k, (1 : Mat3) j k * w k.succ) = ((1 : Mat3) *ᵥ fun k => w k.succ) j from rfl,
      Matrix.one_mulVec]
    rfl

private theorem shiftFrame_col_zero (V : Axis → ℝ) :
    (fun a => shiftFrame V a 0) = normalMultiple V := by
  funext a
  exact Fin.cases rfl (fun _ => rfl) a

private theorem shiftFrame_col_space (V : Axis → ℝ) (i : Axis) :
    (fun a => shiftFrame V a i.succ) = Pi.single i.succ 1 := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [shiftFrame]
  · change (1 : Mat3) j i = (Pi.single i.succ 1 : Form4) j.succ
    by_cases ht : j = i
    · subst j
      simp
    · simp [Matrix.one_apply_ne ht, Pi.single_eq_of_ne (fun hs => ht (Fin.succ_injective _ hs))]

private theorem shiftFrame_neg_right (V : Axis → ℝ) : shiftFrame V * shiftFrame (-V) = 1 := by
  have he (w : Form4) : (shiftFrame V * shiftFrame (-V)) *ᵥ w = w := by
    rw [← mulVec_mulVec, shiftFrame_mulVec, shiftFrame_mulVec]
    funext i
    refine Fin.cases rfl (fun a => ?_) i
    change -V a * w 0 + (-(-V a) * w 0 + w a.succ) = _
    ring
  ext i j
  have hp := congrFun (he (Pi.single j 1)) i
  rw [mulVec_single_one, col_apply] at hp
  rw [hp]
  by_cases hh : i = j
  · subst j
    simp
  · simp [Matrix.one_apply_ne hh, Pi.single_eq_of_ne hh]

theorem shiftFrame_isUnit_det (V : Axis → ℝ) : IsUnit (shiftFrame V).det :=
  Matrix.isUnit_det_of_right_inverse (shiftFrame_neg_right V)

theorem shiftFrame_inv (V : Axis → ℝ) : (shiftFrame V)⁻¹ = shiftFrame (-V) :=
  Matrix.inv_eq_right_inv (shiftFrame_neg_right V)

def normalD (V : Axis → Function4) (u : Function4) (x : Four) : ℝ :=
  d4 u 0 x - ∑ k, V k x * d4 u k.succ x

theorem frameD_zero (V : Axis → Function4) (A : Metric4) (x : Four) (i j : Index) :
    frameD (admFrame V) A 0 x i j = normalD V (fun p => A p i j) x := by
  simp only [frameD, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
    Gauge.matrixD_apply]
  change 1 * d4 (fun p => A p i j) 0 x + ∑ k, -V k x * d4 (fun p => A p i j) k.succ x = _
  simp only [one_mul, neg_mul, Finset.sum_neg_distrib, normalD, sub_eq_add_neg]

theorem frameD_spatial (V : Axis → Function4) (A : Metric4) (x : Four) (k : Axis) (i j : Index) :
    frameD (admFrame V) A k.succ x i j = d4 (fun p => A p i j) k.succ x := by
  unfold frameD
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Gauge.matrixD_apply]
  change ∑ a, (fun b => shiftFrame (fun i => V i x) b k.succ) a *
    d4 (fun p => A p i j) a x = _
  rw [shiftFrame_col_space]
  simp [Pi.single_apply]

theorem admFrame_smooth_at {n : WithTop ℕ∞} {V : Axis → Function4} {x : Four}
    (hV : ∀ i, ContDiffAt ℝ n (V i) x) : ContDiffAt ℝ n (admFrame V) x := by
  apply contDiffAt_metric_iff.mpr
  intro i j
  refine Fin.cases (fun j => ?_) (fun a j => ?_) i j
  · exact Fin.cases contDiffAt_const (fun _ => contDiffAt_const) j
  · exact Fin.cases (hV a).neg (fun _ => contDiffAt_const) j

theorem admFrame_metric {h : Four → Mat3} {N : Function4} {V : Axis → Function4}
    (x : Four) (hh : (h x).IsSymm) :
    frameMetric (admMetric h N V) (admFrame V) x =
      Matrix.of (Fin.cases (Fin.cases (-(N x)^2) 0) fun i => Fin.cases 0 (h x i)) := by
  let H := h x
  let N₀ := N x
  let V₀ := fun i => V i x
  let G := assemble H N₀ V₀
  let Q := shiftFrame V₀
  have hT0 : (fun i => (G * Q) i 0) = Fin.cases (-(N₀ ^ 2)) 0 := by
    change G *ᵥ (fun a => Q a 0) = _
    rw [shiftFrame_col_zero, assemble_mulVec H N₀ V₀ hh]
    have hX : (fun i : Axis => normalMultiple V₀ i.succ + V₀ i * normalMultiple V₀ 0) = 0 := by
      funext i
      change -V₀ i + V₀ i * 1 = 0
      ring
    rw [hX, mulVec_zero]
    simp [normalMultiple]
  have hT (j : Axis) :
      (fun i => (G * Q) i j.succ) = Fin.cases (∑ k, V₀ k * H k j) (fun i => H i j) := by
    change G *ᵥ (fun a => Q a j.succ) = _
    rw [shiftFrame_col_space]
    funext i
    rw [mulVec_single_one, col_apply]
    refine Fin.cases ?_ (fun _ => rfl) i
    change ∑ k, H j k * V₀ k = ∑ k, V₀ k * H k j
    exact Finset.sum_congr rfl fun k _ => by
      change h x j k * V₀ k = V₀ k * h x k j
      rw [hh.apply k j, mul_comm]
  change Qᵀ * G * Q = _
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  change (∑ a, Q a i * (G * Q) a j) = _
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · simp_rw [show ∀ a, Q a 0 = normalMultiple V₀ a from congrFun (shiftFrame_col_zero V₀)]
    refine Fin.cases ?_ (fun b => ?_) j
    · change (∑ a, normalMultiple V₀ a * (fun k => (G * Q) k 0) a) = _
      rw [hT0, Fin.sum_univ_succ]
      simp [normalMultiple, N₀]
    · change (∑ a, normalMultiple V₀ a * (fun k => (G * Q) k b.succ) a) = _
      rw [hT b, Fin.sum_univ_succ]
      simp only [normalMultiple, Fin.cases_zero, one_mul, Fin.cases_succ, Pi.neg_apply,
        neg_mul, Finset.sum_neg_distrib, add_neg_cancel, Pi.zero_apply]
  · change (∑ a, (fun k => Q k i.succ) a * (G * Q) a j) = _
    rw [shiftFrame_col_space]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    refine Fin.cases ?_ (fun b => ?_) j
    · exact congrFun hT0 i.succ
    · exact congrFun (hT b) i.succ


theorem admFrame_bracket_antisymm (V : Axis → Function4) (i j : Index) (x : Four) :
    frameBracket (admFrame V) i j x = -frameBracket (admFrame V) j i x := by
  have he : frameBracketInCoordinates (admFrame V) i j x =
      -frameBracketInCoordinates (admFrame V) j i x := by
    funext a
    simp only [frameBracketInCoordinates, Pi.neg_apply, neg_sub]
  rw [frameBracket, he, mulVec_neg]
  rfl

private theorem admFrameD_spatialColumn (V : Axis → Function4) (i a : Index) (j : Axis)
    (x : Four) : frameD (admFrame V) (admFrame V) i x a j.succ = 0 := by
  have he : (fun p => admFrame V p a j.succ) = fun _ => (Pi.single j.succ 1 : Form4) a := by
    funext p
    exact congrFun (shiftFrame_col_space (fun k => V k p) j) a
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [frameD_zero, he]
    simp [normalD, d4]
  · rw [frameD_spatial, he]
    simp [d4]

theorem admFrame_bracket_normal_spatial (V : Axis → Function4) (i : Axis) (x : Four) :
    frameBracket (admFrame V) 0 i.succ x = Fin.cases 0 (fun j => d4 (V j) i.succ x) := by
  have hbr : frameBracketInCoordinates (admFrame V) 0 i.succ x =
      Fin.cases 0 (fun j => d4 (V j) i.succ x) := by
    funext a
    simp only [frameBracketInCoordinates, admFrameD_spatialColumn, frameD_spatial, zero_sub]
    refine Fin.cases ?_ (fun j => ?_) a
    · change -d4 (fun _ => 1) i.succ x = _
      simp [d4]
    · change -d4 (fun p => -V j p) i.succ x = _
      simp [d4, fderiv_fun_neg]
  rw [frameBracket, hbr]
  change (shiftFrame (fun j => V j x))⁻¹ *ᵥ _ = _
  rw [shiftFrame_inv, shiftFrame_mulVec]
  funext a
  refine Fin.cases rfl (fun j => ?_) a
  change _ * 0 + _ = _
  rw [mul_zero, zero_add]

theorem admFrame_bracket_spatial (V : Axis → Function4) (i j : Axis) (x : Four) :
    frameBracket (admFrame V) i.succ j.succ x = 0 := by
  have hbr : frameBracketInCoordinates (admFrame V) i.succ j.succ x = 0 := by
    funext a
    simp only [frameBracketInCoordinates, admFrameD_spatialColumn, sub_self, Pi.zero_apply]
  rw [frameBracket, hbr, mulVec_zero]

theorem admFrame_bracket_self (V : Axis → Function4) (i : Index) (x : Four) :
    frameBracket (admFrame V) i i x = 0 := by
  have hbr : frameBracketInCoordinates (admFrame V) i i x = 0 := by
    funext a
    simp only [frameBracketInCoordinates, sub_self, Pi.zero_apply]
  rw [frameBracket, hbr, mulVec_zero]

end QG.Scalar.Geometry.ADM
