import QG.Scalar.Geometry.Spacetime.HarmonicRicci
import QG.Scalar.Geometry.Spacetime.ADMAlgebra

/-! Recovery of the time components of the first metric jet on a
harmonic-coordinate Cauchy slice. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

private theorem inverse_normalized_ADM (h : Mat3) (hh : h.PosDef) :
    let B := (assemble h 1 0)⁻¹
    B 0 0 = -1 ∧ ∀ i : Axis, B 0 i.succ = 0 ∧ B i.succ 0 = 0 := by
  dsimp only
  have he := ADM.inv_assemble_mulVec h 1 0 hh zero_lt_one (Pi.single 0 1)
  have htime := congrFun he (0 : Index)
  simp only [mulVec_single_one,col_apply,Fin.cases_zero,Pi.single_eq_same,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,div_one] at htime
  refine ⟨htime, fun i => ?_⟩
  have hSpace : (assemble h 1 0)⁻¹ i.succ 0 = 0 := by
    have hc := congrFun he i.succ
    simp only [mulVec_single_one, col_apply, Fin.cases_succ] at hc
    simpa [Matrix.mulVec, dotProduct, Fin.succ_ne_zero] using hc
  have hB := (ADM.assemble_symm h 1 0 (Matrix.isHermitian_iff_isSymm.mp hh.1)).inv
  exact ⟨(hB.apply i.succ 0).trans hSpace,hSpace⟩

private theorem harmonicSource_split_time (g : Metric4) (x : Four) (i : Index)
    (h₀ : (g x)⁻¹ 0 0 = -1)
    (hS : ∀ a : Axis, (g x)⁻¹ 0 a.succ = 0 ∧ (g x)⁻¹ a.succ 0 = 0) :
    harmonicSource g i x =
      -(matrixD g 0 x 0 i - matrixD g i x 0 0 / 2) +
      ∑ a : Axis, ∑ b : Axis, (g x)⁻¹ a.succ b.succ *
        (matrixD g a.succ x b.succ i - matrixD g i x a.succ b.succ / 2) := by
  unfold harmonicSource
  simp only [Fin.sum_univ_succ, matrixD_apply, h₀, (hS _).1, (hS _).2,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_one_mul]

private theorem derivativeMetricSymm {g : Metric4} {x : Four}
    (h : ∀ᶠ p in 𝓝 x, (g p).IsSymm) (i : Index) : (matrixD g i x).IsSymm := by
  ext a b
  have he : (fun p => g p b a) =ᶠ[𝓝 x] fun p => g p a b := h.mono fun p hp => hp.apply a b
  exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) he.fderiv_eq

/-- The matched spatial derivatives, spatial metric velocity and harmonic
gauge determine all four remaining time derivatives of the metric. -/
theorem matched_harmonic_first_jet {g k : Metric4} {x : Four} {h : Mat3} (hh : h.PosDef)
    (hg : g x = assemble h 1 0) (hk : k x = g x)
    (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm) (ht : ∀ᶠ p in 𝓝 x, (k p).IsSymm)
    (hΓ : ∀ i, contractedConnection g i x = 0)
    (hΓ' : ∀ i, contractedConnection k i x = 0)
    (hspace : ∀ a : Axis, matrixD g a.succ x = matrixD k a.succ x)
    (htime : ∀ a b : Axis, matrixD g 0 x a.succ b.succ = matrixD k 0 x a.succ b.succ) :
    ∀ i, matrixD g i x = matrixD k i x := by
  have hn : IsUnit (g x).det := by
    rw [hg]
    rw [ADM.det_assemble h 1 0 (Matrix.isHermitian_iff_isSymm.mp hh.1)]
    exact isUnit_iff_ne_zero.mpr (by simpa using hh.det_pos.ne')
  have hn' : IsUnit (k x).det := hk ▸ hn
  have hz (i : Index) : harmonicSource g i x = 0 := by
    rw [harmonicSource_eq_lowered hn hs]
    simp [hΓ]
  have hz' (i : Index) : harmonicSource k i x = 0 := by
    rw [harmonicSource_eq_lowered hn' ht]
    simp [hΓ']
  obtain ⟨h₀,hS⟩ := hg.symm ▸ inverse_normalized_ADM h hh
  obtain ⟨h₀',hS'⟩ := hk.symm ▸ (show (g x)⁻¹ 0 0 = -1 ∧
    ∀ a : Axis, (g x)⁻¹ 0 a.succ = 0 ∧ (g x)⁻¹ a.succ 0 = 0 from ⟨h₀,hS⟩)
  have ht' (a b : Axis) : matrixD g 0 x a.succ b.succ = matrixD k 0 x a.succ b.succ :=
    htime a b
  have hEq (i : Index) :
      matrixD g 0 x 0 i - matrixD g i x 0 0 / 2 =
        matrixD k 0 x 0 i - matrixD k i x 0 0 / 2 := by
    have hsum :
        (∑ a : Axis, ∑ b : Axis, (g x)⁻¹ a.succ b.succ *
          (matrixD g a.succ x b.succ i - matrixD g i x a.succ b.succ / 2)) =
        ∑ a : Axis, ∑ b : Axis, (k x)⁻¹ a.succ b.succ *
          (matrixD k a.succ x b.succ i - matrixD k i x a.succ b.succ / 2) := by
      have hi (a b : Axis) :
          matrixD g i x a.succ b.succ = matrixD k i x a.succ b.succ := by
        refine Fin.cases (ht' a b) (fun j => ?_) i
        exact congrArg (fun B : Tensor => B a.succ b.succ) (hspace j)
      simp only [hk,hspace,hi]
    have h₁ := hz i
    have h₂ := hz' i
    rw [harmonicSource_split_time g x i h₀ hS, hsum] at h₁
    rw [harmonicSource_split_time k x i h₀' hS'] at h₂
    linarith only [h₁,h₂]
  have ht00 : matrixD g 0 x 0 0 = matrixD k 0 x 0 0 := by
    linarith only [hEq 0]
  have ht0 (i : Axis) : matrixD g 0 x 0 i.succ = matrixD k 0 x 0 i.succ := by
    have he := hEq i.succ
    rw [hspace i] at he
    linarith only [he]
  refine Fin.cases ?_ hspace
  ext i j
  refine Fin.cases (Fin.cases ht00 ht0 j) (fun a => Fin.cases ?_ (htime a) j) i
  exact ((derivativeMetricSymm hs 0).apply 0 a.succ).trans
    ((ht0 a).trans ((derivativeMetricSymm ht 0).apply 0 a.succ).symm)

end QG.Scalar.Geometry.Gauge
