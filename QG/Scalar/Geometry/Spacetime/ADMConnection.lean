import QG.Scalar.Geometry.Spacetime.ADMFrame
import QG.Scalar.Geometry.Spacetime.ScalarDivergence

/-! The Levi-Civita connection in the lapse-scaled normal frame. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

def shiftLower (h : Four → Mat3) (V : Axis → Function4) (x : Four) (i j : Axis) : ℝ :=
  ∑ k, h x i k * d4 (V k) j.succ x

/-- The covariant second fundamental form multiplied by the lapse. -/
def lapseCurvature (h : Four → Mat3) (V : Axis → Function4) (x : Four) (i j : Axis) : ℝ :=
  (normalD V (fun p => h p i j) x - shiftLower h V x j i - shiftLower h V x i j) / 2

def sliceConnectionLower (h : Four → Mat3) (x : Four) (a i j : Axis) : ℝ :=
  (d4 (fun p => h p a j) i.succ x + d4 (fun p => h p a i) j.succ x -
    d4 (fun p => h p i j) a.succ x) / 2

private def connectionLower (h : Four → Mat3) (N : Function4) (V : Axis → Function4)
    (i : Index) (x : Four) : Tensor :=
  Matrix.of (Fin.cases
    (Fin.cases
      (Fin.cases (-(N x) * normalD V N x) (fun j => -(N x) * d4 N j.succ x))
      (fun a => Fin.cases (N x * d4 N a.succ x)
        (fun j => lapseCurvature h V x a j + shiftLower h V x a j)))
    (fun i => Fin.cases
      (Fin.cases (-(N x) * d4 N i.succ x) (fun j => -lapseCurvature h V x i j))
      (fun a => Fin.cases (lapseCurvature h V x a i) (fun j => sliceConnectionLower h x a i j))) i)

private theorem frameD_entry_congr {V : Axis → Function4} {A : Metric4}
    {x : Four} {a b : Index} {u : Function4} (he : (fun p => A p a b) =ᶠ[𝓝 x] u)
    (i : Index) :
    frameD (admFrame V) A i x a b =
      Fin.cases (normalD V u x) (fun j => d4 u j.succ x) i := by
  have hd (k : Index) : d4 (fun p => A p a b) k x = d4 u k x :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) he.fderiv_eq
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [frameD_zero]
    simp only [normalD, hd, Fin.cases_zero]
  · rw [frameD_spatial, hd]
    rfl

private theorem d4_neg_lapse_squared {N : Function4} {x : Four} (hN : DifferentiableAt ℝ N x)
    (i : Index) : d4 (fun p => -(N p)^2) i x = -(2 * N x * d4 N i x) := by
  have he : (fun p => -(N p)^2) = -(fun p => N p * N p) := by
    funext p
    simp [pow_two]
  rw [he]
  change (fderiv ℝ (-(fun p => N p * N p)) x) (unit4 i) = _
  rw [fderiv_neg]
  change -d4 (fun p => N p * N p) i x = _
  rw [Gauge.d4_mul hN hN]
  ring

private theorem normalD_neg_lapse_squared {N : Function4} {V : Axis → Function4} {x : Four}
    (hN : DifferentiableAt ℝ N x) : normalD V (fun p => -(N p)^2) x = -(2 * N x * normalD V N x) := by
  simp only [normalD, d4_neg_lapse_squared hN, mul_neg, Finset.sum_neg_distrib, mul_sub]
  have he : (∑ k, V k x * (2 * N x * d4 N k.succ x)) =
      (2 * N x) * (∑ k, V k x * d4 N k.succ x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  ring

private theorem lower_bracket {h : Four → Mat3} {N : Function4} {V : Axis → Function4}
    {x : Four} (hh : (h x).IsSymm) (j : Axis) :
    frameMetric (admMetric h N V) (admFrame V) x *ᵥ frameBracket (admFrame V) 0 j.succ x =
      Fin.cases 0 (fun a => shiftLower h V x a j) := by
  rw [admFrame_metric x hh, admFrame_bracket_normal_spatial]
  funext a
  simp only [mulVec, dotProduct, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) a
  · change -(N x)^2 * 0 + ∑ k, (0 : ℝ) * d4 (V k) j.succ x = _
    simp
  · change 0 * (0 : ℝ) + ∑ k, h x a k * d4 (V k) j.succ x = shiftLower h V x a j
    simp only [zero_mul, zero_add, shiftLower]

private theorem admFrameConnection_lower {h : Four → Mat3} {N : Function4} {V : Axis → Function4}
    {x : Four} (hg : ContDiffAt ℝ 1 (admMetric h N V) x)
    (hN : DifferentiableAt ℝ N x) (hV : ∀ k, ContDiffAt ℝ 1 (V k) x)
    (hh : ∀ᶠ p in 𝓝 x, (h p).IsSymm) (hdet : IsUnit (admMetric h N V x).det)
    (i : Index) :
    frameMetric (admMetric h N V) (admFrame V) x * frameConnection (admMetric h N V) (admFrame V) i x =
      connectionLower h N V i x := by
  let g := admMetric h N V
  let Q := admFrame V
  let M := frameMetric g Q
  have hg' : ∀ᶠ p in 𝓝 x, (g p).IsSymm := hh.mono fun p hp => assemble_symm _ _ _ hp
  obtain ⟨hmetric, ht⟩ := connection_local hg' hdet
  have hk := frameConnection_koszul hg (admFrame_smooth_at hV)
    (shiftFrame_isUnit_det (fun k => V k x)) hg'.self_of_nhds hmetric ht
  have d00 (i : Index) : frameD Q M i x 0 0 =
      Fin.cases (-(2 * N x * normalD V N x)) (fun k => -(2 * N x * d4 N k.succ x)) i := by
    have he : (fun p => M p 0 0) =ᶠ[𝓝 x] (fun p => -(N p)^2) :=
      hh.mono fun p hp => congrArg (fun A : Tensor => A 0 0) (admFrame_metric p hp)
    rw [frameD_entry_congr he i]
    exact Fin.cases (normalD_neg_lapse_squared hN)
      (fun k => d4_neg_lapse_squared hN k.succ) i
  have dzL (i : Index) (a : Axis) : frameD Q M i x 0 a.succ = 0 := by
    have he : (fun p => M p 0 a.succ) =ᶠ[𝓝 x] (fun _ => 0) :=
      hh.mono fun p hp => congrArg (fun A : Tensor => A 0 a.succ) (admFrame_metric p hp)
    rw [frameD_entry_congr he i]
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [normalD, d4]
  have dzR (i : Index) (a : Axis) : frameD Q M i x a.succ 0 = 0 := by
    have he : (fun p => M p a.succ 0) =ᶠ[𝓝 x] (fun _ => 0) :=
      hh.mono fun p hp => congrArg (fun A : Tensor => A a.succ 0) (admFrame_metric p hp)
    rw [frameD_entry_congr he i]
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [normalD, d4]
  have dss (i : Index) (a b : Axis) : frameD Q M i x a.succ b.succ =
      Fin.cases (normalD V (fun p => h p a b) x)
        (fun k => d4 (fun p => h p a b) k.succ x) i := by
    have he : (fun p => M p a.succ b.succ) =ᶠ[𝓝 x] (fun p => h p a b) :=
      hh.mono fun p hp => congrArg (fun A : Tensor => A a.succ b.succ) (admFrame_metric p hp)
    exact frameD_entry_congr he i
  have b0 (j : Axis) : M x *ᵥ frameBracket Q 0 j.succ x =
      Fin.cases 0 (fun a => shiftLower h V x a j) := lower_bracket hh.self_of_nhds j
  have b1 (j : Axis) : M x *ᵥ frameBracket Q j.succ 0 x =
      -Fin.cases 0 (fun a => shiftLower h V x a j) := by
    rw [show frameBracket Q j.succ 0 x = -frameBracket Q 0 j.succ x from
      admFrame_bracket_antisymm V j.succ 0 x, mulVec_neg, b0]
  have bs (i j : Axis) : M x *ᵥ frameBracket Q i.succ j.succ x = 0 := by
    rw [show frameBracket Q i.succ j.succ x = 0 from admFrame_bracket_spatial V i j x, mulVec_zero]
  have bz : M x *ᵥ frameBracket Q 0 0 x = 0 := by
    rw [show frameBracket Q 0 0 x = 0 from admFrame_bracket_self V 0 x, mulVec_zero]
  ext a j
  change (M x * frameConnection g Q i x) a j = _
  have he := hk i j a
  change 2 * (M x * frameConnection g Q i x) a j =
    frameD Q M i x a j + frameD Q M j x a i - frameD Q M a x i j +
      (M x *ᵥ frameBracket Q i j x) a - (M x *ᵥ frameBracket Q j a x) i +
      (M x *ᵥ frameBracket Q a i x) j at he
  induction i using Fin.cases <;> induction a using Fin.cases <;> induction j using Fin.cases <;>
    simp only [d00, dzL, dzR, dss, b0, b1, bs, bz, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
      Pi.neg_apply] at he <;>
    simp only [connectionLower, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      lapseCurvature, sliceConnectionLower]
  all_goals linarith only [he]


def lapseGradient (N : Function4) (x : Four) (i : Axis) : ℝ := d4 N i.succ x

def mixedLapseCurvature (h : Four → Mat3) (V : Axis → Function4) (x : Four)
    (a i : Axis) : ℝ := ((h x)⁻¹ *ᵥ (fun b => lapseCurvature h V x b i)) a

def sliceConnection (h : Four → Mat3) (x : Four) (a i j : Axis) : ℝ :=
  ((h x)⁻¹ *ᵥ (fun b => sliceConnectionLower h x b i j)) a

/-- Upper components of the connection in the frame `(∂t−V, ∂i)`. -/
def admConnection (h : Four → Mat3) (N : Function4) (V : Axis → Function4)
    (i : Index) (x : Four) : Tensor :=
  Matrix.of (Fin.cases
    (Fin.cases
      (Fin.cases (normalD V N x / N x) (fun j => d4 N j.succ x / N x))
      (fun a => Fin.cases (N x * ((h x)⁻¹ *ᵥ lapseGradient N x) a)
        (fun j => mixedLapseCurvature h V x a j + d4 (V a) j.succ x)))
    (fun i => Fin.cases
      (Fin.cases (d4 N i.succ x / N x) (fun j => lapseCurvature h V x i j / (N x)^2))
      (fun a => Fin.cases (mixedLapseCurvature h V x a i) (fun j => sliceConnection h x a i j))) i)

theorem frameConnection_adm {h : Four → Mat3} {N : Function4} {V : Axis → Function4}
    {x : Four} (hg : ContDiffAt ℝ 1 (admMetric h N V) x)
    (hN : DifferentiableAt ℝ N x) (hV : ∀ k, ContDiffAt ℝ 1 (V k) x)
    (hh : ∀ᶠ p in 𝓝 x, (h p).IsSymm) (hp : (h x).PosDef) (hn : 0 < N x)
    (i : Index) :
    frameConnection (admMetric h N V) (admFrame V) i x = admConnection h N V i x := by
  let M := frameMetric (admMetric h N V) (admFrame V) x
  have hdet : IsUnit (admMetric h N V x).det := by
    change IsUnit (assemble (h x) (N x) (fun k => V k x)).det
    rw [det_assemble _ _ _ hh.self_of_nhds]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn.ne')) hp.det_pos.ne')
  have hM : IsUnit M.det := by
    unfold M frameMetric
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact ((shiftFrame_isUnit_det fun k => V k x).mul hdet).mul
      (shiftFrame_isUnit_det fun k => V k x)
  have hH : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hc := admFrameConnection_lower hg hN hV hh hdet i
  change M * frameConnection (admMetric h N V) (admFrame V) i x = _ at hc
  have hC : M * admConnection h N V i x = connectionLower h N V i x := by
    have mh (v : Axis → ℝ) : h x *ᵥ ((h x)⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hH, one_mulVec]
    unfold M
    rw [admFrame_metric x hh.self_of_nhds]
    ext a j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ]
    induction i using Fin.cases <;> induction a using Fin.cases <;> induction j using Fin.cases
    all_goals
      simp only [admConnection, connectionLower, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    · field_simp
    · field_simp
    · change (h x *ᵥ (N x • ((h x)⁻¹ *ᵥ lapseGradient N x))) _ = _
      rw [mulVec_smul, mh]
      rfl
    · change (h x *ᵥ ((h x)⁻¹ *ᵥ (fun b => lapseCurvature h V x b _) +
        (fun b => d4 (V b) (Fin.succ _) x))) _ = _
      rw [mulVec_add, mh]
      rfl
    · field_simp
    · field_simp
    · change (h x *ᵥ ((h x)⁻¹ *ᵥ (fun b => lapseCurvature h V x b _))) _ = _
      rw [mh]
    · change (h x *ᵥ ((h x)⁻¹ *ᵥ (fun b => sliceConnectionLower h x b _ _))) _ = _
      rw [mh]
  have he := congrArg (fun A : Tensor => M⁻¹ * A) (hc.trans hC.symm)
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hM] using he

theorem sliceConnection_eq {h : Four → Mat3} {t : ℝ} {r : Space3}
    (hh : ∀ i j, DifferentiableAt ℝ (fun p => h p i j) (t, r)) (a i j : Axis) :
    sliceConnection h (t, r) a i j = gamma3 (fun y => h (t, y)) r a i j := by
  simp only [sliceConnection, mulVec, dotProduct, sliceConnectionLower, gamma3, d4_space (hh _ _),
    mul_div_assoc, Finset.sum_div]


theorem frameCurvature_adm {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {x : Four}
    (hC : ∀ i, frameConnection (admMetric h N V) (admFrame V) i =ᶠ[𝓝 x]
      admConnection h N V i) (i j : Index) :
    frameCurvature (admMetric h N V) (admFrame V) i j x =
      frameD (admFrame V) (admConnection h N V j) i x -
        frameD (admFrame V) (admConnection h N V i) j x +
        (admConnection h N V i x * admConnection h N V j x -
          admConnection h N V j x * admConnection h N V i x) -
        ∑ a, frameBracket (admFrame V) i j x a • admConnection h N V a x := by
  have hd (i j : Index) :
      frameD (admFrame V) (frameConnection (admMetric h N V) (admFrame V) j) i x =
        frameD (admFrame V) (admConnection h N V j) i x := by
    ext a b
    exact (frameD_entry_congr ((hC j).fun_comp fun M => M a b) i).trans
      (frameD_entry_congr (EventuallyEq.rfl : (fun p => admConnection h N V j p a b) =ᶠ[𝓝 x]
        (fun p => admConnection h N V j p a b)) i).symm
  have he (a : Index) : frameConnection (admMetric h N V) (admFrame V) a x =
      admConnection h N V a x := (hC a).eq_of_nhds
  rw [frameCurvature_components (g := admMetric h N V) (Q := admFrame V) (x := x)
    (shiftFrame_isUnit_det fun k => V k x) i j]
  rw [hd i j, hd j i, he i, he j]
  congr 1
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (fun A : Tensor => frameBracket (admFrame V) i j x a • A) (he a)

def sliceCurvature (h : Four → Mat3) (x : Four) (a b i j : Axis) : ℝ :=
  d4 (fun p => sliceConnection h p a j b) i.succ x -
    d4 (fun p => sliceConnection h p a i b) j.succ x +
    ∑ k, (sliceConnection h x a i k * sliceConnection h x k j b -
      sliceConnection h x a j k * sliceConnection h x k i b)

theorem frameCurvature_gauss {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {x : Four}
    (hC : ∀ i, frameConnection (admMetric h N V) (admFrame V) i =ᶠ[𝓝 x]
      admConnection h N V i) (a b i j : Axis) :
    frameCurvature (admMetric h N V) (admFrame V) i.succ j.succ x a.succ b.succ =
      sliceCurvature h x a b i j +
        (mixedLapseCurvature h V x a i * lapseCurvature h V x j b -
          mixedLapseCurvature h V x a j * lapseCurvature h V x i b) / (N x)^2 := by
  rw [frameCurvature_adm hC, admFrame_bracket_spatial]
  simp only [frameD_spatial, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero]
  simp only [Fin.sum_univ_succ (n := 3)]
  simp only [admConnection, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, sliceCurvature]
  rw [Finset.sum_sub_distrib]
  ring

end QG.Scalar.Geometry.ADM
