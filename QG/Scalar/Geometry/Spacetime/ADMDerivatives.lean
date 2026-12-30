import QG.Scalar.Geometry.Spacetime.ADMRegular

/-! Local spatial derivatives of the ADM coefficients and their slice restrictions. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

theorem contDiffAt_mat3_iff {h : Four → Mat3} {n : WithTop ℕ∞} {x : Four} :
    ContDiffAt ℝ n h x ↔ ∀ i j, ContDiffAt ℝ n (fun p => h p i j) x := by
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  calc
    _ ↔ ContDiffAt ℝ n (e ∘ h) x := e.comp_contDiffAt_iff.symm
    _ ↔ _ := contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

theorem mat3_inv_smooth_at {h : Four → Mat3} {n : WithTop ℕ∞} {x : Four}
    (hh : ContDiffAt ℝ n h x) (hdet : IsUnit (h x).det) :
    ContDiffAt ℝ n (fun p => (h p)⁻¹) x := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := n) u
  rw [hu] at hi
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hi.fun_comp x hh

theorem d4_smooth_at {u : Function4} {x : Four} (hu : ContDiffAt ℝ 2 u x) (a : Index) :
    ContDiffAt ℝ 1 (d4 u a) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem d4_comm_at {u : Function4} {x : Four} (hu : ContDiffAt ℝ 2 u x) (a b : Index) :
    d4 (d4 u a) b x = d4 (d4 u b) a x := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hm := hu.isSymmSndFDerivAt (by norm_num)
  unfold d4
  simp [fderiv_clm_apply hd (differentiableAt_const _)]
  exact hm _ _

theorem normalD_mul {V : Axis → Function4} {f g : Function4} {x : Four}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normalD V (fun p => f p * g p) x =
      normalD V f x * g x + f x * normalD V g x := by
  simp only [normalD, Gauge.d4_mul hf hg, mul_sub, sub_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  have hd (i : Axis) :
      V i x * (d4 f i.succ x * g x) = (V i x * d4 f i.succ x) * g x := by ring
  have hg' (i : Axis) :
      V i x * (f x * d4 g i.succ x) = f x * (V i x * d4 g i.succ x) := by ring
  simp only [hd, hg']
  ring

namespace RegularADM

variable {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {x : Four}
  (H : RegularADM h N V x)
include H

theorem spatial_inv : ContDiffAt ℝ 2 (fun p => (h p)⁻¹) x :=
  mat3_inv_smooth_at (contDiffAt_mat3_iff.mpr H.spatial)
    (isUnit_iff_ne_zero.mpr H.positive.self_of_nhds.1.det_pos.ne')

theorem sliceConnection_smooth (a i j : Axis) : ContDiffAt ℝ 1 (fun p => sliceConnection h p a i j) x := by
  have hB := contDiffAt_mat3_iff.mp (H.spatial_inv.of_le (show 1 ≤ 2 by norm_num))
  have hD (a b : Axis) (k : Index) := d4_smooth_at (H.spatial a b) k
  unfold sliceConnection sliceConnectionLower mulVec dotProduct
  exact ContDiffAt.sum fun b _ =>
    (hB a b).mul ((((hD b j i.succ).add (hD b i j.succ)).sub (hD i j b.succ)).div_const _)

theorem lapseCurvature_smooth (i j : Axis) : ContDiffAt ℝ 1 (fun p => lapseCurvature h V p i j) x := by
  have hV (k : Axis) := H.shift k |>.of_le (show 1 ≤ 2 by norm_num)
  have hD := d4_smooth_at (H.spatial i j)
  have hn : ContDiffAt ℝ 1 (fun p => normalD V (fun q => h q i j) p) x :=
    (hD 0).sub (ContDiffAt.sum fun k _ => (hV k).mul (hD k.succ))
  have hsl (i j : Axis) : ContDiffAt ℝ 1 (fun p => shiftLower h V p i j) x :=
    ContDiffAt.sum fun k _ => ((H.spatial i k).of_le (by norm_num)).mul
      (d4_smooth_at (H.shift k) j.succ)
  exact ((hn.sub (hsl j i)).sub (hsl i j)).div_const _

theorem lapseCurvature_symm (i j : Axis) :
    lapseCurvature h V x i j = lapseCurvature h V x j i := by
  have he : (fun p => h p i j) =ᶠ[𝓝 x] (fun p => h p j i) :=
    H.positive.mono fun _ hp => (isHermitian_iff_isSymm.mp hp.1.1).apply j i
  have hd (a : Index) : d4 (fun p => h p i j) a x = d4 (fun p => h p j i) a x :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 a)) he.fderiv_eq
  simp only [lapseCurvature, normalD, hd]
  ring

theorem mixedLapseCurvature_smooth (i j : Axis) :
    ContDiffAt ℝ 1 (fun p => mixedLapseCurvature h V p i j) x := by
  have hB := contDiffAt_mat3_iff.mp (H.spatial_inv.of_le (show 1 ≤ 2 by norm_num))
  unfold mixedLapseCurvature mulVec dotProduct
  exact ContDiffAt.sum fun k _ => (hB i k).mul (H.lapseCurvature_smooth k j)

theorem sliceConnection_torsion_germ (a i j : Axis) :
    (fun p => sliceConnection h p a i j) =ᶠ[𝓝 x] fun p => sliceConnection h p a j i := by
  filter_upwards [H.positive.eventually_nhds] with p hp
  have he : (fun q => h q i j) =ᶠ[𝓝 p] (fun q => h q j i) :=
    hp.mono fun q hq => (isHermitian_iff_isSymm.mp hq.1.1).apply j i
  have hd (k : Index) : d4 (fun p => h p i j) k p = d4 (fun p => h p j i) k p :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) he.fderiv_eq
  simp only [sliceConnection, sliceConnectionLower, mulVec, dotProduct, hd]
  exact Finset.sum_congr rfl fun k _ => by ring

end RegularADM

theorem RegularADM.sliceConnection_restrict {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t, r))
    (a i j : Axis) :
    (fun y => sliceConnection h (t, y) a i j) =ᶠ[𝓝 r] (fun y => gamma3 (fun z => h (t, z)) y a i j) := by
  have hD (i j : Axis) : ∀ᶠ p in 𝓝 (t, r), DifferentiableAt ℝ (fun q => h q i j) p :=
    ((H.spatial i j).eventually (by simp)).mono fun _ hp => hp.differentiableAt two_ne_zero
  have he : ∀ᶠ p in 𝓝 (t, r), ∀ i j : Axis, DifferentiableAt ℝ (fun q => h q i j) p :=
    eventually_all.mpr fun i => eventually_all.mpr (hD i)
  have hc : Tendsto (fun y : Space3 => (t, y)) (𝓝 r) (𝓝 (t, r)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact (hc.eventually he).mono fun _ hp => sliceConnection_eq hp a i j

theorem RegularADM.sliceConnection_d4 {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t, r))
    (a i j k : Axis) :
    d4 (fun p => sliceConnection h p a i j) k.succ (t, r) =
      partialD (fun y => gamma3 (fun z => h (t, z)) y a i j) k r := by
  rw [d4_space ((H.sliceConnection_smooth a i j).differentiableAt one_ne_zero)]
  exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis k)) (H.sliceConnection_restrict a i j).fderiv_eq

theorem RegularADM.sliceRicci {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t, r))
    (i j : Axis) :
    ∑ a : Axis, sliceCurvature h (t, r) a i a j = ricci3 (fun y => h (t, y)) r i j := by
  simp only [sliceCurvature, ricci3]
  apply Finset.sum_congr rfl
  intro a _
  have hT (a i j : Axis) : sliceConnection h (t, r) a i j = sliceConnection h (t, r) a j i :=
    (H.sliceConnection_torsion_germ a i j).eq_of_nhds
  have hTd (a i j k : Axis) : d4 (fun p => sliceConnection h p a i j) k.succ (t, r) =
      d4 (fun p => sliceConnection h p a j i) k.succ (t, r) :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k.succ)) (H.sliceConnection_torsion_germ a i j).fderiv_eq
  rw [hTd a j i a, hTd a a i j]
  simp only [H.sliceConnection_d4, hT _ j i, hT _ a i, sliceConnection_eq
    (fun i j => (H.spatial i j).differentiableAt two_ne_zero)]

private theorem partialD_eventuallyEq {f g : Function3} {r : Space3}
    (h : f =ᶠ[𝓝 r] g) (i : Axis) : partialD f i =ᶠ[𝓝 r] partialD g i :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hq => congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) hq

/-- The intrinsic connection depends only on the spatial metric germ. -/
theorem gamma3_eventuallyEq {h k : Metric3} {r : Space3} (hh : h =ᶠ[𝓝 r] k) (a i j : Axis) :
    (fun y => gamma3 h y a i j) =ᶠ[𝓝 r] fun y => gamma3 k y a i j := by
  have hD : ∀ᶠ x in 𝓝 r, ∀ b l m : Axis,
      partialD (fun y => h y l m) b x = partialD (fun y => k y l m) b x :=
    Filter.eventually_all.mpr fun b => Filter.eventually_all.mpr fun l =>
      Filter.eventually_all.mpr fun m => partialD_eventuallyEq (hh.fun_comp fun A => A l m) b
  filter_upwards [hh, hD] with x hx hxD
  simp only [gamma3, hx, hxD]

/-- Intrinsic scalar curvature is unchanged on equal spatial metric germs. -/
theorem scalar3_eq_of_eventuallyEq {h k : Metric3} {r : Space3} (hh : h =ᶠ[𝓝 r] k) :
    scalar3 h r = scalar3 k r := by
  have hΓ (a b d : Axis) := (gamma3_eventuallyEq hh a b d).eq_of_nhds
  have hD (a b d e : Axis) := (partialD_eventuallyEq (gamma3_eventuallyEq hh a b d) e).eq_of_nhds
  simp only [scalar3, ricci3, hh.eq_of_nhds, hΓ, hD]

end QG.Scalar.Geometry.ADM
