import QG.Canonical.ProperChange

/-! The gravitational momentum generator is local in the spatial slice
and linear in the smooth lapse and shift. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical.ProperChange

private theorem partialD_germ {f g : Function3} {r : Space3} (h : f =ᶠ[𝓝 r] g) (i : Axis) :
    partialD f i =ᶠ[𝓝 r] partialD g i :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hq => congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) hq

private theorem partialD_add_at {f g : Function3} {r : Space3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (i : Axis) :
    partialD (f + g) i r = partialD f i r + partialD g i r :=
  congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) (fderiv_add hf hg)

private theorem partialD_add_near {f g : Function3} {r : Space3}
    (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) (i : Axis) :
    partialD (f + g) i =ᶠ[𝓝 r] partialD f i + partialD g i := by
  filter_upwards [hf.eventually (by simp),
    hg.eventually (by simp)] with q hfq hgq
  exact partialD_add_at (hfq.differentiableAt (by decide)) (hgq.differentiableAt (by decide)) i

private theorem partialD_contDiffAt_one {f : Function3} {r : Space3}
    (hf : ContDiffAt ℝ 2 f r) (i : Axis) : ContDiffAt ℝ 1 (partialD f i) r :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem hessian_add_at (h : Metric3) {f g : Function3} {r : Space3}
    (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) :
    CurvatureChange.hessian h (f + g) r =
      CurvatureChange.hessian h f r + CurvatureChange.hessian h g r := by
  ext i j
  have h₂ := (partialD_germ (partialD_add_near hf hg j) i).eq_of_nhds
  rw [partialD_add_at (partialD_contDiffAt_one hf j).differentiableAt_one
    (partialD_contDiffAt_one hg j).differentiableAt_one] at h₂
  simp only [CurvatureChange.hessian, Matrix.of_apply, Matrix.add_apply, covHess, h₂,
    partialD_add_at (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)), mul_add,
    Finset.sum_add_distrib]
  ring

private theorem stress_add_at (c : Constants) (z : Fields) (p : Potentials)
    {f g : Function3} {r : Space3} (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) :
    Hamiltonian.stress c z p (f + g) r = Hamiltonian.stress c z p f r + Hamiltonian.stress c z p g r := by
  ext i j
  simp only [Hamiltonian.stress, CurvatureChange.load, hessian_add_at _ hf hg, dot3, raised,
    Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem momentumLie_add_at (P : Metric3) {X Y : Vector3} {r : Space3}
    (hX : ∀ i, DifferentiableAt ℝ (X i) r) (hY : ∀ i, DifferentiableAt ℝ (Y i) r) :
    momentumLie P (X + Y) r = momentumLie P X r + momentumLie P Y r := by
  ext i j
  simp only [momentumLie, Matrix.of_apply, Matrix.add_apply, Pi.add_apply,
    partialD_add_at (hX _) (hY _), add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- Add two smooth multiplier pairs at the same installed canonical slice. -/
theorem sliceGenerator_momentum_add_at (c : Constants) (A : SliceData)
    (m n : Potentials) (r : Space3)
    (hm : ContDiffAt ℝ 2 m.u r) (hn : ContDiffAt ℝ 2 n.u r)
    (hY : ∀ i, DifferentiableAt ℝ (m.Y i) r) (hZ : ∀ i, DifferentiableAt ℝ (n.Y i) r) :
    (sliceGenerator c A ⟨m.u + n.u, m.Y + n.Y⟩).2.1 r =
      (sliceGenerator c A m).2.1 r + (sliceGenerator c A n).2.1 r := by
  simp only [sliceGenerator, ofDirections, generator]
  rw [momentumLie_add_at _ hY hZ, stress_add_at _ _ _ hm hn]
  abel

/-- A constant multiplier of lapse and shift multiplies the momentum rate. -/
theorem sliceGenerator_momentum_scale_at (c : Constants) (A : SliceData)
    (m : Potentials) (s : ℝ) (r : Space3) :
    (sliceGenerator c A ⟨s • m.u, s • m.Y⟩).2.1 r =
      s • (sliceGenerator c A m).2.1 r := by
  let z := sliceFields c A
  let p := slicePotentials
  have hd (f : Function3) (i : Axis) : partialD (s • f) i = s • partialD f i :=
    partialD_scale s f i
  have hess : CurvatureChange.hessian (z.metric c p) (s • m.u) r =
      s • CurvatureChange.hessian (z.metric c p) m.u r := by
    ext i j
    simp only [CurvatureChange.hessian, Matrix.of_apply, covHess, hd, Pi.smul_apply,
      smul_eq_mul, Matrix.smul_apply, Finset.mul_sum, mul_sub]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hRaised (B H : Mat3) : raised B (s • H) = s • raised B H := by
    ext i j
    simp only [raised, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm _ s, ← Finset.mul_sum]
  have hDot (B H : Mat3) : dot3 B (s • H) = s * dot3 B H := by
    rw [dot3_comm, dot3_scale, dot3_comm]
  have hStress : Hamiltonian.stress c z p (s • m.u) r = s • Hamiltonian.stress c z p m.u r := by
    ext i j
    simp only [Hamiltonian.stress, CurvatureChange.load, hess,
      hDot, hRaised, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.smul_apply]
    ring
  have hLie : momentumLie (z.momentum c p) (s • m.Y) r =
      s • momentumLie (z.momentum c p) m.Y r := by
    ext i j
    change (∑ k, ((s • m.Y k) r * entryD (z.momentum c p) k i j r +
      partialD (s • m.Y k) k r * z.momentum c p r i j -
      z.momentum c p r k j * partialD (s • m.Y i) k r -
      z.momentum c p r i k * partialD (s • m.Y j) k r)) = _
    simp only [momentumLie, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hd,
      Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change momentumLie (z.momentum c p) (s • m.Y) r - Hamiltonian.stress c z p (s • m.u) r =
    s • (momentumLie (z.momentum c p) m.Y r - Hamiltonian.stress c z p m.u r)
  rw [hLie, hStress, smul_sub]

private theorem gamma3_germ {h k : Metric3} {r : Space3} (hh : h =ᶠ[𝓝 r] k) (a i j : Axis) :
    (fun y => gamma3 h y a i j) =ᶠ[𝓝 r] fun y => gamma3 k y a i j := by
  have hD : ∀ᶠ x in 𝓝 r, ∀ b l m : Axis,
      partialD (fun y => h y l m) b x = partialD (fun y => k y l m) b x :=
    Filter.eventually_all.mpr fun b => Filter.eventually_all.mpr fun l =>
      Filter.eventually_all.mpr fun m => partialD_germ (hh.fun_comp fun A => A l m) b
  filter_upwards [hh, hD] with x hx hxD
  simp only [gamma3, hx, hxD]

private theorem ricci3_eq_of_germ {h k : Metric3} {r : Space3} (hh : h =ᶠ[𝓝 r] k) (i j : Axis) :
    ricci3 h r i j = ricci3 k r i j := by
  have hΓ (a b d : Axis) := (gamma3_germ hh a b d).eq_of_nhds
  have hD (a b d e : Axis) := (partialD_germ (gamma3_germ hh a b d) e).eq_of_nhds
  simp only [ricci3, hΓ, hD]

/-- The physical momentum rate depends only on the spatial germs at the
marked point, including the lapse and shift. -/
theorem sliceGenerator_momentum_congr_at (c : Constants) {A B : SliceData}
    {m n : Potentials} {r : Space3} (hh : A.1 =ᶠ[𝓝 r] B.1)
    (hP : A.2.1 =ᶠ[𝓝 r] B.2.1) (hφ : A.2.2.1 =ᶠ[𝓝 r] B.2.2.1)
    (hπ : A.2.2.2 =ᶠ[𝓝 r] B.2.2.2) (hN : m.u =ᶠ[𝓝 r] n.u)
    (hV : ∀ i, m.Y i =ᶠ[𝓝 r] n.Y i) :
    (sliceGenerator c A m).2.1 r = (sliceGenerator c B n).2.1 r := by
  have hh₀ := hh.eq_of_nhds
  have hP₀ := hP.eq_of_nhds
  have hπ₀ := hπ.eq_of_nhds
  have hN₀ := hN.eq_of_nhds
  have hV₀ (i : Axis) := (hV i).eq_of_nhds
  have hDN (i : Axis) := (partialD_germ hN i).eq_of_nhds
  have hDDN (i j : Axis) := (partialD_germ (partialD_germ hN j) i).eq_of_nhds
  have hDV (i j : Axis) := (partialD_germ (hV i) j).eq_of_nhds
  have hDP (i j a : Axis) : partialD (fun y => A.2.1 y i j) a r =
      partialD (fun y => B.2.1 y i j) a r :=
    (partialD_germ (hP.fun_comp fun M => M i j) a).eq_of_nhds
  have hDφ (i : Axis) := (partialD_germ hφ i).eq_of_nhds
  have hΓ (a i j : Axis) := (gamma3_germ hh a i j).eq_of_nhds
  have hRic (i j : Axis) := ricci3_eq_of_germ hh i j
  have hRic' : ricci3 A.1 r = ricci3 B.1 r := funext fun i => funext (hRic i)
  have hSc : scalar3 A.1 r = scalar3 B.1 r := by simp only [scalar3, hh₀, hRic]
  have hH : CurvatureChange.hessian A.1 m.u r = CurvatureChange.hessian B.1 n.u r := by
    ext i j
    simp only [CurvatureChange.hessian, Matrix.of_apply, covHess, hDDN, hΓ, hDN]
  have hL : momentumLie A.2.1 m.Y r = momentumLie B.2.1 n.Y r := by
    ext i j
    simp only [momentumLie, Matrix.of_apply, entryD, hV₀, hDV, hP₀, hDP]
  simp only [sliceGenerator, ofDirections, generator, Hamiltonian.stress, sliceFields_metric,
    sliceFields_momentum, CurvatureChange.load, hL, hh₀, hP₀, hN₀, hRic', hSc, hH,
    show (sliceFields c A).pi = A.2.2.2 from rfl,
    show (sliceFields c B).pi = B.2.2.2 from rfl,
    show (sliceFields c A).phi = A.2.2.1 from rfl,
    show (sliceFields c B).phi = B.2.2.1 from rfl, hπ₀, hDφ]


/-- The scalar constraint at a point depends on the same spatial field germs. -/
theorem sliceScalarResidual_congr_at (c : Constants) {A B : SliceData} {r : Space3}
    (hh : A.1 =ᶠ[𝓝 r] B.1) (hP : A.2.1 =ᶠ[𝓝 r] B.2.1)
    (hφ : A.2.2.1 =ᶠ[𝓝 r] B.2.2.1) (hπ : A.2.2.2 =ᶠ[𝓝 r] B.2.2.2) :
    SpatialSimilarity.scalarResidual c (sliceFields c A) slicePotentials r =
      SpatialSimilarity.scalarResidual c (sliceFields c B) slicePotentials r := by
  have hDφ (i : Axis) := (partialD_germ hφ i).eq_of_nhds
  have hSc : scalar3 A.1 r = scalar3 B.1 r := by
    simp only [scalar3, hh.eq_of_nhds, ricci3_eq_of_germ hh]
  simp only [SpatialSimilarity.scalarResidual, sliceFields_metric, sliceFields_momentum,
    hSc, hh.eq_of_nhds, hP.eq_of_nhds, hπ.eq_of_nhds, hDφ,
    show (sliceFields c A).pi = A.2.2.2 from rfl,
    show (sliceFields c B).pi = B.2.2.2 from rfl,
    show (sliceFields c A).phi = A.2.2.1 from rfl,
    show (sliceFields c B).phi = B.2.2.1 from rfl]

end QG.Scalar.Integration
