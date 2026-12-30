import QG.Scalar.Geometry.Dirichlet.ConstraintVariation
import QG.Scalar.Geometry.Dirichlet.MixedLocalization
import QG.Scalar.Geometry.Dirichlet.LapseBracket
import QG.Scalar.Geometry.Dirichlet.ResidualRegularity
import QG.Scalar.Geometry.Spacetime.ShiftBracket

/-! First-order preservation of all ADM constraints, obtained by testing
pointwise time derivatives of the residuals against compact multipliers. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology ContDiff
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity QG.Scalar.Geometry

set_option maxHeartbeats 950000

private theorem generator_pair_split {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {n : Function3} {X : Vector3}
    (hn : ContDiff ℝ 2 n) (hX : Current X) (x : Space3) (D : Direction) :
    pairing D (generator c z p n X x) = pairing D (generator c z p n 0 x) +
      pairing D (generator c z p 0 X x) := by
  have h0 : Current (0 : Vector3) := fun i => by
    change ContDiff ℝ 1 (fun _ : Space3 => (0 : ℝ))
    exact contDiff_const
  have hg (h : Metric3) : metricLie h 0 x = 0 := by ext i j; simp [metricLie, lieMetric]
  have hP (P : Metric3) : momentumLie P 0 x = 0 := by ext i j; simp [momentumLie]
  have hs : stress c z p 0 x = 0 := by
    have hH : CurvatureChange.hessian (z.metric c p) 0 x = 0 := by
      ext i j
      simp [CurvatureChange.hessian, covHess]
    ext i j
    simp [stress, CurvatureChange.load, hH, raised, dot3]
  have hf : scalarFlow (z.metric c p) z n X =
      scalarFlow (z.metric c p) z n 0 + scalarFlow (z.metric c p) z 0 X := by
    funext i y
    simp [scalarFlow]
  have hn0 : ContDiff ℝ 2 (0 : Function3) := contDiff_const
  have hd : divergence (scalarFlow (z.metric c p) z n X) x =
      divergence (scalarFlow (z.metric c p) z n 0) x +
        divergence (scalarFlow (z.metric c p) z 0 X) x := by
    rw [hf, (scalarFlow_smooth H hn h0).div_add (scalarFlow_smooth H hn0 hX)]
  simp only [pairing, generator, hg, hP, hs, hd, Pi.zero_apply, zero_smul,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, zero_sub, sub_zero, dot3_add_right]
  have he (A B : Mat3) : dot3 A (-B) = -dot3 A B := by
    simp only [dot3, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have he' (A B C : Mat3) : dot3 A (B - C) = dot3 A B - dot3 A C := by
    rw [sub_eq_add_neg, dot3_add_right, he, sub_eq_add_neg]
  rw [he, he']
  ring

private theorem integral_split_zero {f g h : Function3}
    (hf : Integrable f) (hg : Integrable g) (he : ∀ x, f x = g x + h x)
    (eg : (∫ x, g x) = 0) (eh : (∫ x, h x) = 0) : (∫ x, f x) = 0 := by
  have hh : Integrable h := (hf.sub hg).congr (.of_forall fun x => by
    change f x - g x = h x
    rw [he, add_sub_cancel_left])
  calc
    (∫ x, f x) = ∫ x, g x + h x := integral_congr_ae (.of_forall he)
    _ = 0 := by rw [integral_add hg hh, eg, eh, add_zero]

private theorem pointwise_time_derivative_zero {F : ℝ × Space3 → ℝ}
    (hF : ∀ᶠ t in 𝓝 0, ∀ x, ContDiffAt ℝ 1 F (t,x))
    (htest : ∀ m : Function3, ContDiff ℝ ∞ m → HasCompactSupport m →
      HasDerivAt (fun t => ∫ x, m x * (F (t,x) - F (0,x))) 0 0) (x : Space3) :
    HasDerivAt (fun t => F (t,x)) 0 0 := by
  let D : Function3 := fun x => fderiv ℝ F (0,x) (1,0)
  have hd (x : Space3) : HasDerivAt (fun t => F (t,x)) (D x) 0 := by
    have hline : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    exact ((hF.self_of_nhds x).differentiableAt_one.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline rfl
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x => by
    have h := ((hF.self_of_nhds x).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (h.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl).clm_apply
      continuousAt_const
  have hz : D = 0 := by
    apply zero_of_compact_pairings hc
    intro m hm hmK
    let G := fun a : ℝ × Space3 => m a.2 * (F a - F (0,a.2))
    have hm₁ : ContDiff ℝ 1 m := hm.of_le (by simp)
    have hG : ∀ᶠ t in 𝓝 0, ∀ x, ContDiffAt ℝ 1 G (t,x) := by
      filter_upwards [hF] with t ht x
      have hz : ContDiffAt ℝ 1 (fun a : ℝ × Space3 => F (0,a.2)) (t,x) :=
        (hF.self_of_nhds x).comp (t,x) (contDiffAt_const.prodMk contDiffAt_snd)
      exact (hm₁.comp contDiff_snd).contDiffAt.mul ((ht x).sub hz)
    have hs (t : ℝ) (x : Space3) (hx : x ∉ tsupport m) : G (t,x) = 0 := by
      simp [G, image_eq_zero_of_notMem_tsupport hx]
    have hgd (x : Space3) : HasDerivAt (fun t => G (t,x)) (m x * D x) 0 :=
      ((hd x).sub_const (F (0,x))).const_mul (m x)
    exact (integral_joint_derivative hmK hG hs hgd).unique (htest m hm hmK)
  simpa only [congrFun hz x, Pi.zero_apply] using hd x

/-- The actual canonical generator has zero first variation against every
compact lapse test on the ADM constraint surface. -/
theorem compact_lapse_tangent_test {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t)) (he : (z 0).AdmEquations c (p 0))
    (hh : MatSmooth 3 ((z 0).metric c (p 0))) (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi)
    {n m : Function3} (hn : ContDiff ℝ 3 n) (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m)
    {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hdir : ∀ x, direction c z p x = generator c (z 0) (p 0) n X x) :
    HasDerivAt (fun t => ∫ x, m x * (scalarResidual c (z t) (p t) x - scalarResidual c (z 0) (p 0) x)) 0 0 := by
  have hn₂ : ContDiff ℝ 2 n := hn.of_le (by decide)
  have hm₂ : ContDiff ℝ 2 m := hm.of_le (by decide)
  have hx : Current X := fun i => (hX i).of_le (by decide)
  obtain ⟨hI, hD⟩ := compact_lapse_first_variation_data F H hR hh hP hφ hm hmK
  simp_rw [hdir] at hI hD
  have hp := (lapse_bracket_integral H hm₂ hn₂ hmK).1
  have hp0 := lapse_bracket_zero H he hm₂ hn₂ hmK
  have hm0 := mixed_lapse_test_zero H he hh hP hφ hm hmK hX
  rwa [integral_split_zero hI hp (fun _ => generator_pair_split H hn₂ hx _ _) hp0 hm0] at hD

/-- The actual canonical generator has zero first variation against every
compact shift test on the ADM constraint surface. -/
theorem compact_shift_tangent_test {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t)) (he : (z 0).AdmEquations c (p 0))
    (hh : MatSmooth 3 ((z 0).metric c (p 0))) (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi) (hπ : ContDiff ℝ 2 (z 0).pi)
    {n : Function3} (hn : ContDiff ℝ 3 n) {X V : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hV : ∀ i, ContDiff ℝ 3 (V i)) (hVK : ∀ i, HasCompactSupport (V i))
    (hdir : ∀ x, direction c z p x = generator c (z 0) (p 0) n X x) :
    HasDerivAt (fun t => ∫ x, shiftDensity c (z t) (p t) V x - shiftDensity c (z 0) (p 0) V x) 0 0 := by
  have hn₂ : ContDiff ℝ 2 n := hn.of_le (by decide)
  have hX₂ : ∀ i, ContDiff ℝ 2 (X i) := fun i => (hX i).of_le (by decide)
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hV₂ (i : Axis) : ContDiff ℝ 2 (V i) := (hV i).of_le (by decide)
  obtain ⟨hI, hD⟩ := compact_shift_residual_first_variation_data F H hR hP hπ hV₂ hVK
  simp_rw [hdir] at hI hD
  have hp := (shift_bracket_integral H hV₂ hX₂ hVK).1
  have hp0 := shift_bracket_zero H he hV₂ hX₂ hVK
  have hm0 := mixed_shift_test_zero H he hh hP hφ hn hV hVK
  have hsum (x : Space3) := (generator_pair_split H hn₂ hx x (generator c (z 0) (p 0) 0 V x)).trans
    (add_comm _ _)
  rwa [integral_split_zero hI hp hsum hp0 hm0] at hD

/-- A regular curve with the canonical lapse–shift tangent has zero
pointwise first variation of all four ADM residuals on the constraint surface. -/
theorem constraint_tangency {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t)) (he : (z 0).AdmEquations c (p 0))
    (hh : MatSmooth 3 ((z 0).metric c (p 0))) (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi) (hπ : ContDiff ℝ 2 (z 0).pi)
    (hC : ∀ᶠ t in 𝓝 0, ∀ x, ContDiffAt ℝ 1
      (fun a : ℝ × Space3 => scalarResidual c (z a.1) (p a.1) a.2) (t,x))
    (hM : ∀ i, ∀ᶠ t in 𝓝 0, ∀ x, ContDiffAt ℝ 1
      (fun a : ℝ × Space3 => momentumResidual c (z a.1) (p a.1) a.2 i) (t,x))
    {n : Function3} (hn : ContDiff ℝ 3 n) {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hdir : ∀ x, direction c z p x = generator c (z 0) (p 0) n X x)
    (x : Space3) : HasDerivAt (fun t => scalarResidual c (z t) (p t) x) 0 0 ∧
      ∀ i, HasDerivAt (fun t => momentumResidual c (z t) (p t) x i) 0 0 := by
  constructor
  · apply pointwise_time_derivative_zero hC
    intro m hm hmK
    exact compact_lapse_tangent_test F H hR he hh hP hφ hn (hm.of_le (by simp)) hmK hX hdir
  · intro i
    apply pointwise_time_derivative_zero (hM i)
    intro m hm hmK
    let V : Vector3 := fun j => if j = i then m else 0
    have hV₃ (j : Axis) : ContDiff ℝ 3 (V j) := by
      by_cases h : j = i
      · simpa [V, h] using hm.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)
      · rw [show V j = (0 : Function3) by simp [V, h]]
        exact contDiff_const
    have hVK (j : Axis) : HasCompactSupport (V j) := by
      by_cases h : j = i
      · simpa [V, h] using hmK
      · simp [V, h, HasCompactSupport.zero]
    have hD := compact_shift_tangent_test F H hR he hh hP hφ hπ hn hX hV₃ hVK hdir
    refine hD.congr_of_eventuallyEq (.of_forall fun t => integral_congr_ae (.of_forall fun x => ?_))
    have hV (w : Fields) (q : Potentials) : shiftDensity c w q V x = m x * momentumResidual c w q x i := by
      simp only [shiftDensity, V, ite_apply, ite_mul, Pi.zero_apply, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change m x * (momentumResidual c (z t) (p t) x i - momentumResidual c (z 0) (p 0) x i) =
      shiftDensity c (z t) (p t) V x - shiftDensity c (z 0) (p 0) V x
    rw [hV, hV, mul_sub]

/-- Jointly `C³` metric and `C²` momentum suffice to recover pointwise
constraint tangency from the compact bracket pairings. -/
theorem constraint_tangency_of_family {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t)) (he : (z 0).AdmEquations c (p 0))
    (hh : MatSmooth 3 ((z 0).metric c (p 0))) (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi) (hπ : ContDiff ℝ 2 (z 0).pi)
    (hG : ∀ i j, ContDiff ℝ 3 (fun a : ℝ × Space3 => (z a.1).metric c (p a.1) a.2 i j))
    (hQ : ∀ i j, ContDiff ℝ 2 (fun a : ℝ × Space3 => (z a.1).momentum c (p a.1) a.2 i j))
    {n : Function3} (hn : ContDiff ℝ 3 n) {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hdir : ∀ x, direction c z p x = generator c (z 0) (p 0) n X x) (x : Space3) :
    HasDerivAt (fun t => scalarResidual c (z t) (p t) x) 0 0 ∧
      ∀ i, HasDerivAt (fun t => momentumResidual c (z t) (p t) x i) 0 0 := by
  refine constraint_tangency F H hR he hh hP hφ hπ ?_ (fun i => ?_) hn hX hdir x
  · exact hR.mono fun t ht r => scalarResidual_family_smooth F
      (u := (t,r)) (fun i j => (hG i j).contDiffAt) (ht.metric.pos r)
  · exact hR.mono fun t ht r => momentumResidual_family_smooth F
      (u := (t,r)) (fun j k => (hQ j k).contDiffAt) (ht.metric.pos r) i

end QG.Geometry.Hamiltonian
