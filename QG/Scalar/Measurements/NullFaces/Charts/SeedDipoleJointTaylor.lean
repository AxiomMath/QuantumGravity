import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleLimit

/-! Joint signed Taylor division of the original dipole derivative. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def seedFibreDerivative (f : X × ℝ → ℝ) (a : X × ℝ) :=
  fderiv ℝ f a (0,1)

def seedFibreMean (f : X × ℝ → ℝ) (a : X × ℝ) :=
  ∫ t in (0 : ℝ)..1, f (a.1,t*a.2)

theorem seedFibreDerivative_smooth {O : Set X} {I : Set ℝ}
    (hO : IsOpen O) (hI : IsOpen I) {f : X × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ I)) :
    ContDiffOn ℝ ∞ (seedFibreDerivative f) (O ×ˢ I) :=
  (hf.fderiv_of_isOpen (hO.prod hI) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem seedFibreMean_smooth [FiniteDimensional ℝ X] {O : Set X} {I : Set ℝ}
    (hO : IsOpen O) (hI : IsOpen I) (hConv : Convex ℝ I) (hZero : (0 : ℝ) ∈ I)
    {f : X × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I)) :
    ContDiffOn ℝ ∞ (seedFibreMean f) (O ×ˢ I) := by
  let read (a : (X × ℝ) × ℝ) := (a.1.1,a.2*a.1.2)
  have hRead : ContDiff ℝ ∞ read := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  apply contDiffOn_infty.mpr
  intro n
  refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral (n := n) (hO.prod hI)
    ((hO.prod hI).preimage hRead.continuous) (f := f ∘ read) ?_
    ((hf.of_le (by simp)).comp (hRead.of_le (by simp)).contDiffOn (mapsTo_preimage read (O ×ˢ I)))
  intro a ha
  refine ⟨ha.1.1,?_⟩
  simpa [read,smul_eq_mul] using hConv hZero ha.1.2 (sub_nonneg.mpr ha.2.2)
    ha.2.1 (sub_add_cancel 1 a.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem seedFibreMean_mul_eq_integral (f : X × ℝ → ℝ) (p : X) (r : ℝ) :
    r * seedFibreMean f (p,r) = ∫ s in 0..r, f (p,s) := by
  by_cases hr : r = 0
  · simp [hr]
  have h := intervalIntegral.integral_comp_mul_right (fun s => f (p,s)) hr
    (a := (0 : ℝ)) (b := 1)
  rw [zero_mul,one_mul,smul_eq_mul] at h
  change r * (∫ t in (0 : ℝ)..1, f (p,t*r)) = _
  rw [h,← mul_assoc,mul_inv_cancel₀ hr,one_mul]

theorem seedFibreTaylor_one {O : Set X} {I : Set ℝ}
    (hO : IsOpen O) (hI : IsOpen I) (hConv : Convex ℝ I) (hZero : (0 : ℝ) ∈ I)
    {f : X × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I))
    {p : X} (hp : p ∈ O) {r : ℝ} (hr : r ∈ I) :
    f (p,r) = f (p,0) + r * seedFibreMean (seedFibreDerivative f) (p,r) := by
  have hSub := hConv.ordConnected.uIcc_subset hZero hr
  have hD (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun t => f (p,t)) (seedFibreDerivative f (p,s)) s :=
    ((hf.contDiffAt ((hO.prod hI).mem_nhds ⟨hp,hs⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s p).prodMk (hasDerivAt_id' s))
  have hC := (seedFibreDerivative_smooth hO hI hf).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hp,hSub hs⟩)
  rw [seedFibreMean_mul_eq_integral,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hD s (hSub hs)) hC.intervalIntegrable]
  ring

private def dipoleJointBracket (k F U : X × ℝ → ℝ) (a : X × ℝ) :=
  F a * (k a * F a - U a) +
    a.2 * (F a * seedFibreDerivative U a - U a * seedFibreDerivative F a)

private theorem dipoleJointBracket_smooth {O : Set X} {I : Set ℝ}
    (hO : IsOpen O) (hI : IsOpen I) {k F U : X × ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ k (O ×ˢ I))
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ I))
    (hU : ContDiffOn ℝ ∞ U (O ×ˢ I)) :
    ContDiffOn ℝ ∞ (dipoleJointBracket k F U) (O ×ˢ I) :=
  (hF.mul ((hK.mul hF).sub hU)).add (contDiffOn_snd.mul
    ((hF.mul (seedFibreDerivative_smooth hO hI hU)).sub
      (hU.mul (seedFibreDerivative_smooth hO hI hF))))

private theorem dipoleJointBracket_vertex {O : Set X} {I : Set ℝ}
    (hO : IsOpen O) (hI : IsOpen I) {k F U : X × ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ k (O ×ˢ I))
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ I))
    (hU : ContDiffOn ℝ ∞ U (O ×ˢ I))
    {p : X} (hp : p ∈ O) (hZero : (0 : ℝ) ∈ I)
    (hK0 : k (p,0) = 1) (hK1 : seedFibreDerivative k (p,0) = 0)
    (hFU : F (p,0) = U (p,0)) :
    dipoleJointBracket k F U (p,0) = 0 ∧
      seedFibreDerivative (dipoleJointBracket k F U) (p,0) = 0 := by
  have ha := (hO.prod hI).mem_nhds (show (p,0) ∈ O ×ˢ I from ⟨hp,hZero⟩)
  have hLine := (hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id' (0 : ℝ))
  have hDiff {f : X × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I)) :
      HasDerivAt (fun s => f (p,s)) (seedFibreDerivative f (p,0)) 0 :=
    ((hf.contDiffAt ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hLine
  have hD := ((hDiff hF).mul (((hDiff hK).mul (hDiff hF)).sub (hDiff hU))).add
    ((hasDerivAt_id' (0 : ℝ)).mul
      (((hDiff hF).mul (hDiff (seedFibreDerivative_smooth hO hI hU))).sub
       ((hDiff hU).mul (hDiff (seedFibreDerivative_smooth hO hI hF)))))
  constructor
  · simp [dipoleJointBracket,hK0,hFU]
  · rw [(hDiff (dipoleJointBracket_smooth hO hI hK hF hU)).unique hD]
    simp only [Pi.mul_apply,Pi.sub_apply,hK0,hK1,hFU]
    ring

/-- After the scalar amplitude has been factored from the two reads,
the joint radial primitive produces the fifth-power extension. -/
theorem seedDipoleJoint_quotient_of_reads [FiniteDimensional ℝ X] {O : Set X} {I : Set ℝ}
    (hO : IsOpen O) (hI : IsOpen I) (hConv : Convex ℝ I) (hZero : (0 : ℝ) ∈ I)
    {k F U : X × ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ k (O ×ˢ I))
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ I))
    (hU : ContDiffOn ℝ ∞ U (O ×ˢ I)) :
    ∃ Q : X × ℝ → ℝ, ContDiffOn ℝ ∞ Q (O ×ˢ I) ∧
      ∀ p ∈ O, k (p,0) = 1 → seedFibreDerivative k (p,0) = 0 → F (p,0) = U (p,0) →
      ∀ r ∈ I, 0 < r → ∀ (η : ℝ) (W : ℝ → ℝ),
      W 0 = 0 → ContinuousOn W (Icc 0 r) →
      (∀ s ∈ Ioo 0 r, HasDerivAt W
        (η^2 * s^2 * (F (p,s) * (k (p,s) * F (p,s) - U (p,s)) +
          s * (F (p,s) * seedFibreDerivative U (p,s) - U (p,s) * seedFibreDerivative F (p,s)))) s) →
      W r = r^5 * η^2 * Q (p,r) := by
  let B := dipoleJointBracket k F U
  let M := seedFibreMean (seedFibreDerivative B)
  let N := seedFibreMean (seedFibreDerivative M)
  let P : X × ℝ → ℝ := fun a => a.2^4 * N a
  have hB := dipoleJointBracket_smooth hO hI hK hF hU
  have hM := seedFibreMean_smooth hO hI hConv hZero (seedFibreDerivative_smooth hO hI hB)
  have hN := seedFibreMean_smooth hO hI hConv hZero (seedFibreDerivative_smooth hO hI hM)
  let scale (a : (X × ℝ) × ℝ) := (a.1.1,a.2*a.1.2)
  have hScale : ContDiff ℝ ∞ scale := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  let Wgt (a : (X × ℝ) × ℝ) := a.2^4 * N (scale a)
  let Q (a : X × ℝ) := ∫ t in (0 : ℝ)..1, Wgt (a,t)
  have hQ : ContDiffOn ℝ ∞ Q (O ×ˢ I) := by
    apply contDiffOn_infty.mpr
    intro n
    refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral (n := n) (hO.prod hI)
      ((hO.prod hI).preimage hScale.continuous) (f := Wgt) ?_
      ((contDiffOn_snd.pow 4).mul ((hN.of_le (by simp)).comp
        (hScale.of_le (by simp)).contDiffOn (mapsTo_preimage scale (O ×ˢ I))))
    intro a ha
    refine ⟨ha.1.1,?_⟩
    simpa [scale,smul_eq_mul] using hConv hZero ha.1.2
      (sub_nonneg.mpr ha.2.2) ha.2.1 (sub_add_cancel 1 a.2)
  refine ⟨Q,hQ,?_⟩
  intro p hp hK0 hK1 hFU r hr hr₀ η W hW0 hW hDeriv
  obtain ⟨hB0,hB1⟩ := dipoleJointBracket_vertex hO hI hK hF hU hp hZero hK0 hK1 hFU
  have hM0 : M (p,0) = 0 := by
    change (∫ t in (0 : ℝ)..1, seedFibreDerivative B (p,t*0)) = 0
    simp [show seedFibreDerivative B (p,0) = 0 from hB1]
  have hFactor (s : ℝ) (hs : s ∈ I) : B (p,s) = s^2 * N (p,s) := by
    have h := seedFibreTaylor_one hO hI hConv hZero hB hp hs
    have hm := seedFibreTaylor_one hO hI hConv hZero hM hp hs
    change B (p,s) = B (p,0) + s * M (p,s) at h
    change M (p,s) = M (p,0) + s * N (p,s) at hm
    rw [h,hm,hM0,show B (p,0) = 0 from hB0]
    ring
  have hSub := hConv.ordConnected.out hZero hr
  have hP : ContinuousOn (fun s => η^2 * P (p,s)) (Icc 0 r) :=
    (continuousOn_const.mul ((contDiffOn_snd.pow 4).mul hN).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hp,hSub hs⟩)
  have hWD (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt W (η^2 * P (p,s)) s := by
    have h := hDeriv s hs
    change HasDerivAt W (η^2 * s^2 * B (p,s)) s at h
    rw [hFactor s (hSub (Ioo_subset_Icc_self hs))] at h
    exact h.congr_deriv (by dsimp [P]; ring)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₀.le hW hWD
    (hP.intervalIntegrable_of_Icc hr₀.le)
  rw [hW0,sub_zero,intervalIntegral.integral_const_mul] at hInt
  have hScaleInt := intervalIntegral.integral_comp_mul_right (fun s => P (p,s)) hr₀.ne'
    (a := (0 : ℝ)) (b := 1)
  rw [zero_mul,one_mul,smul_eq_mul] at hScaleInt
  have hQeq : (∫ s in (0 : ℝ)..1, P (p,s*r)) = r^4 * Q (p,r) := by
    change (∫ s in (0 : ℝ)..1, (s*r)^4 * N (p,s*r)) = _
    simp only [mul_pow]
    simp_rw [show ∀ s : ℝ, s^4*r^4 * N (p,s*r) = r^4*(s^4 * N (p,s*r)) by
      intro s
      ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hQeq] at hScaleInt
  have hPint : (∫ s in (0 : ℝ)..r, P (p,s)) = r^5 * Q (p,r) := by
    calc
      _ = r * (r⁻¹ * ∫ s in (0 : ℝ)..r, P (p,s)) := by
        rw [← mul_assoc,mul_inv_cancel₀ hr₀.ne',one_mul]
      _ = r^5 * Q (p,r) := by rw [← hScaleInt]; ring
  rw [← hInt,hPint]
  ring

end QG.Scalar.Laboratory
