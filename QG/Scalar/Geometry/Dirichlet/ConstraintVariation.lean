import QG.Scalar.Geometry.Dirichlet.MixedBracket

/-! Compactly tested linearized ADM residuals from the canonical first variation. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology ContDiff
namespace QG.Geometry.Hamiltonian
open ScalarModel SpatialSimilarity QG.Scalar.Geometry

set_option maxHeartbeats 900000

private theorem compact_derivative_integrable {F : ℝ × Space3 → ℝ} {K : Set Space3}
    (hK : IsCompact K) (hF : ∀ x, ContDiffAt ℝ 1 F (0,x))
    (h0 : ∀ t x, x ∉ K → F (t,x) = 0) {d : Function3}
    (hD : ∀ x, HasDerivAt (fun t => F (t,x)) (d x) 0) : Integrable d := by
  have he (x : Space3) : fderiv ℝ F (0,x) (1,0) = d x := by
    have hline : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    exact (((hF x).differentiableAt_one.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline rfl).unique (hD x)
  have hc : Continuous d := by
    rw [← show (fun x => fderiv ℝ F (0,x) (1,0)) = d from funext he]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hd := ((hF x).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (hd.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl).clm_apply
      continuousAt_const
  have hs : HasCompactSupport d := HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
    by_contra hxt
    exact hx ((hD x).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t => h0 t x hxt)))
  exact hc.integrable_of_hasCompactSupport hs

private theorem partialD_local_zero {f : Function3} {x : Space3} (h : f =ᶠ[𝓝 x] 0)
    (i : Axis) : partialD f i =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have he : partialD f i y = partialD 0 i y := by
    simp only [partialD, hy.fderiv_eq (𝕜 := ℝ)]
  rwa [partialD_zero] at he

private theorem lapse_test_local {c : Constants} {z w : Fields} {p q : Potentials}
    {m : Function3} {x : Space3} (hm : m =ᶠ[𝓝 x] 0) :
    difference c z w p q m 0 x = 0 ∧ ∀ i,
      boundary c z w p q m 0 i x - c.gamma⁻¹ *
        (admVector (z.metric c p) i x - admVector (w.metric c q) i x) = 0 := by
  have hm0 : m x = 0 := hm.eq_of_nhds
  have hd (i : Axis) : partialD m i =ᶠ[𝓝 x] 0 := partialD_local_zero hm i
  have hD (i : Axis) : partialD m i x = 0 := (hd i).eq_of_nhds
  have hDD (i j : Axis) : partialD (partialD m i) j x = 0 :=
    (partialD_local_zero (hd i) j).eq_of_nhds
  have hU (i : Axis) : scalarFlow (w.metric c q) w m 0 i =ᶠ[𝓝 x] 0 := by
    filter_upwards [hm] with y hy
    have hy' : m y = 0 := hy
    simp [scalarFlow, hy']
  have hU0 (i : Axis) : scalarFlow (w.metric c q) w m 0 i x = 0 := (hU i).eq_of_nhds
  have hDU (i : Axis) : partialD (scalarFlow (w.metric c q) w m 0 i) i x = 0 :=
    (partialD_local_zero (hU i) i).eq_of_nhds
  have hLie (g : Metric3) : metricLie g 0 x = 0 := by
    ext i j
    simp [metricLie, lieMetric]
  have hMom (P : Metric3) : momentumLie P 0 x = 0 := by
    ext i j
    simp [momentumLie]
  constructor
  · simp [difference, CurvatureChange.difference, CurvatureChange.hessian, covHess,
      scalarTerm, advection, divergence, dot3, hm0, hD, hDD, hU0, hDU, hLie, hMom]
  · intro i
    simp only [boundary, shiftBoundary, transport, shiftFlux, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_self, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hU0, CurvatureChange.boundary, CurvatureChange.weightedFlux,
      CurvatureChange.gradientFlux, hm0, hD, mul_zero, zero_add, zero_sub]
    ring

/-- On Lebesgue space, the compactly tested scalar residual has the
Hamiltonian first variation, with the ADM surface contribution cancelled. -/
theorem compact_lapse_first_variation_data {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t))
    (hh : MatSmooth 3 ((z 0).metric c (p 0))) (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi) {m : Function3}
    (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m) :
    Integrable (fun x => pairing (generator c (z 0) (p 0) m 0 x) (direction c z p x)) ∧
    HasDerivAt (fun t => ∫ x, m x * (scalarResidual c (z t) (p t) x - scalarResidual c (z 0) (p 0) x))
      (∫ x, pairing (generator c (z 0) (p 0) m 0 x) (direction c z p x)) 0 := by
  let G := fun a : ℝ × Space3 => difference c (z a.1) (z 0) (p a.1) (p 0) m 0 a.2
  let A := fun t => admVector ((z t).metric c (p t)) - admVector ((z 0).metric c (p 0))
  let B := fun t => boundary c (z t) (z 0) (p t) (p 0) m 0 - c.gamma⁻¹ • A t
  have hV : Current (0 : Vector3) := fun i => by
    change ContDiff ℝ 1 (fun _ : Space3 => (0 : ℝ))
    exact contDiff_const
  have hV₂ (i : Axis) : ContDiff ℝ 2 ((0 : Vector3) i) := by
    change ContDiff ℝ 2 (fun _ : Space3 => (0 : ℝ))
    exact contDiff_const
  have hm₂ : ContDiff ℝ 2 m := hm.of_le (by decide)
  have hG0 (t : ℝ) (x : Space3) (hx : x ∉ tsupport m) : G (t,x) = 0 :=
    (lapse_test_local (z := z t) (w := z 0) (p := p t) (q := p 0) (c := c)
      (notMem_tsupport_iff_eventuallyEq.mp hx)).1
  have hSm (t : ℝ) (ht : RegularState c (z t) (p t)) (x : Space3) : ContDiffAt ℝ 1 G (t,x) :=
    lapseDifference_smooth (z := z) (u := (t,x)) F H hh hP hφ hm (ht.metric.pos x)
  have hD (x : Space3) : HasDerivAt (fun t => G (t,x))
      (pairing (generator c (z 0) (p 0) m 0 x) (direction c z p x)) 0 :=
    difference_deriv (F.curve_at (V := 0) hV₂ (H.metric.pos x)) m H
  have hI := integral_joint_derivative hmK (hR.mono hSm) hG0 hD
  refine ⟨compact_derivative_integrable hmK (hSm 0 hR.self_of_nhds) hG0 hD,
    hI.congr_of_eventuallyEq (hR.mono fun t ht => ?_)⟩
  have hBC : Current (B t) := (boundary_smooth ht H hm₂ hV).sub
    ((ht.metric.adm.1.sub H.metric.adm.1).scale c.gamma⁻¹)
  have hB (i : Axis) : HasCompactSupport (B t i) :=
    HasCompactSupport.of_support_subset_isCompact hmK fun x hx => by
      by_contra hxt
      exact hx ((lapse_test_local (z := z t) (w := z 0) (p := p t) (q := p 0) (c := c)
        (notMem_tsupport_iff_eventuallyEq.mp hxt)).2 i)
  have hBI := compact_current_integral hBC hB
  have hGK : HasCompactSupport (fun x => G (t,x)) :=
    HasCompactSupport.of_support_subset_isCompact hmK fun x hx => by
      by_contra hxt
      exact hx (hG0 t x hxt)
  have hGI : Integrable (fun x => G (t,x)) :=
    (continuous_iff_continuousAt.mpr fun x => (hSm t ht x).continuousAt.comp_of_eq
      (continuous_const.prodMk continuous_id).continuousAt rfl).integrable_of_hasCompactSupport hGK
  have he (x : Space3) : m x * (scalarResidual c (z t) (p t) x - scalarResidual c (z 0) (p 0) x) =
      G (t,x) + divergence (B t) x := by
    have hd := density_sub ht H hm₂ hV x
    rw [lapseDensity_eq, lapseDensity_eq] at hd
    have hc := boundary_smooth ht H hm₂ hV
    have ha := (ht.metric.adm.1.sub H.metric.adm.1).scale c.gamma⁻¹
    simp only [B, A, hc.div_sub ha, div_scale, ht.metric.adm.1.div_sub H.metric.adm.1,
      ht.metric.adm.2, H.metric.adm.2]
    change _ = difference c (z t) (z 0) (p t) (p 0) m 0 x + _
    simp only [div_eq_mul_inv] at hd ⊢
    linear_combination hd
  refine (integral_congr_ae (.of_forall he)).trans ?_
  rw [integral_add hGI hBI.1, hBI.2, add_zero]

private theorem shiftDifference_eq {c : Constants} {z w : Fields} {p q : Potentials}
    (V : Vector3) (x : Space3) :
    difference c z w p q 0 V x =
      dot3 (metricLie (z.metric c p) V x) (z.momentum c p x - w.momentum c q x) -
        dot3 (momentumLie (w.momentum c q) V x) (z.metric c p x - w.metric c q x) +
        (scalarTerm V (fun i y => V i y * w.pi y) z x -
          scalarTerm V (fun i y => V i y * w.pi y) w x) := by
  have hs : scalarFlow (w.metric c q) w 0 V = fun i y => V i y * w.pi y := by
    funext i y
    simp [scalarFlow]
  simp [difference, hs, CurvatureChange.difference, CurvatureChange.hessian, covHess, dot3]

private theorem shiftDifference_smooth {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hP : MatSmooth 2 ((z 0).momentum c (p 0))) (hπ : ContDiff ℝ 2 (z 0).pi)
    {V : Vector3} (hV : ∀ i, ContDiff ℝ 2 (V i)) :
    ContDiff ℝ 1 (fun a : ℝ × Space3 => difference c (z a.1) (z 0) (p a.1) (p 0) 0 V a.2) := by
  let w := z 0
  let U : Vector3 := fun i y => V i y * w.pi y
  have hU (i : Axis) : ContDiff ℝ 2 (U i) := (hV i).mul hπ
  have hD : ContDiff ℝ 1 (divergence U) := ContDiff.sum fun i _ => partialD_smooth (hU i) i
  have hA {y : ℝ → Fields} (q : ℝ → Potentials) (G : HamiltonianFamily c y q) :
      ContDiff ℝ 1 (fun a : ℝ × Space3 => scalarTerm V U (y a.1) a.2) := by
    simp only [scalarTerm, advection]
    refine (ContDiff.sum fun i _ => ?_).sub ((ContDiff.sum fun i _ => ?_).add ?_)
    · exact (((hV i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp contDiff_snd).mul
        (G.scalarMomentum.mul (G.scalar_gradient i))
    · exact (((hU i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp contDiff_snd).mul
        (G.scalar_gradient i)
    · exact (hD.comp contDiff_snd).mul (G.scalar.of_le (by decide))
  have hL (i j : Axis) : ContDiff ℝ 1 (fun x => momentumLie (w.momentum c (p 0)) V x i j) := by
    simp only [momentumLie, Matrix.of_apply, entryD]
    have hV₁ (i : Axis) := (hV i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    exact ContDiff.sum fun k _ =>
      ((((hV₁ k).mul (partialD_smooth (hP i j) k)).add
        ((partialD_smooth (hV k) k).mul (H.momentum i j))).sub
        ((H.momentum k j).mul (partialD_smooth (hV i) k))).sub
        ((H.momentum i k).mul (partialD_smooth (hV j) k))
  have F₀ : HamiltonianFamily c (fun _ => w) (fun _ => p 0) :=
    ⟨fun i j => (H.metric.smooth i j).comp contDiff_snd,
      fun i j => (H.momentum i j).comp contDiff_snd, H.scalar.comp contDiff_snd,
      H.pi.comp contDiff_snd⟩
  simp_rw [shiftDifference_eq]
  refine ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_).sub
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)).add ((hA p F).sub (hA (fun _ => p 0) F₀))
  · exact (F.metric_lie_smooth hV i j).mul ((F.momentum i j).sub ((H.momentum i j).comp contDiff_snd))
  · exact ((hL i j).comp contDiff_snd).mul
      (((F.metric i j).of_le (by decide)).sub
        (((H.metric.smooth i j).of_le (by decide)).comp contDiff_snd))

private theorem shift_test_local {c : Constants} {z w : Fields} {p q : Potentials}
    {V : Vector3} {x : Space3} (hV : ∀ i, V i =ᶠ[𝓝 x] 0) :
    difference c z w p q 0 V x = 0 := by
  have hv (i : Axis) : V i x = 0 := (hV i).eq_of_nhds
  have hD (i j : Axis) : partialD (V i) j x = 0 := (partialD_local_zero (hV i) j).eq_of_nhds
  have hU (i : Axis) : (fun y => V i y * w.pi y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hV i] with y hy
    have he : V i y = 0 := hy
    simp [he]
  have hDU (i : Axis) : partialD (fun y => V i y * w.pi y) i x = 0 :=
    (partialD_local_zero (hU i) i).eq_of_nhds
  rw [shiftDifference_eq]
  simp [metricLie, lieMetric, momentumLie, dot3, scalarTerm, advection, divergence, hv, hD, hDU]

/-- On Lebesgue space, the compactly tested momentum residual has the
Hamiltonian first variation, with the flux removed by compact support. -/
theorem compact_shift_residual_first_variation_data {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t))
    (hP : MatSmooth 2 ((z 0).momentum c (p 0))) (hπ : ContDiff ℝ 2 (z 0).pi)
    {V : Vector3} (hV : ∀ i, ContDiff ℝ 2 (V i)) (hVK : ∀ i, HasCompactSupport (V i)) :
    Integrable (fun x => pairing (generator c (z 0) (p 0) 0 V x) (direction c z p x)) ∧
    HasDerivAt (fun t => ∫ x, shiftDensity c (z t) (p t) V x - shiftDensity c (z 0) (p 0) V x)
      (∫ x, pairing (generator c (z 0) (p 0) 0 V x) (direction c z p x)) 0 := by
  let w := z 0
  let G := fun a : ℝ × Space3 => difference c (z a.1) w (p a.1) (p 0) 0 V a.2
  let K := ⋃ i, tsupport (V i)
  let U : Vector3 := fun i y => V i y * w.pi y
  let B := fun t => shiftBoundary ((z t).metric c (p t)) (w.metric c (p 0))
      ((z t).momentum c (p t)) (w.momentum c (p 0)) V +
    (transport U (z t).phi - transport U w.phi)
  have hK : IsCompact K := isCompact_iUnion fun i => hVK i
  have hV₁ : Current V := fun i => (hV i).of_le (by decide)
  have hU : Current U := fun i => (hV₁ i).mul H.pi
  have hlocal (x : Space3) (hx : x ∉ K) (i : Axis) : V i =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩))
  have hG0 (t : ℝ) (x : Space3) (hx : x ∉ K) : G (t,x) = 0 :=
    shift_test_local (hlocal x hx)
  have hS : ContDiff ℝ 1 G := shiftDifference_smooth F H hP hπ hV
  have hD (x : Space3) : HasDerivAt (fun t => G (t,x))
      (pairing (generator c w (p 0) 0 V x) (direction c z p x)) 0 :=
    difference_deriv (F.curve_at hV (H.metric.pos x)) 0 H
  have hI := integral_joint_derivative hK (.of_forall fun _ _ => hS.contDiffAt) hG0 hD
  refine ⟨compact_derivative_integrable hK (fun _ => hS.contDiffAt) hG0 hD,
    hI.congr_of_eventuallyEq (hR.mono fun t ht => ?_)⟩
  have htφ : ContDiff ℝ 1 (z t).phi := ht.scalar.of_le (by decide)
  have hwφ : ContDiff ℝ 1 w.phi := H.scalar.of_le (by decide)
  have hc : Current (shiftBoundary ((z t).metric c (p t)) (w.metric c (p 0))
      ((z t).momentum c (p t)) (w.momentum c (p 0)) V) := shiftBoundary_smooth ht H hV₁
  have hT := transport_smooth hU htφ
  have hw := transport_smooth hU hwφ
  have hBC : Current (B t) := hc.add (hT.sub hw)
  have hB (i : Axis) : HasCompactSupport (B t i) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
      by_contra hxK
      apply hx
      have hz (j : Axis) : V j x = 0 := (hlocal x hxK j).eq_of_nhds
      simp [B, shiftBoundary, transport, shiftFlux, U, hz]
  have hBI := compact_current_integral hBC hB
  have hGK : HasCompactSupport (fun x => G (t,x)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
      by_contra hxK
      exact hx (hG0 t x hxK)
  have hGI : Integrable (fun x => G (t,x)) :=
    (hS.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hGK
  have he (x : Space3) : shiftDensity c (z t) (p t) V x - shiftDensity c w (p 0) V x =
      G (t,x) + divergence (B t) x := by
    have h := shift_sub ht H hV₁ x
    change _ = difference c (z t) w (p t) (p 0) 0 V x + divergence (B t) x
    rw [shiftDifference_eq]
    unfold B
    rw [hc.div_add (hT.sub hw), hT.div_sub hw, transport_div U hU htφ, transport_div U hU hwφ]
    simp only [scalarTerm, U]
    linear_combination h
  refine (integral_congr_ae (.of_forall he)).trans ?_
  rw [integral_add hGI hBI.1, hBI.2, add_zero]

theorem compact_lapse_first_variation {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t))
    (hh : MatSmooth 3 ((z 0).metric c (p 0))) (hP : MatSmooth 2 ((z 0).momentum c (p 0)))
    (hφ : ContDiff ℝ 3 (z 0).phi) {m : Function3}
    (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m) :
    HasDerivAt (fun t => ∫ x, m x * (scalarResidual c (z t) (p t) x - scalarResidual c (z 0) (p 0) x))
      (∫ x, pairing (generator c (z 0) (p 0) m 0 x) (direction c z p x)) 0 :=
  (compact_lapse_first_variation_data F H hR hh hP hφ hm hmK).2

theorem compact_shift_residual_first_variation {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
    (F : HamiltonianFamily c z p) (H : RegularState c (z 0) (p 0))
    (hR : ∀ᶠ t in 𝓝 0, RegularState c (z t) (p t))
    (hP : MatSmooth 2 ((z 0).momentum c (p 0))) (hπ : ContDiff ℝ 2 (z 0).pi)
    {V : Vector3} (hV : ∀ i, ContDiff ℝ 2 (V i)) (hVK : ∀ i, HasCompactSupport (V i)) :
    HasDerivAt (fun t => ∫ x, shiftDensity c (z t) (p t) V x - shiftDensity c (z 0) (p 0) V x)
      (∫ x, pairing (generator c (z 0) (p 0) 0 V x) (direction c z p x)) 0 :=
  (compact_shift_residual_first_variation_data F H hR hP hπ hV hVK).2

end QG.Geometry.Hamiltonian
