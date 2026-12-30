import QG.Scalar.Geometry.Dirichlet.HamiltonianJet
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints
import QG.Scalar.Geometry.Dirichlet.FirstVariationIntegral
import QG.Scalar.Geometry.Dirichlet.FirstVariationFinite
import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Geometry.Hamiltonian.FirstDensity
import QG.Geometry.Hamiltonian.GaugePairing
import QG.Geometry.Hamiltonian.CompactVariation

/-! The local generator gives the first variation of the actual action
under compact potential changes at fixed free data and multipliers. -/

noncomputable section
open Filter Set MeasureTheory Matrix
open scoped Topology ContDiff
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1100000

def potentialVariation (v : Potentials) : Aux := ((v.u,v.Y),0,0)

private theorem potentialVariation_valid {v : Potentials} (hv : CompactPotential v) :
    QG.ScalarModel.variation (potentialVariation v) := by
  intro f hf
  simp only [auxFields, potentialVariation, List.mem_append, List.mem_cons, List.not_mem_nil,
    List.mem_ofFn', Set.mem_range, Pi.zero_apply, or_false] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact hv.1
  · exact CompactPotential.zero.1
  · exact hv.2 i
  · exact CompactPotential.zero.1

private theorem multipliers_potentialVariation (a : Aux) (v : Potentials) (t : ℝ) :
    Energy.multipliers (a + t • potentialVariation v) = Energy.multipliers a := by
  simp [Energy.multipliers, potentialVariation]

private theorem potentialVariation_smooth {v : Potentials}
    (hu : ∀ n : ℕ, ContDiff ℝ n v.u) (hY : ∀ i : Axis, ∀ n : ℕ, ContDiff ℝ n (v.Y i)) :
    ∀ f ∈ auxFields (potentialVariation v), ∀ n : ℕ, ContDiff ℝ n f := by
  intro f hf
  simp only [auxFields, potentialVariation, List.mem_append, List.mem_cons, List.not_mem_nil,
    List.mem_ofFn', Set.mem_range, Pi.zero_apply, or_false] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact hu
  · exact fun _ => contDiff_const
  · exact hY i
  · exact fun _ => contDiff_const

theorem position_smooth_order {y : Amp} (hy : SmoothEnergy y) (i : Component) (n : ℕ) :
    ContDiff ℝ n (position y i) := by
  have h := position_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => y)
    (fun _ _ => hy) (fun _ => contDiff_const.contDiffOn) i
  rw [Set.univ_prod_univ, contDiffOn_univ] at h
  have hx : ContDiff ℝ ∞ (fun x : Space3 => ((0 : ℝ), x)) := contDiff_const.prodMk contDiff_id
  exact (h.comp hx).of_le (by simp)

theorem velocity_smooth_order {y : Amp} (hy : SmoothEnergy y) (i : Component) (n : ℕ) :
    ContDiff ℝ n (velocity y i) := by
  have h := velocity_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => y)
    (fun _ _ => hy) (fun _ => contDiff_const.contDiffOn) i
  rw [Set.univ_prod_univ, contDiffOn_univ] at h
  have hx : ContDiff ℝ ∞ (fun x : Space3 => ((0 : ℝ), x)) := contDiff_const.prodMk contDiff_id
  exact (h.comp hx).of_le (by simp)

theorem component_smooth {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) (n : ℕ) :
    MatSmooth n ((Energy.data y).metric c (Energy.potentials a)) ∧
      MatSmooth n ((Energy.data y).momentum c (Energy.potentials a)) := by
  have hu := (ha.regular a.1.1 (auxiliarySlot_mem a (false,none))).1 n
  have hY (i j : Axis) := partialD_smooth (m := n)
    ((ha.regular (a.1.2 i) (auxiliarySlot_mem a (false,some i))).1 (n+1)) j
  constructor
  · intro i j
    exact (((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul (position_smooth_order hs (tt i j) n)))
  · intro i j
    exact ((((velocity_smooth_order hs (tt i j) n).div_const c.kappa).add
      (hY j i)).add (hY i j)).sub
      (contDiff_const.mul (ContDiff.sum fun k _ => hY k k))

private theorem potentialFamily {c : Constants} {y : Amp} {a : Aux} {v : Potentials}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a)
    (hu : ∀ n : ℕ, ContDiff ℝ n v.u) (hv : ∀ i : Axis, ∀ n : ℕ, ContDiff ℝ n (v.Y i)) :
    HamiltonianFamily c (fun _ => Energy.data y) (fun t => Energy.potentials (a+t • potentialVariation v)) := by
  let b := potentialVariation v
  let z := Energy.data y
  have hb := potentialVariation_smooth hu hv
  have hr := Energy.regularPoint_of_stationary ha hs
  have hmetric (t : ℝ) (x : Space3) := congrArg DensityValues.metric
    (densityValues_affine c z a b t x)
  have hmomentum (t : ℝ) (x : Space3) := congrArg DensityRates.momentum
    (densityRates_affine c z a b t x
      (fun f hf => ((ha.regular f hf).1 1).differentiable one_ne_zero x)
      (fun f hf => (hb f hf 1).differentiable one_ne_zero x)
      (fun i j => (hr.metric i j).differentiable (by norm_num) x))
  constructor
  · intro i j
    have he (u : ℝ × Space3) : z.metric c (Energy.potentials (a+u.1 • b)) u.2 i j =
        z.metric c (Energy.potentials a) u.2 i j + u.1 * (v.u u.2 * kr i j) :=
      congrArg (fun M : Mat3 => M i j) (hmetric u.1 u.2)
    rw [show (fun u : ℝ × Space3 => z.metric c (Energy.potentials (a+u.1 • b)) u.2 i j) =
      _ from funext he]
    exact ((hr.metric i j).comp contDiff_snd).add
      (contDiff_fst.mul (((hu 2).comp contDiff_snd).mul contDiff_const))
  · intro i j
    have he (u : ℝ × Space3) : z.momentum c (Energy.potentials (a+u.1 • b)) u.2 i j =
        z.momentum c (Energy.potentials a) u.2 i j + u.1 * longitudinal v.Y i j u.2 :=
      congrArg (fun M : Mat3 => M i j) (hmomentum u.1 u.2)
    rw [show (fun u : ℝ × Space3 => z.momentum c (Energy.potentials (a+u.1 • b)) u.2 i j) =
      _ from funext he]
    have hY (k l : Axis) := partialD_smooth (m := 1) (hv k 2) l
    have hL : ContDiff ℝ 1 (fun x => longitudinal v.Y i j x) :=
      ((hY j i).add (hY i j)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hY k k))
    exact ((hr.momentum i j).comp contDiff_snd).add (contDiff_fst.mul (hL.comp contDiff_snd))
  · exact (Energy.position_smooth hs sc).comp contDiff_snd
  · exact (Energy.velocity_smooth hs sc).comp contDiff_snd

theorem potential_direction {c : Constants} {y : Amp} {a : Aux} {v : Potentials}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a)
    (hu : ∀ n : ℕ, ContDiff ℝ n v.u) (hY : ∀ i : Axis, ∀ n : ℕ, ContDiff ℝ n (v.Y i))
    (x : Space3) :
    direction c (fun _ => Energy.data y) (fun t => Energy.potentials (a + t • potentialVariation v)) x =
      ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩ := by
  let b := potentialVariation v
  let z := Energy.data y
  have hr := Energy.regularPoint_of_stationary ha hs
  have hb := potentialVariation_smooth hu hY
  have hmetric (t : ℝ) := congrArg DensityValues.metric (densityValues_affine c z a b t x)
  have hmomentum (t : ℝ) := congrArg DensityRates.momentum
    (densityRates_affine c z a b t x
      (fun f hf => ((ha.regular f hf).1 1).differentiable one_ne_zero x)
      (fun f hf => (hb f hf 1).differentiable one_ne_zero x)
      (fun i j => (hr.metric i j).differentiable (by norm_num) x))
  have hm (i j : Axis) :
      (fun t : ℝ => z.metric c (Energy.potentials (a+t • b)) x i j) =
        (fun t : ℝ => z.metric c (Energy.potentials a) x i j + t * (v.u x * kr i j)) :=
    funext fun t => congrArg (fun M : Mat3 => M i j) (hmetric t)
  have hP (i j : Axis) :
      (fun t : ℝ => z.momentum c (Energy.potentials (a+t • b)) x i j) =
        (fun t : ℝ => z.momentum c (Energy.potentials a) x i j + t * longitudinal v.Y i j x) :=
    funext fun t => congrArg (fun M : Mat3 => M i j) (hmomentum t)
  unfold direction
  congr 1
  · ext i j
    change deriv (fun t => z.metric c (Energy.potentials (a+t • b)) x i j) 0 =
      v.u x * kr i j
    rw [hm]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
  · ext i j
    change deriv (fun t => z.momentum c (Energy.potentials (a+t • b)) x i j) 0 =
      longitudinal v.Y i j x
    rw [hP]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
  · exact deriv_const _ _
  · exact deriv_const _ _

theorem difference_eq_zero_of_fixedMatter {z w : Fields} {c : Constants} {p q : Potentials}
    {N : Function3} {V : Vector3} {x : Space3}
    (hφ : z.phi = w.phi) (hπ : z.pi = w.pi)
    (h : z.metric c p =ᶠ[𝓝 x] w.metric c q)
    (hP : z.momentum c p x = w.momentum c q x) (hp : 0 < (w.metric c q x).det) (i : Axis) :
    difference c z w p q N V x = 0 ∧ boundary c z w p q N V i x = 0 := by
  let g := w.metric c q
  let m := z.metric c p
  have hD {f : Mat3 → ℝ} (j : Axis) :
      partialD (fun y => f (m y)) j x = partialD (fun y => f (g y)) j x := by
    have he : (fun y => f (m y)) =ᶠ[𝓝 x] fun y => f (g y) :=
      h.mono fun _ h => congrArg f h
    simp only [partialD, he.fderiv_eq (𝕜 := ℝ)]
  have hh : m x = g x := h.eq_of_nhds
  have hΓ : gamma3 m x = gamma3 g x := by
    funext a b c
    simp only [gamma3, hh, fun i j k => hD (f := fun A => A i j) k]
  have hAdm : admVector m i x = admVector g i x := by
    simp only [admVector, fun i j k => hD (f := fun A => A i j) k,
      hD (f := fun A => ∑ j, A j j)]
  have hh' : z.metric c p x = w.metric c q x := hh
  have hK : z.kinetic c p x = w.kinetic c q x := by
    simp only [Fields.kinetic, hh', hP, hφ, hπ]
  have hC (a b c : Axis) : CurvatureChange.connection m g x a b c = 0 := by
    simp only [CurvatureChange.connection, hΓ, sub_self]
  have hd : densInv m x = densInv g x := by simp only [densInv, hh]
  have hRatio : CurvatureChange.ratio m g x = 1 := by
    have hne : Real.sqrt (g x).det ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    simp [CurvatureChange.ratio, hh, hne]
  have hT : CurvatureChange.lapseTensor m g x = 0 := by
    simp only [CurvatureChange.lapseTensor, hd, hRatio, sub_self, zero_smul, add_zero]
  have htrace (k : Axis) : CurvatureChange.traceTerm m g k x = 0 := by
    simp only [CurvatureChange.traceTerm, hC, Finset.sum_const_zero, mul_zero]
  have hzero : CurvatureChange.difference m g N x = 0 := by
    simp only [CurvatureChange.difference, shiftCurv, hd, sub_self, hΓ, connBulk, hT, htrace,
      dot3, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hB : CurvatureChange.boundary m g N i x = 0 := by
    simp only [CurvatureChange.boundary, CurvatureChange.weightedFlux, CurvatureChange.flux,
      connFlux, hC, CurvatureChange.gradientFlux, hT, hAdm, Pi.add_apply, Pi.sub_apply,
      Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, sub_self, add_zero]
  have hz : CurvatureChange.difference (z.metric c p) (w.metric c q) N x = 0 := hzero
  have hBb : CurvatureChange.boundary (z.metric c p) (w.metric c q) N i x = 0 := hB
  constructor
  · simp [difference, hK, hP, hh', hz, dot3, scalarTerm, advection, hφ, hπ]
  · simp [boundary, shiftBoundary, shiftFlux, transport, momentumVector, hh', hP, hBb, hφ]

theorem firstBoundary_eq_of_local {z w : Fields} {c : Constants} {p q m : Potentials}
    {x : Space3} {i : Axis}
    (h : z.metric c p =ᶠ[𝓝 x] w.metric c q)
    (hP : z.momentum c p x = w.momentum c q x) :
    firstBoundary c z p m i x = firstBoundary c w q m i x := by
  have hD (f : Mat3 → ℝ) (j : Axis) :
      partialD (fun y => f (z.metric c p y)) j x = partialD (fun y => f (w.metric c q y)) j x := by
    have he : (fun y => f (z.metric c p y)) =ᶠ[𝓝 x] fun y => f (w.metric c q y) :=
      h.mono fun _ h => congrArg f h
    simp only [partialD, he.fderiv_eq (𝕜 := ℝ)]
  have hΓ : gamma3 (z.metric c p) x = gamma3 (w.metric c q) x := by
    funext a b c
    simp only [gamma3, h.eq_of_nhds, fun i j k => hD (fun A => A i j) k]
  simp only [firstBoundary, Pi.add_apply, Pi.smul_apply, excessFlux, connectionFlux, transport,
    admVector, densInv, shiftFlux, momentumVector, hP, h.eq_of_nhds, hΓ,
    fun i j k => hD (fun A => A i j) k, hD (fun A => ∑ j, A j j)]

private def timeInclusion : ℝ →L[ℝ] (ℝ × Space3) :=
  (ContinuousLinearMap.id ℝ ℝ).prod 0

theorem integral_joint_derivative {F : ℝ × Space3 → ℝ} {K : Set Space3}
    (hK : IsCompact K) (h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ 1 F (t,x))
    (h0 : ∀ t x, x ∉ K → F (t,x) = 0) {f : Function3}
    (hD : ∀ x, HasDerivAt (fun t => F (t,x)) (f x) 0) :
    HasDerivAt (fun t => ∫ x, F (t,x)) (∫ x, f x) 0 := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  let U := Metric.closedBall (0 : ℝ) (r/2)
  have hU : IsCompact U := isCompact_closedBall _ _
  have hU₀ : (0 : ℝ) ∈ interior U :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (half_pos hr))
  have hc {t : ℝ} (ht : t ∈ U) (x : Space3) : ContDiffAt ℝ 1 F (t,x) :=
    hr' ((Metric.mem_closedBall.mp ht).trans_lt (half_lt_self hr)) x
  let D := fun t x => (fderiv ℝ F (t,x)).comp timeInclusion
  have hF : ContinuousOn F (U ×ˢ K) := fun u hu => (hc hu.1 u.2).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun u : ℝ × Space3 => D u.1 u.2) (U ×ˢ K) := by
    intro u hu
    exact (((hc hu.1 u.2).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_comp
      continuousAt_const).continuousWithinAt
  have hi (x : Space3) (t : ℝ) :
      HasFDerivAt (fun t => (t,x)) timeInclusion t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hder (x : Space3) (_ : x ∈ K) (t : ℝ) (ht : t ∈ U) :
      HasFDerivAt (fun t => F (t,x)) (D t x) t :=
    ((hc ht x).differentiableAt_one.hasFDerivAt).comp t (hi x t)
  have H := (compactParam_integral_hasFDerivAt hU hK hU₀ hF hd hder).hasDerivAt
  rw [ContinuousLinearMap.integral_apply
    (compactParam_integrable hK hd (interior_subset hU₀))] at H
  have he (x : Space3) : D 0 x 1 = f x :=
    (((hc (interior_subset hU₀) x).differentiableAt_one.hasFDerivAt.comp 0 (hi x 0)).hasDerivAt).unique (hD x)
  simp_rw [he] at H
  have hf (x : Space3) (hx : x ∉ K) : f x = 0 :=
    (hD x).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun t => h0 t x hx))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf] at H
  exact H.congr_of_eventuallyEq (.of_forall fun t =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (h0 t)).symm)

/-- At a zero-source Dirichlet stationary state, the local Hamiltonian
generator has zero integrated pairing with compact potential directions. -/
theorem stationary_potential_pair {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) {v : Potentials}
    (hv : CompactPotential v) :
    let z := Energy.data y
    let p := fun t : ℝ => Energy.potentials (a + t • potentialVariation v)
    let X := generator c z (Energy.potentials a) (1+a.2.1) a.2.2
    (∫ x, pairing (X x) (direction c (fun _ => z) p x)) = 0 := by
  intro z p X
  let b := potentialVariation v
  let K := auxiliarySupport b ∪ auxiliarySupport 0
  let F := fun w : ℝ × Space3 => difference c z z (p w.1) (p 0) (1 + a.2.1) a.2.2 w.2
  let J := fun t => firstBoundary c z (p t) (Energy.multipliers a) -
      firstBoundary c z (p 0) (Energy.multipliers a) +
        boundary c z z (p t) (p 0) (1 + a.2.1) a.2.2
  have hp0 : p 0 = Energy.potentials a := by simp [p]
  have hb := potentialVariation_valid hv
  have hK : IsCompact K := (auxiliarySupport_compact hb).union (auxiliarySupport_compact compactVariation_zero)
  have hr := Energy.regularPoint_of_stationary ha hs
  have hHs : HamiltonianFamily c (fun _ => z) p := potentialFamily hs ha hv.1.2
    (fun i => (hv.2 i).2)
  have hsmooth (f : Function3) (hf : f ∈ auxFields a) := (ha.regular f hf).1
  have hn (n : ℕ) : ContDiff ℝ n a.2.1 := hsmooth _ (auxiliarySlot_mem a (true,none)) n
  have hV (k : Axis) (n : ℕ) : ContDiff ℝ n (a.2.2 k) :=
    hsmooth _ (auxiliarySlot_mem a (true,some k)) n
  have hN₂ : ContDiff ℝ 2 (1 + a.2.1) := contDiff_const.add (hn 2)
  have hN₃ : ContDiff ℝ 3 (1 + a.2.1) := contDiff_const.add (hn 3)
  have hm (t : ℝ) (ht : Energy.RegularPoint c y (a+t • b)) : RegularState c z (p t) :=
    ⟨regularMetric_of_posDef ht.metric ht.positive, ht.symmetric, ht.momentum,
      Energy.position_smooth hs sc, Energy.velocity_smooth hs sc⟩
  have hg : RegularState c z (p 0) := hm 0 (by simpa only [zero_smul, add_zero] using hr)
  have hline : Tendsto (fun t : ℝ => (t,(0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hReg : ∀ᶠ t : ℝ in 𝓝 0, RegularState c z (p t) := by
    filter_upwards [hline.eventually (Energy.plane_margins hr hb compactVariation_zero)] with t ht
    apply hm
    have he := Energy.regularPoint_of_stationary_two_variations ha hs hb compactVariation_zero t 0
    exact (by simpa only [zero_smul, add_zero] using he ht)
  have hLocal (t : ℝ) (x : Space3) (hx : x ∉ K) :
      z.metric c (p t) =ᶠ[𝓝 x] z.metric c (p 0) ∧ z.momentum c (p t) x = z.momentum c (p 0) x := by
    rw [hp0]
    have hu : v.u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun he =>
      hx (Or.inl (mem_iUnion.mpr ⟨(false,none), he⟩))
    have hM : z.metric c (p t) =ᶠ[𝓝 x] z.metric c (Energy.potentials a) := by
      filter_upwards [hu] with r hr
      simp only [p, potentialVariation, Fields.metric, Energy.potentials, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      simp only [hr, mul_zero, add_zero]
    have hp := (baseDensityCoords_eq_outside
      (c := c) (y := y) (a := a) (v := b) (w := 0) hx t 0).2
    refine ⟨hM, ?_⟩
    simpa only [zero_smul, add_zero, baseDensityRates, densityRates, p, b, z] using
      congrArg DensityRates.momentum hp
  have hF (t : ℝ) (x : Space3) (hx : x ∉ K) : F (t,x) = 0 := by
    obtain ⟨h₁,h₂⟩ := hLocal t x hx
    exact (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hg.metric.pos x) 0).1
  have hJ (t : ℝ) (i : Axis) : HasCompactSupport (J t i) := by
    refine HasCompactSupport.of_support_subset_isCompact hK (fun x hx => ?_)
    by_contra h
    obtain ⟨h₁,h₂⟩ := hLocal t x h
    apply hx
    change firstBoundary c z (p t) (Energy.multipliers a) i x -
      firstBoundary c z (p 0) (Energy.multipliers a) i x +
        boundary c z z (p t) (p 0) (1 + a.2.1) a.2.2 i x = 0
    rw [firstBoundary_eq_of_local h₁ h₂, (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hg.metric.pos x) i).2, sub_self, add_zero]
  have hSmooth : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ 1 F (t,x) := by
    filter_upwards [hReg] with t ht x
    refine HamiltonianFamily.potential_difference_smooth hHs ?_ ?_ hg hN₃ (fun i => hV i 2) (ht.metric.pos x)
    · rw [hp0]
      exact (component_smooth hs ha 3).1
    · rw [hp0]
      exact (component_smooth hs ha 2).2
  have hD (x : Space3) :
      HasDerivAt (fun t => F (t,x)) (pairing (X x) (direction c (fun _ => z) p x)) 0 := by
    have he := difference_deriv (hHs.curve_at (fun i => hV i 2) (hg.metric.pos x))
      (1+a.2.1) hg
    change HasDerivAt (fun t => F (t,x)) (pairing (X x) (direction c (fun _ => z) p x)) 0
    have hX : generator c z (p 0) (1 + a.2.1) a.2.2 x = X x := by
      rw [hp0]
    rwa [hX] at he
  have hI := integral_joint_derivative hK hSmooth hF hD
  have hE : ∀ᶠ t : ℝ in 𝓝 0,
      Energy.action c y 0 (a + t • b) - Energy.action c y 0 a = ∫ x, F (t,x) := by
    filter_upwards [hReg, hSmooth, hline.eventually
      (compact_zeroSource_plane_difference hr hs hsmooth ha.defined hb compactVariation_zero)]
      with t hRt hSt ht
    have hL : Current (J t) :=
      (((firstBoundary_current (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1)).sub
        (firstBoundary_current (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1))).add
        (boundary_smooth hRt hg hN₂ (fun i => hV i 1)))
    have hJ0 := compact_current_integral hL (hJ t)
    have hDe (x : Space3) :
        firstAuxDensity c y (a+t • b) x - firstAuxDensity c y a x =
          F (t,x) + divergence (J t) x := by
      rw [firstAuxDensity, firstAuxDensity, multipliers_potentialVariation]
      rw [← hp0]
      change firstDensity c z (p t) (Energy.multipliers a) x -
        firstDensity c z (p 0) (Energy.multipliers a) x = _
      rw [firstDensity_eq (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1),
        firstDensity_eq (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1)]
      have hSub := density_sub hRt hg hN₂ (fun i => hV i 1) x
      have hden (s : ℝ) : density c z (p s) (1 + a.2.1) a.2.2 x =
          z.hamiltonianDensity c (p s) (Energy.multipliers a) x :=
        density_eq c z (p s) (Energy.multipliers a) x
      rw [hden, hden] at hSub
      change _ = F (t,x) + _ at hSub
      dsimp only [J]
      rw [Current.div_add ((firstBoundary_current (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1)).sub
        (firstBoundary_current (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1))) (boundary_smooth hRt hg hN₂ (fun i => hV i 1)),
        Current.div_sub (firstBoundary_current (m := Energy.multipliers a) hRt (hn 1) (fun i => hV i 1))
          (firstBoundary_current (m := Energy.multipliers a) hg (hn 1) (fun i => hV i 1))]
      change _ = F (t,x) + _
      linear_combination hSub
    have hCont : Continuous (fun x => F (t,x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hSt x).continuousAt.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
    have hInt : Integrable (fun x => F (t,x)) :=
      hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
        (fun x hx => by contrapose! hx; exact Function.notMem_support.mpr (hF t x hx)))
    rw [show Energy.action c y 0 (a + t • b) - Energy.action c y 0 a =
      ∫ x in K, firstAuxDensity c y (a+t • b) x - firstAuxDensity c y a x from
        by simpa only [zero_smul, add_zero] using ht]
    simp_rw [hDe]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hF0 := hF t x hx
      have he (i : Axis) : J t i =ᶠ[𝓝 x] 0 := by
        refine mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) fun r hr => ?_
        obtain ⟨h₁,h₂⟩ := hLocal t r hr
        change firstBoundary c z (p t) (Energy.multipliers a) i r -
          firstBoundary c z (p 0) (Energy.multipliers a) i r +
            boundary c z z (p t) (p 0) (1+a.2.1) a.2.2 i r = 0
        rw [firstBoundary_eq_of_local h₁ h₂, (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hg.metric.pos r) i).2, sub_self, add_zero]
      have hd (i : Axis) : partialD (J t i) i x = 0 := by simp [partialD, (he i).fderiv_eq (𝕜 := ℝ)]
      simp only [hF0, divergence, hd, Finset.sum_const_zero, add_zero])]
    rw [integral_add hInt hJ0.1, hJ0.2, add_zero]
  exact hI.unique (((ha.critical b hb).sub_const _).congr_of_eventuallyEq (hE.mono fun _ h => h.symm))

theorem longitudinal_zero (x : Space3) : longitudinalAt (0 : Vector3) x = 0 := by
  ext i j
  simp [longitudinalAt, longitudinal, divergence, partialD_zero]

theorem potential_pairing_value (X : Direction) (v : Potentials) (x : Space3) :
    pairing X ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩ =
      dot3 X.metric (longitudinalAt v.Y x) - v.u x * X.momentum.trace := by
  rw [pairing, dot3_comm X.momentum, dot3_scale, dot3_comm (1 : Mat3), trace_pair]
  simp

/-- The flat trace of the local momentum rate is continuous. This follows
by differentiating the compact Hamiltonian difference in the pure trace
direction, locally in space and without imposing an integrability condition. -/
theorem momentum_trace_continuous {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    Continuous (fun x => (generator c (Energy.data y) (Energy.potentials a)
      (1+a.2.1) a.2.2 x).momentum.trace) := by
  let z := Energy.data y
  let v : Potentials := ⟨1,0⟩
  let p := fun t : ℝ => Energy.potentials (a + t • potentialVariation v)
  let X := generator c z (Energy.potentials a) (1+a.2.1) a.2.2
  let F := fun u : ℝ × Space3 => difference c z z (p u.1) (p 0) (1+a.2.1) a.2.2 u.2
  have hp : p 0 = Energy.potentials a := by simp [p]
  have HR := Energy.regularPoint_of_stationary ha hs
  have HG : RegularState c z (p 0) := by
    rw [hp]
    exact ⟨regularMetric_of_posDef HR.metric HR.positive, HR.symmetric, HR.momentum,
      Energy.position_smooth hs sc, Energy.velocity_smooth hs sc⟩
  have H : HamiltonianFamily c (fun _ => z) p :=
    potentialFamily hs ha (fun _ => contDiff_const) (fun _ _ => contDiff_const)
  have hN : ContDiff ℝ 3 (1 + a.2.1) := contDiff_const.add
    ((ha.regular a.2.1 (auxiliarySlot_mem a (true,none))).1 3)
  have hV (i : Axis) : ContDiff ℝ 2 (a.2.2 i) :=
    (ha.regular (a.2.2 i) (auxiliarySlot_mem a (true,some i))).1 2
  have hSmooth (x : Space3) : ContDiffAt ℝ 1 F (0,x) := by
    refine HamiltonianFamily.potential_difference_smooth H ?_ ?_ HG hN hV (HG.metric.pos x)
    · rw [hp]
      exact (component_smooth hs ha 3).1
    · rw [hp]
      exact (component_smooth hs ha 2).2
  have he (x : Space3) : fderiv ℝ F (0,x) (1,0) = -(X x).momentum.trace := by
    have hD : HasDerivAt (fun t : ℝ => F (t,x)) (-(X x).momentum.trace) 0 := by
      have h := difference_deriv (H.curve_at hV (HG.metric.pos x)) (1+a.2.1) HG
      change HasDerivAt (fun t => F (t,x))
        (pairing (generator c z (p 0) (1+a.2.1) a.2.2 x)
          (direction c (fun _ => z) p x)) 0 at h
      have hX : generator c z (p 0) (1+a.2.1) a.2.2 x = X x := by rw [hp]
      rw [hX, potential_direction hs ha (fun _ => contDiff_const) (fun _ _ => contDiff_const),
        potential_pairing_value] at h
      simpa [v, longitudinal_zero, dot3] using h
    have hline : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    exact (((hSmooth x).differentiableAt_one.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline rfl).unique hD
  have hC : Continuous (fun x => fderiv ℝ F (0,x) (1,0)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hF' : ContinuousAt (fderiv ℝ F) ((0 : ℝ), x) :=
      ((hSmooth x).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hcomp : ContinuousAt (fun r : Space3 => fderiv ℝ F (0,r)) x :=
      hF'.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
    exact hcomp.clm_apply continuousAt_const
  simp_rw [he] at hC
  have hcn := hC.neg
  change Continuous (fun x => - -(X x).momentum.trace) at hcn
  simpa only [neg_neg, X, z] using hcn

end QG.Scalar.Geometry
