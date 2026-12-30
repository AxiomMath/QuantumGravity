import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! Compact potential variation converts the finite ADM jet derivative
to the pairing with the local Hamiltonian generator. -/

noncomputable section
open Filter Set MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private potentialVariation_valid multipliers_potentialVariation from
  QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
open private slot_zero_near from QG.Scalar.Geometry.Dirichlet.FirstVariationFinite

set_option maxRecDepth 4500
set_option maxHeartbeats 2100000

/-- The two compact potential variations agree at a regular ADM slice
with exact spatial jets. No stationary action premise is used. -/
theorem compactDensityVariation_eq_generator {c : Constants} {z : Fields} {m v : Potentials}
    (hv : CompactPotential v)
    (hm : ContDiff ℝ 3 m.u) (hY : ∀ i, ContDiff ℝ 2 (m.Y i))
    (hmetric : MatSmooth 3 (z.metric c ⟨0,0⟩)) (hmomentum : MatSmooth 2 (z.momentum c ⟨0,0⟩))
    (hReg₀ : RegularState c z ⟨0,0⟩)
    (hNear : ∀ᶠ τ : ℝ in 𝓝 0, RegularState c z ⟨τ • v.u, τ • v.Y⟩) :
    let H := densityValues c z ⟨0,0⟩ m
    let D := densityRates c z ⟨0,0⟩ m
    let X := generator c z ⟨0,0⟩ (1 + m.u) m.Y
    let test := potentialVariation v
    let weak (x : Space3) := fderiv ℝ (densityAtJet c (H x) (D x)) 0 (auxiliaryJetAt test x)
    let pair (x : Space3) := dot3 (X x).metric (longitudinalAt v.Y x) - v.u x * (X x).momentum.trace
    Integrable weak ∧ Integrable pair ∧ (∫ x, weak x) = ∫ x, pair x := by
  intro H D X test weak pair
  let a : Aux := Energy.aux ⟨0,0⟩ m
  let p (τ : ℝ) : Potentials := Energy.potentials (a + τ • test)
  let K := auxiliarySupport test
  let N : Function3 := 1 + m.u
  let Δ (s : ℝ × Space3) := difference c z z (p s.1) ⟨0,0⟩ N m.Y s.2
  let Δ₁ (s : ℝ × Space3) := firstDensity c z (p s.1) m s.2 - firstDensity c z ⟨0,0⟩ m s.2
  let J (τ : ℝ) := firstBoundary c z (p τ) m - firstBoundary c z ⟨0,0⟩ m +
    boundary c z z (p τ) ⟨0,0⟩ N m.Y
  have hN : ContDiff ℝ 3 N := contDiff_const.add hm
  have hN₂ : ContDiff ℝ 2 N := hN.of_le (by decide)
  have hY₁ (i : Axis) : ContDiff ℝ 1 (m.Y i) := (hY i).of_le (by decide)
  have hm₁ : ContDiff ℝ 1 m.u := hm.of_le (by decide)
  have hp (τ : ℝ) : p τ = ⟨τ • v.u, τ • v.Y⟩ := by
    simp [p, a, test, Energy.aux, Energy.potentials, potentialVariation]
  have hp₀ : p 0 = ⟨0,0⟩ := by rw [hp, zero_smul, zero_smul]
  have hReg : ∀ᶠ τ : ℝ in 𝓝 0, RegularState c z (p τ) := by
    simpa only [hp] using hNear
  have ht : QG.ScalarModel.variation test := potentialVariation_valid hv
  have hK : IsCompact K := auxiliarySupport_compact ht
  have htest (x : Space3) (f : Function3) (hf : f ∈ auxFields test) :
      DifferentiableAt ℝ f x := ((ht f hf).2 1).differentiable one_ne_zero x
  have ha (x : Space3) (f : Function3) (hf : f ∈ auxFields a) : DifferentiableAt ℝ f x := by
    simp only [auxFields, a, Energy.aux, List.mem_append, List.mem_cons, List.not_mem_nil,
      List.mem_ofFn', Set.mem_range, Pi.zero_apply, or_false] at hf
    rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact differentiableAt_const _
    · exact hm₁.differentiable one_ne_zero x
    · exact differentiableAt_const _
    · exact (hY₁ i).differentiable one_ne_zero x
  have hM (τ : ℝ) (x : Space3) (i j : Axis) :
      z.metric c (p τ) x i j = z.metric c ⟨0,0⟩ x i j + τ * (v.u x * kr i j) :=
    congrArg (fun U : DensityValues => U.metric i j) (densityValues_affine c z a test τ x)
  have hP (τ : ℝ) (x : Space3) (i j : Axis) :
      z.momentum c (p τ) x i j = z.momentum c ⟨0,0⟩ x i j + τ * longitudinal v.Y i j x :=
    congrArg (fun D : DensityRates => D.momentum i j)
      (densityRates_affine c z a test τ x (ha x) (htest x)
        (fun i j => (hmetric i j).differentiable (by decide) x))
  have hY' (i j : Axis) : ContDiff ℝ 1 (partialD (v.Y i) j) :=
    partialD_smooth ((hv.2 i).2 2) j
  have hLong (i j : Axis) : ContDiff ℝ 1 (longitudinal v.Y i j) :=
    ((hY' j i).add (hY' i j)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hY' k k))
  have hFam : HamiltonianFamily c (fun _ => z) p := by
    constructor
    · intro i j
      simp only [hM]
      exact (((hmetric i j).of_le (by decide)).comp contDiff_snd).add
        (contDiff_fst.mul ((((hv.1.2 2).comp contDiff_snd).mul contDiff_const)))
    · intro i j
      simp only [hP]
      exact (((hmomentum i j).of_le (by decide)).comp contDiff_snd).add
        (contDiff_fst.mul ((hLong i j).comp contDiff_snd))
    · exact hReg₀.scalar.comp contDiff_snd
    · exact hReg₀.pi.comp contDiff_snd
  have hLocal (τ : ℝ) (x : Space3) (hx : x ∉ K) :
      z.metric c (p τ) =ᶠ[𝓝 x] z.metric c ⟨0,0⟩ ∧ z.momentum c (p τ) x = z.momentum c ⟨0,0⟩ x := by
    have hu : v.u =ᶠ[𝓝 x] 0 := slot_zero_near (u := test) hx (false,none)
    have hD (i j : Axis) : partialD (v.Y i) j x = 0 := by
      have he : v.Y i =ᶠ[𝓝 x] 0 := slot_zero_near (u := test) hx (false,some i)
      simp [partialD, he.fderiv_eq (𝕜 := ℝ)]
    constructor
    · filter_upwards [hu] with y hy
      ext i j
      simp only [hM, Pi.zero_apply] at hy ⊢
      rw [hy, zero_mul, mul_zero, add_zero]
    · ext i j
      simp [hP, longitudinal, divergence, hD]
  have hΔ (τ : ℝ) (x : Space3) (hx : x ∉ K) : Δ (τ,x) = 0 := by
    obtain ⟨h₁,h₂⟩ := hLocal τ x hx
    exact (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hReg₀.metric.pos x) 0).1
  have hJ (τ : ℝ) (i : Axis) (x : Space3) (hx : x ∉ K) : J τ i x = 0 := by
    obtain ⟨h₁,h₂⟩ := hLocal τ x hx
    simp only [J, Pi.add_apply, Pi.sub_apply, firstBoundary_eq_of_local h₁ h₂,
      (difference_eq_zero_of_fixedMatter rfl rfl h₁ h₂ (hReg₀.metric.pos x) i).2, sub_self, add_zero]
  have hJet (τ : ℝ) (x : Space3) : firstDensity c z (p τ) m x =
      densityAtJet c (H x) (D x) (τ • auxiliaryJetAt test x) := by
    have he := firstAuxDensity_eq_densityAtJet c z a test 0 x τ 0 (ha x) (htest x)
      (fun f hf => ((compactVariation_zero f hf).2 1).differentiable one_ne_zero x)
      (fun i j => (hmetric i j).differentiable (by decide) x)
    have hap : Energy.potentials a = ⟨0,0⟩ := rfl
    have ham : Energy.multipliers a = m := by cases m; rfl
    simpa only [zero_smul, add_zero, test, multipliers_potentialVariation, hap, ham, H, D, p] using he
  have hΔ₁ (τ : ℝ) (x : Space3) (hx : x ∉ K) : Δ₁ (τ,x) = 0 := by
    have he : auxiliaryJetAt test x = 0 := by
      funext j
      rcases j with j | ⟨j,i⟩
      · exact (slot_zero_near (u := test) hx j).eq_of_nhds
      · have h := slot_zero_near (u := test) hx j
        change partialD (auxiliarySlot test j) i x = 0
        simp [partialD, h.fderiv_eq (𝕜 := ℝ)]
    unfold Δ₁
    rw [hJet τ x, ← hp₀, hJet 0 x, he, smul_zero, zero_smul, sub_self]
  have hSmooth₀ : ∀ᶠ τ : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ 1 Δ (τ,x) := by
    filter_upwards [hReg] with τ hτ x
    have hmetric₀ : MatSmooth 3 (z.metric c (p 0)) := hp₀.symm ▸ hmetric
    have hmomentum₀ : MatSmooth 2 (z.momentum c (p 0)) := hp₀.symm ▸ hmomentum
    have hBase : RegularState c z (p 0) := hp₀.symm ▸ hReg₀
    have h := HamiltonianFamily.potential_difference_smooth (u := (τ,x)) (N := N) (V := m.Y)
      hFam hmetric₀ hmomentum₀ hBase hN hY (hτ.metric.pos x)
    change ContDiffAt ℝ 1 (fun w : ℝ × Space3 => difference c z z (p w.1) (p 0) N m.Y w.2) (τ,x) at h
    rw [hp₀] at h
    exact h
  have hAt (τ : ℝ) (x : Space3) (hτ : RegularState c z (p τ)) :
      ContDiffAt ℝ 1 (fun s : ℝ × Space3 => firstDensity c z (p s.1) m s.2) (τ,x) := by
    let V (s : ℝ × Space3) := densityValues c z (p s.1) m s.2
    let R (s : ℝ × Space3) := densityRates c z (p s.1) m s.2
    have hV : DensityValuesSmoothAt V 1 (τ,x) :=
      ⟨fun i j => ((hFam.metric i j).of_le (by decide)).contDiffAt,
        (hm₁.comp contDiff_snd).contDiffAt, fun i => ((hY₁ i).comp contDiff_snd).contDiffAt⟩
    have hR : DensityRatesSmoothAt R 1 (τ,x) :=
      ⟨fun k i j => (hFam.metric_gradient k i j).contDiffAt,
        fun i j => (hFam.momentum i j).contDiffAt, hFam.scalarMomentum.contDiffAt,
        fun i => (hFam.scalar_gradient i).contDiffAt,
        fun i => ((partialD_smooth (m := 1) (hm.of_le (by decide)) i).comp contDiff_snd).contDiffAt,
        fun i j => ((partialD_smooth (m := 1) (hY j) i).comp contDiff_snd).contDiffAt⟩
    simpa only [V, R, ← firstDensity_eq_ratePair] using
      densityRatePair_smooth c hV hR hR (hτ.metric.pos x)
  have hAt₀ (τ : ℝ) (x : Space3) :
      ContDiffAt ℝ 1 (fun s : ℝ × Space3 => firstDensity c z ⟨0,0⟩ m s.2) (τ,x) := by
    have hEmbed : ContDiffAt ℝ 1 (fun s : ℝ × Space3 => ((0 : ℝ),s.2)) (τ,x) :=
      contDiffAt_const.prodMk contDiffAt_snd
    have he := (hAt 0 x (by simpa only [hp₀] using hReg₀)).comp (τ,x) hEmbed
    change ContDiffAt ℝ 1 (fun s : ℝ × Space3 => firstDensity c z (p 0) m s.2) (τ,x) at he
    rwa [hp₀] at he
  have hSmooth₁ : ∀ᶠ τ : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ 1 Δ₁ (τ,x) := by
    filter_upwards [hReg] with τ hτ x
    exact (hAt τ x hτ).sub (hAt₀ τ x)
  have hDer₁ (x : Space3) : HasDerivAt (fun τ => Δ₁ (τ,x)) (weak x) 0 := by
    have hm₀ : (valuesOfJet 0).metric = 0 := by
      ext i j
      simp [valuesOfJet]
    have hPos : 0 < ((H x).shiftBy (valuesOfJet 0) 1).metric.det := by
      simpa only [H, DensityValues.shiftBy, hm₀, smul_zero, add_zero, densityValues] using hReg₀.metric.pos x
    have hd := (densityAtJet_smooth (n := 1) c (H x) (D x) 0 hPos).differentiableAt_one
    have hl := (hasDerivAt_id' (0 : ℝ)).smul_const (auxiliaryJetAt test x)
    have hf : HasFDerivAt (densityAtJet c (H x) (D x))
        (fderiv ℝ (densityAtJet c (H x) (D x)) 0) ((0 : ℝ) • auxiliaryJetAt test x) := by
      simpa only [zero_smul] using hd.hasFDerivAt
    have he := (hf.comp_hasDerivAt 0 hl).sub_const (firstDensity c z ⟨0,0⟩ m x)
    change HasDerivAt
      (fun τ => densityAtJet c (H x) (D x) (τ • auxiliaryJetAt test x) - firstDensity c z ⟨0,0⟩ m x)
      ((fderiv ℝ (densityAtJet c (H x) (D x)) 0) (1 • auxiliaryJetAt test x)) 0 at he
    simpa only [Δ₁, hJet, weak, one_smul] using he
  have hDer₀ (x : Space3) : HasDerivAt (fun τ => Δ (τ,x)) (pair x) 0 := by
    have hs := hFam.curve_at hY (x := x) (by simpa only [hp₀] using hReg₀.metric.pos x)
    have hf := difference_deriv hs N (by simpa only [hp₀] using hReg₀)
    have he : direction c (fun _ => z) p x = ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩ := by
      unfold direction
      congr 1
      · ext i j
        change deriv (fun τ => z.metric c (p τ) x i j) 0 = v.u x * kr i j
        simp_rw [hM]
        simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
      · ext i j
        change deriv (fun τ => z.momentum c (p τ) x i j) 0 = longitudinal v.Y i j x
        simp_rw [hP]
        simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
      · exact deriv_const _ _
      · exact deriv_const _ _
    rw [he, potential_pairing_value, hp₀] at hf
    simpa only [Δ, pair, N, X, hp₀] using hf
  have hDerInt₀ := integral_joint_derivative hK hSmooth₀ hΔ hDer₀
  have hDerInt₁ := integral_joint_derivative hK hSmooth₁ hΔ₁ hDer₁
  have hInt : ∀ᶠ τ : ℝ in 𝓝 0, (∫ x, Δ₁ (τ,x)) = (∫ x, Δ (τ,x)) := by
    filter_upwards [hReg,hSmooth₀] with τ hτ hS
    have hJ₀ := (firstBoundary_current (m := m) hτ hm₁ hY₁).sub
      (firstBoundary_current (m := m) hReg₀ hm₁ hY₁)
    have hJ₁ := boundary_smooth hτ hReg₀ hN₂ hY₁
    have hJInt := compact_current_integral (hJ₀.add hJ₁) (fun i =>
      HasCompactSupport.of_support_subset_isCompact hK (fun x hx => by
        by_contra hn
        exact hx (hJ τ i x hn)))
    have he (x : Space3) : Δ₁ (τ,x) = Δ (τ,x) + divergence (J τ) x := by
      unfold Δ₁ Δ J
      rw [firstDensity_eq hτ hm₁ hY₁, firstDensity_eq hReg₀ hm₁ hY₁,
        hJ₀.div_add hJ₁, Current.div_sub (firstBoundary_current hτ hm₁ hY₁)
          (firstBoundary_current hReg₀ hm₁ hY₁), ← density_eq c z (p τ) m, ← density_eq c z ⟨0,0⟩ m]
      linear_combination density_sub hτ hReg₀ hN₂ hY₁ x
    have hCont : Continuous (fun x => Δ (τ,x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hS x).continuousAt.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
    have hSupp : HasCompactSupport (fun x => Δ (τ,x)) :=
      HasCompactSupport.of_support_subset_isCompact hK (fun x hx => by
        by_contra hn
        exact hx (hΔ τ x hn))
    simp_rw [he]
    rw [integral_add (hCont.integrable_of_hasCompactSupport hSupp) hJInt.1, hJInt.2, add_zero]
  have compactDerivativeIntegrable {F : ℝ × Space3 → ℝ} {g : Space3 → ℝ}
      (hF : ∀ x, ContDiffAt ℝ 1 F ((0 : ℝ),x))
      (hZero : ∀ t x, x ∉ K → F (t,x) = 0)
      (hDer : ∀ x, HasDerivAt (fun τ => F (τ,x)) (g x) 0) : Integrable g := by
    have hCont : Continuous g := by
      have he : g = fun x => fderiv ℝ F ((0 : ℝ),x) (1,0) := by
        funext x
        have hIn := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 x)
        exact (hDer x).unique ((hF x).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hIn)
      rw [he]
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hc := (hF x).continuousAt_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
      exact (hc.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl).clm_apply continuousAt_const
    refine hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => ?_))
    by_contra hn
    exact hx ((hDer x).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun τ => hZero τ x hn)))
  exact ⟨compactDerivativeIntegrable hSmooth₁.self_of_nhds hΔ₁ hDer₁,
    compactDerivativeIntegrable hSmooth₀.self_of_nhds hΔ hDer₀,
    hDerInt₁.unique (hDerInt₀.congr_of_eventuallyEq hInt)⟩

/-- A compact trace and longitudinal variation preserves regularity on
a common neighborhood of parameter zero. -/
theorem regularState_eventually_compactPotential {c : Constants} {z : Fields}
    {v : Potentials} (hv : CompactPotential v) (h : RegularState c z ⟨0,0⟩) :
    ∀ᶠ τ : ℝ in 𝓝 0, RegularState c z ⟨τ • v.u, τ • v.Y⟩ := by
  let p (τ : ℝ) : Potentials := ⟨τ • v.u, τ • v.Y⟩
  have hD (j i : Axis) : ContDiff ℝ 1 (partialD (v.Y j) i) :=
    partialD_smooth ((hv.2 j).2 2) i
  have hGrad (τ : ℝ) (j i : Axis) (x : Space3) :
      partialD (τ • v.Y j) i x = τ * partialD (v.Y j) i x := by
    unfold partialD
    rw [fderiv_const_smul (((hv.2 j).2 1).differentiable one_ne_zero x)]
    rfl
  have hMetric (τ : ℝ) (i j : Axis) (x : Space3) :
      z.metric c (p τ) x i j = z.metric c ⟨0,0⟩ x i j + τ * v.u x * kr i j := by
    simp only [p, Fields.metric, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hMomentum (τ : ℝ) (x : Space3) :
      z.momentum c (p τ) x = z.momentum c ⟨0,0⟩ x + τ • longitudinalAt v.Y x := by
    ext i j
    simp only [p, Fields.momentum, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, hGrad, longitudinalAt, longitudinal, divergence, partialD_zero,
      Pi.zero_apply, Finset.sum_const_zero, ← Finset.mul_sum]
    ring
  have hM (τ : ℝ) : MatSmooth 2 (z.metric c (p τ)) :=
    fun i j => by
      simp only [hMetric]
      exact (h.metric.smooth i j).add ((contDiff_const.mul (hv.1.2 2)).mul contDiff_const)
  have hPos : ∀ᶠ τ : ℝ in 𝓝 0, ∀ x, 0 < (z.metric c (p τ) x).det := by
    have hc : Continuous (fun s : ℝ × Space3 => (z.metric c (p s.1) s.2).det) := by
      simp only [Matrix.det_apply', Fin.prod_univ_three, hMetric]
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul
        (((h.metric.smooth (σ 0) 0).continuous.comp continuous_snd |>.add
          ((continuous_fst.mul (hv.1.2 0 |>.continuous.comp continuous_snd)).mul continuous_const)).mul
          ((h.metric.smooth (σ 1) 1).continuous.comp continuous_snd |>.add
            ((continuous_fst.mul (hv.1.2 0 |>.continuous.comp continuous_snd)).mul continuous_const)) |>.mul
          ((h.metric.smooth (σ 2) 2).continuous.comp continuous_snd |>.add
            ((continuous_fst.mul (hv.1.2 0 |>.continuous.comp continuous_snd)).mul continuous_const)))
    have hN (x : Space3) (_ : x ∈ tsupport v.u) :
        ∀ᶠ s : ℝ × Space3 in 𝓝 (0,x), 0 < (z.metric c (p s.1) s.2).det := by
      apply hc.continuousAt.eventually_const_lt
      simpa only [p, zero_smul] using h.metric.pos x
    have hCompact : ∀ᶠ τ : ℝ in 𝓝 0, ∀ x ∈ tsupport v.u, 0 < (z.metric c (p τ) x).det := by
      apply hv.1.1.eventually_forall_of_forall_eventually
      exact hN
    filter_upwards [hCompact] with τ hτ x
    by_cases hx : x ∈ tsupport v.u
    · exact hτ x hx
    · have he : z.metric c (p τ) x = z.metric c ⟨0,0⟩ x := by
        ext i j
        rw [hMetric, image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul, add_zero]
      rw [he]
      exact h.metric.pos x
  have hLong (i j : Axis) : ContDiff ℝ 1 (fun x => longitudinalAt v.Y x i j) :=
    ((hD j i).add (hD i j)).sub (contDiff_const.mul (ContDiff.sum fun k _ => hD k k))
  filter_upwards [hPos] with τ hτ
  refine ⟨⟨hM τ,fun x => Matrix.IsSymm.ext fun i j => ?_,hτ,?_⟩,
    fun x => Matrix.IsSymm.ext fun i j => ?_,fun i j => ?_,h.scalar,h.pi⟩
  · change z.metric c (p τ) x j i = z.metric c (p τ) x i j
    rw [hMetric, hMetric, (h.metric.symm x).apply j i]
    rw [show kr j i = kr i j by simp [kr, eq_comm]]
  · apply ContDiff.sqrt _ (fun x => (hτ x).ne')
    simp only [Matrix.det_apply', Fin.prod_univ_three]
    have hC := (hM τ).of_le (by decide : (1 : ℕ) ≤ 2)
    exact ContDiff.sum fun σ _ =>
      contDiff_const.mul (((hC (σ 0) 0).mul (hC (σ 1) 1)).mul (hC (σ 2) 2))
  · change z.momentum c (p τ) x j i = z.momentum c (p τ) x i j
    simp only [hMomentum, Matrix.add_apply, Matrix.smul_apply, (h.symmetric x).apply j i]
    congr 1
    simp only [longitudinalAt, Matrix.of_apply, longitudinal, show kr j i = kr i j by simp [kr, eq_comm]]
    rw [add_comm (partialD (v.Y i) j x)]
  · change ContDiff ℝ 1 (fun y => z.momentum c (p τ) y i j)
    simp only [hMomentum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (h.momentum i j).add (contDiff_const.mul (hLong i j))

/-- Subtract the two compact variations without ever integrating an
unlocalized Hamiltonian density. -/
theorem compactDensityDifference_eq_generatorDifference {c : Constants}
    {z₀ z₁ : Fields} {m₀ m₁ v : Potentials} (hv : CompactPotential v)
    (hm₀ : ContDiff ℝ 3 m₀.u) (hm₁ : ContDiff ℝ 3 m₁.u)
    (hY₀ : ∀ i, ContDiff ℝ 2 (m₀.Y i)) (hY₁ : ∀ i, ContDiff ℝ 2 (m₁.Y i))
    (hMetric₀ : MatSmooth 3 (z₀.metric c ⟨0,0⟩)) (hMetric₁ : MatSmooth 3 (z₁.metric c ⟨0,0⟩))
    (hMomentum₀ : MatSmooth 2 (z₀.momentum c ⟨0,0⟩)) (hMomentum₁ : MatSmooth 2 (z₁.momentum c ⟨0,0⟩))
    (hReg₀ : RegularState c z₀ ⟨0,0⟩) (hReg₁ : RegularState c z₁ ⟨0,0⟩) :
    let test := potentialVariation v
    let weak (z : Fields) (m : Potentials) (x : Space3) :=
      fderiv ℝ (densityAtJet c (densityValues c z ⟨0,0⟩ m x) (densityRates c z ⟨0,0⟩ m x))
        0 (auxiliaryJetAt test x)
    let X₀ := generator c z₀ ⟨0,0⟩ (1 + m₀.u) m₀.Y
    let X₁ := generator c z₁ ⟨0,0⟩ (1 + m₁.u) m₁.Y
    (∫ x, weak z₁ m₁ x - weak z₀ m₀ x) =
      ∫ x, dot3 ((X₁ x).metric - (X₀ x).metric) (longitudinalAt v.Y x) -
        v.u x * ((X₁ x).momentum - (X₀ x).momentum).trace := by
  intro test weak X₀ X₁
  obtain ⟨hW₀,hP₀,hEq₀⟩ := compactDensityVariation_eq_generator hv hm₀ hY₀ hMetric₀ hMomentum₀
    hReg₀ (regularState_eventually_compactPotential hv hReg₀)
  obtain ⟨hW₁,hP₁,hEq₁⟩ := compactDensityVariation_eq_generator hv hm₁ hY₁ hMetric₁ hMomentum₁
    hReg₁ (regularState_eventually_compactPotential hv hReg₁)
  have he (x : Space3) :
      dot3 ((X₁ x).metric - (X₀ x).metric) (longitudinalAt v.Y x) -
        v.u x * ((X₁ x).momentum - (X₀ x).momentum).trace =
      (dot3 (X₁ x).metric (longitudinalAt v.Y x) - v.u x * (X₁ x).momentum.trace) -
        (dot3 (X₀ x).metric (longitudinalAt v.Y x) - v.u x * (X₀ x).momentum.trace) := by
    rw [dot3_sub_left, Matrix.trace_sub]
    ring
  simp_rw [he]
  rw [integral_sub hP₁ hP₀, ← hEq₁, ← hEq₀]
  exact integral_sub hW₁ hW₀

/-- The momentum trace of the generator is continuous at a regular slice
with order-three metric and lapse and order-two momentum and shift. -/
theorem offerGenerator_momentumTrace_continuous {c : Constants} {z : Fields} {m : Potentials}
    (h : RegularState c z ⟨0,0⟩) (hMetric : MatSmooth 3 (z.metric c ⟨0,0⟩))
    (hMomentum : MatSmooth 2 (z.momentum c ⟨0,0⟩))
    (hm : ContDiff ℝ 3 m.u) (hY : ∀ i, ContDiff ℝ 2 (m.Y i)) :
    Continuous (fun x => (generator c z ⟨0,0⟩ (1 + m.u) m.Y x).momentum.trace) := by
  let p (t : ℝ) : Potentials := ⟨fun _ => t,0⟩
  let N : Function3 := 1 + m.u
  let F (w : ℝ × Space3) := difference c z z (p w.1) (p 0) N m.Y w.2
  have hM (t : ℝ) (x : Space3) (i j : Axis) :
      z.metric c (p t) x i j = z.metric c ⟨0,0⟩ x i j + t * kr i j := by
    simp only [p, Fields.metric, Matrix.of_apply, Pi.zero_apply]
    ring
  have hF : HamiltonianFamily c (fun _ => z) p := by
    refine ⟨fun i j => ?_,fun i j => ?_,h.scalar.comp contDiff_snd,h.pi.comp contDiff_snd⟩
    · simp only [hM]
      exact (((hMetric i j).of_le (by decide)).comp contDiff_snd).add (contDiff_fst.mul contDiff_const)
    · exact ((hMomentum i j).of_le (by decide)).comp contDiff_snd
  have hSmooth (x : Space3) : ContDiffAt ℝ 1 F (0,x) :=
    HamiltonianFamily.potential_difference_smooth hF hMetric hMomentum h (contDiff_const.add hm) hY (h.metric.pos x)
  have hDer (x : Space3) : HasDerivAt (fun t => F (t,x))
      (-(generator c z ⟨0,0⟩ N m.Y x).momentum.trace) 0 := by
    have hs := hF.curve_at hY (x := x) (h.metric.pos x)
    have he : direction c (fun _ => z) p x = ⟨(1 : Mat3),0,0,0⟩ := by
      unfold direction
      congr 1
      · ext i j
        change deriv (fun t => z.metric c (p t) x i j) 0 = kr i j
        simp_rw [hM]
        simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv
      · ext i j
        change deriv (fun t : ℝ => z.momentum c ⟨0,0⟩ x i j) 0 = 0
        exact deriv_const _ _
      · exact deriv_const _ _
      · exact deriv_const _ _
    have hd := difference_deriv hs N h
    rw [he] at hd
    have ht (M : Mat3) : dot3 M (1 : Mat3) = M.trace := by
      simp [dot3, Matrix.trace, Matrix.one_apply, mul_ite]
    have hz (M : Mat3) : dot3 M (0 : Mat3) = 0 := by simp [dot3]
    have hp0 : p 0 = ⟨0,0⟩ := rfl
    change HasDerivAt (fun t => difference c z z (p t) (p 0) N m.Y x)
      (-(generator c z ⟨0,0⟩ N m.Y x).momentum.trace) 0
    simpa only [hp0, pairing, hz, ht, mul_zero, zero_sub, sub_zero, add_zero] using hd
  have he (x : Space3) :
      fderiv ℝ F (0,x) (1,0) = -(generator c z ⟨0,0⟩ N m.Y x).momentum.trace := by
    have hl := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    have hL := (hSmooth x).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hl
    exact hL.unique (hDer x)
  have hc : Continuous (fun x => fderiv ℝ F (0,x) (1,0)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hF' := (hSmooth x).continuousAt_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    exact (hF'.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl).clm_apply continuousAt_const
  simp_rw [he] at hc
  have hcn := hc.neg
  change Continuous (fun x => - -(generator c z ⟨0,0⟩ N m.Y x).momentum.trace) at hcn
  simpa only [neg_neg, N] using hcn

end QG.Scalar.Geometry.AuxiliaryPrice
