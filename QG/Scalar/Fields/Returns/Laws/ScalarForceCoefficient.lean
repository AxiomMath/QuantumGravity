import QG.Scalar.Fields.Returns.Laws.ShortClosedPulse
import QG.Geometry.Hamiltonian.CubicForce
import QG.Scalar.Geometry.Dirichlet.ConfigurationPair

/-! The scalar configuration ray of the canonical quadratic closing force. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Labels QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem energyData_add' (c : Constants) (z w : Label) :
    energyData c (z + w) = energyData c z + energyData c w := by
  funext k
  simp only [energyData, amplitude_add_label, toEnergy, weightedAmp, Pi.add_apply, smul_add]

private def pulsePlane (z w : Label) : ℝ × ℝ →ₗ[ℝ] Label where
  toFun p := p.1 • z + p.2 • w
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [mul_smul, smul_add]

private theorem pulsePlane_inBall {c : Constants} {x : Realized c} (B : Canonical.Background x) (z w : Label) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, inBall B.radius (energyData c (pulsePlane z w p)) := by
  have hz := Canonical.CarrierLabels.smoothLabels c z 2
  have hw := Canonical.CarrierLabels.smoothLabels c w 2
  have hcont : Continuous (fun p : ℝ × ℝ => |p.1| * xNorm 2 (energyData c z) +
      |p.2| * xNorm 2 (energyData c w)) := by fun_prop
  have hsmall := (hcont.continuousAt (x := (0 : ℝ × ℝ))).eventually_lt_const
    (show |(0 : ℝ × ℝ).1| * xNorm 2 (energyData c z) +
      |(0 : ℝ × ℝ).2| * xNorm 2 (energyData c w) < B.radius by simpa using B.positive.1)
  filter_upwards [hsmall] with p hp
  change inBall B.radius (energyData c (p.1 • z + p.2 • w))
  rw [energyData_add', energyData_smul, energyData_smul]
  refine ⟨x_add (x_smul _ hz) (x_smul _ hw), ?_⟩
  refine (xNorm_add_le (x_smul p.1 hz) (x_smul p.2 hw)).trans_lt ?_
  rwa [xNorm_smul p.1 hz, xNorm_smul p.2 hw]

private theorem forceRay_eventually {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (z w : Label) :
    forceRay (fun y => x.Q.cutoff.chart.energy (pulsePlane z w y)) (1, 0) (0, 1) =ᶠ[𝓝 0]
      fun t : ℝ => -(2 * (pairAmp (B.grad (t • energyData c w)) (energyData c z)).re) := by
  let P := pulsePlane z w
  let C := x.Q.cutoff.chart
  have hball := pulsePlane_inBall (c := c) B z w
  have he : (fun p => C.energy (P p)) =ᶠ[𝓝 (0 : ℝ × ℝ)] fun p => B.E (energyData c (P p)) := by
    filter_upwards [hball, smallData_plane P C.radii.1] with p hp hq
    exact (B.agrees (P p) hq hp).symm
  have hp : Continuous (fun t : ℝ => t • ((0, 1) : ℝ × ℝ)) := by fun_prop
  have hline : Tendsto (fun t : ℝ => t • ((0, 1) : ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hp.continuousAt (x := (0 : ℝ)).tendsto
  filter_upwards [hline.eventually he.eventuallyEq_nhds, hline.eventually hball,
    hline.eventually (plane_bounds C P).energy.eventually_analyticAt] with t hE hB hA
  have hlabel : energyData c (P (t • (0, 1))) = t • energyData c w := by
    rw [map_smul, energyData_smul]
    congr 2
    simp [P, pulsePlane]
  rw [hlabel] at hB
  have hdir : HasDerivAt (fun s : ℝ => t • ((0, 1) : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ))
      ((1, 0) : ℝ × ℝ) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      ((1, 0) : ℝ × ℝ)).const_add (t • ((0, 1) : ℝ × ℝ))
  have hcomp (s : ℝ) : energyData c (P (t • (0, 1) + s • (1, 0))) =
      t • energyData c w + s • energyData c z := by
    rw [map_add, energyData_add', hlabel, map_smul, energyData_smul]
    congr 2
    simp [P, pulsePlane]
  have hslope := (B.slope _ hB _ (Canonical.CarrierLabels.smoothLabels c z 2)).1
  have hF : (fun s : ℝ => C.energy (P (t • (0, 1) + s • (1, 0)))) =ᶠ[𝓝 0]
      fun s => B.E (t • energyData c w + s • energyData c z) := by
    have hT : Tendsto (fun s : ℝ => t • ((0, 1) : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ))
        (𝓝 0) (𝓝 (t • (0, 1))) := by
      simpa only [zero_smul, add_zero] using hdir.continuousAt.tendsto
    filter_upwards [hT.eventually hE] with s hs
    rw [← hcomp]
    exact hs
  have hD := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hdir (by simp)
  have hEq := (hD.congr_of_eventuallyEq hF.symm).unique hslope
  exact congrArg Neg.neg hEq

private theorem scalar_forceRay_coeff {c : Constants} (C : Chart c) (f : Test) (q : TT) :
    iteratedDeriv 2 (forceRay (fun y => C.energy (pulsePlane ((q, 0), (0, 0))
      ((0, f), (0, 0)) y)) (1, 0) (0, 1)) 0 =
      2 * ⟪scalarForce c f, tensorL2 q.val⟫_ℝ := by
  let P := pulsePlane (((q, 0), (0, 0)) : Label) (((0, f), (0, 0)) : Label)
  let a : ℝ × ℝ := (1, 0)
  let b : ℝ × ℝ := (0, 1)
  have hA : AnalyticAt ℝ (fun p => C.energy (P p)) 0 := (plane_bounds C P).energy
  have ha : P a = ((q, 0), (0, 0)) := by simp [P, a, pulsePlane]
  have hb : P b = ((0, f), (0, 0)) := by simp [P, b, pulsePlane]
  have hp : (![a, b, b] : Fin 3 → ℝ × ℝ) ∘ Equiv.swap 0 2 =
      Fin.snoc (fun _ : Fin 2 => b) a := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def, Fin.snoc]
  change iteratedDeriv 2 (forceRay (fun p => C.energy (P p)) a b) 0 = _
  rw [forceRay_deriv hA, ← hp, hA.contDiffAt.iteratedFDeriv_comp_perm,
    (mixed_vertex C P a b b q f f ha hb hb).2, scalarForce_inner]
  ring

private theorem orderZero_weight (y : Amp) : xWeight 0 y = y := by
  funext k
  simp [xWeight, weightedAmp]

private theorem orderZero_ae {y : Amp} (hy : X 0 y) (i : Component) :
    ⇑(coordinates 0 y i) =ᵐ[volume] fun k => y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact ((hy.1 i).coeFn_toLp).trans (Eventually.of_forall fun k =>
    congrFun (congrFun (orderZero_weight y) k) i)

private theorem orderZero_pair {y z : Amp} (hy : X 0 y) (hz : X 0 z) :
    (∑ i, ⟪coordinates 0 y i, coordinates 0 z i⟫_ℂ) = pairAmp y z := by
  let F (i : Component) (k : Space3) := ⟪coordinates 0 y i k, coordinates 0 z i k⟫_ℂ
  have hF (i : Component) : Integrable (F i) := L2.integrable_inner (coordinates 0 y i) (coordinates 0 z i)
  calc
    _ = ∑ i, ∫ k, F i k := Finset.sum_congr rfl fun i _ => L2.inner_def _ _
    _ = ∫ k, ∑ i, F i k := (integral_finsetSum Finset.univ fun i _ => hF i).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (orderZero_ae hy), ae_all_iff.mpr (orderZero_ae hz)] with k hk hl
      exact Finset.sum_congr rfl fun i _ => by simp only [F, hk i, hl i, RCLike.inner_apply']

/-- The velocity pairing against a real slice on order-zero energy coordinates. -/
def closingForceMomentumTest (c : Constants) (q : Slice) : Phase →L[ℝ] ℝ :=
  let v := coordinates 0 (energyData c (0, q))
  (2 : ℝ) • ∑ i : Component, Complex.reCLM ∘L
    ((innerSL ℂ (v i)).restrictScalars ℝ) ∘L ContinuousLinearMap.proj i

theorem closingForceMomentumTest_coordinates (c : Constants) (q : Slice) {y : Amp} (hy : X 0 y) :
    closingForceMomentumTest c q (coordinates 0 y) =
      2 * (pairAmp (energyData c (0, q)) y).re := by
  have hv := Canonical.CarrierLabels.smoothLabels c (0, q) 0
  simp only [closingForceMomentumTest, smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [← map_sum Complex.reCLM]
  change 2 * (∑ i, ⟪coordinates 0 (energyData c (0, q)) i, coordinates 0 y i⟫_ℂ).re = _
  rw [orderZero_pair hv hy]

private theorem configuration_as_vectorField (c : Constants) (q : Slice) :
    energyData c (q, 0) = vectorField (energyData c (0, q)) := by
  funext k i
  have hz : fourierSlice 0 k i = 0 := by
    rw [fourierSlice_component, map_zero, map_zero]
    rfl
  simp only [energyData, toEnergy, weightedAmp, amplitude, Pi.smul_apply, Complex.real_smul,
    vectorField, hz, mul_zero, zero_add, add_zero, div_eq_mul_inv]
  linear_combination ((Real.sqrt (c.hbar * ‖k‖) : ℂ) * ‖k‖ * fourierSlice q k i *
    (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ)⁻¹) * Complex.I_sq

private theorem momentumTest_flightSpeed (c : Constants) (q : Slice) {u : Amp} (hu : X 2 u) :
    closingForceMomentumTest c q (flightSpeed 0 (coordinates 2 u)) =
      -(2 * (pairAmp u (energyData c (q, 0))).re) := by
  rw [flightSpeed_coordinates 0 hu, freeFlight_zero,
    closingForceMomentumTest_coordinates c q (vectorField_X0 hu), configuration_as_vectorField,
    vectorField_pair_skew]
  ring

/-- The tensor velocity of the canonical initial force of a pure scalar
configuration pairs with every real TT test as the projected scalar stress. -/
theorem initialClosingForce_scalar_tensor_pair {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (f : Test) (q : TT) :
    closingForceMomentumTest c (q, 0) (initialClosingForce B ((0, f), (0, 0))) =
      ⟪scalarForce c f, tensorL2 q.val⟫_ℝ := by
  let z : Label := ((q, 0), (0, 0))
  let w : Label := ((0, f), (0, 0))
  let F := forceRay (fun y => x.Q.cutoff.chart.energy (pulsePlane z w y)) (1, 0) (0, 1)
  let L : Phase →L[ℝ] ℝ := (closingForceMomentumTest c (q, 0)).comp (flightSpeed 0)
  let g (t : ℝ) := coordinates 2 (B.grad (t • energyData c w))
  have hzero : inBall B.radius (0 : Amp) := ⟨x_zero _, by simpa using B.positive.1⟩
  have hw := Canonical.CarrierLabels.smoothLabels c w 2
  have hball : ∀ᶠ t : ℝ in 𝓝 0, inBall B.radius (t • energyData c w) := by
    simpa only [zero_add] using energy_ray_ball hzero hw
  obtain ⟨G, hG, hGeq, _⟩ := vacuum_gradient_extension B
  let k (t : ℝ) := G (t • coordinates 2 (energyData c w))
  have hk : AnalyticAt ℝ k 0 :=
    hG.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hg : g =ᶠ[𝓝 0] k := by
    filter_upwards [hball] with t ht
    dsimp only [g, k]
    rw [← coordinates_smul t hw, hGeq _ ht]
  have hF : F =ᶠ[𝓝 0] L ∘ g := by
    filter_upwards [forceRay_eventually B z w, hball] with t hF ht
    refine hF.trans ?_
    exact (momentumTest_flightSpeed c (q, 0) (B.analytic _ ht).1).symm
  have hd : iteratedDeriv 2 F 0 = L (iteratedDeriv 2 g 0) := by
    rw [(hF.trans (hg.fun_comp L)).iteratedDeriv_eq 2, hg.iteratedDeriv_eq 2]
    unfold iteratedDeriv
    rw [L.iteratedFDeriv_comp_left hk.contDiffAt le_rfl]
    rfl
  have hc : iteratedDeriv 2 F 0 = 2 * ⟪scalarForce c f, tensorL2 q.val⟫_ℝ :=
    scalar_forceRay_coeff _ f q
  change closingForceMomentumTest c (q, 0) ((2 : ℝ)⁻¹ • flightSpeed 0 (iteratedDeriv 2 g 0)) = _
  rw [map_smul, smul_eq_mul, ← show L (iteratedDeriv 2 g 0) =
    closingForceMomentumTest c (q, 0) (flightSpeed 0 (iteratedDeriv 2 g 0)) from rfl, ← hd, hc]
  ring

private def energyLabelTest (c : Constants) (z : Label) : Phase →L[ℝ] ℝ :=
  let v := coordinates 0 (energyData c z)
  (2 : ℝ) • ∑ i : Component, Complex.reCLM ∘L
    ((innerSL ℂ (v i)).restrictScalars ℝ) ∘L ContinuousLinearMap.proj i

private theorem energyLabelTest_coordinates (c : Constants) (z : Label) {y : Amp} (hy : X 0 y) :
    energyLabelTest c z (coordinates 0 y) = 2 * (pairAmp y (energyData c z)).re := by
  have h : X 0 (energyData c z) := Canonical.CarrierLabels.smoothLabels c z 0
  simp only [energyLabelTest, smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ← map_sum Complex.reCLM]
  change 2 * (∑ i, ⟪coordinates 0 (energyData c z) i, coordinates 0 y i⟫_ℂ).re = _
  rw [orderZero_pair h hy, ← pair_conj, Complex.conj_re]

private def dropEnergyOrder : Phase →L[ℝ] Phase :=
  mulPhase (R := 1) (w := fun k : Space3 => ((ScalarModel.bracket k ^ 2)⁻¹ : ℝ))
    (by unfold ScalarModel.bracket; fun_prop) (fun k => by
      have h : 1 ≤ ScalarModel.bracket k := by
        unfold ScalarModel.bracket
        exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖k‖])
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (ScalarModel.bracket k)))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h))

private theorem dropEnergyOrder_coordinates {y : Amp} (hy : X 2 y) :
    dropEnergyOrder (coordinates 2 y) = coordinates 0 y := by
  have hy0 := (lower_X (by decide : 0 ≤ 2) hy).1
  funext i
  apply Lp.ext
  have h2 : ⇑(coordinates 2 y i) =ᵐ[volume] fun k => xWeight 2 y k i := by
    simp only [coordinates, dite_eq_left (hy.1 i)]
    exact (hy.1 i).coeFn_toLp
  filter_upwards [show ⇑(dropEnergyOrder (coordinates 2 y) i) =ᵐ[volume]
    fun k => (((ScalarModel.bracket k ^ 2)⁻¹ : ℝ) : ℂ) * coordinates 2 y i k from
      mulPhase_ae _ _ _ _, h2, orderZero_ae hy0 i] with k hk h2 h0
  rw [hk, h2, h0]
  have h : ScalarModel.bracket k ^ 2 ≠ 0 := by unfold ScalarModel.bracket; positivity
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one, one_mul]

private theorem cubicRay_coeff {c : Constants} (C : Chart c) (z w : Label) :
    iteratedDeriv 2 (forceRay (fun p => C.energy (pulsePlane z w p)) (1, 0) (0, 1)) 0 =
      -2 * cubicPair c w z := by
  let L := pulsePlane z w
  let u : ℝ × ℝ := (1, 0)
  let v : ℝ × ℝ := (0, 1)
  have ha := (plane_bounds C L).energy
  have he (p : ℝ × ℝ) :
      rayCoeff (2+1) (fun t : ℝ => C.energy (L (t • p))) = cubicEnergy c (L p) := by
    simp only [map_smul]
    exact (cubic_vertex C (L p)).2
  have hd := rayCoeff_variation ha 2 u v
  simp_rw [he, map_add, map_smul] at hd
  have hc := hd.unique (cubic_variation c (L v) (L u))
  have hu : L u = z := by simp [u, L, pulsePlane]
  have hv : L v = w := by simp [v, L, pulsePlane]
  rw [hu, hv] at hc
  change -(iteratedDeriv 2 (forceRay (fun p => C.energy (L p)) u v) 0 /
    ((2 : ℕ).factorial : ℝ)) = cubicPair c w z at hc
  norm_num at hc
  linarith

/-- A physical order-two amplitude represents the full second vacuum
gradient of a Schwartz label, with the cubic variational pairing. -/
theorem initialClosingForce_of_cubic {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (w : Label) :
    ∃ g : Amp, X 2 g ∧
      initialClosingForce B w = (2 : ℝ)⁻¹ • coordinates 0 (vectorField g) ∧
      ∀ z : Label, (pairAmp g (energyData c z)).re = cubicPair c w z := by
  let g (t : ℝ) := coordinates 2 (B.grad (t • energyData c w))
  let d := iteratedDeriv 2 g 0
  have hzero : inBall B.radius (0 : Amp) := ⟨x_zero _, by simpa using B.positive.1⟩
  have hw := Canonical.CarrierLabels.smoothLabels c w 2
  have hball : ∀ᶠ t : ℝ in 𝓝 0, inBall B.radius (t • energyData c w) := by
    simpa only [zero_add] using energy_ray_ball hzero hw
  obtain ⟨G, hG, hGeq, _⟩ := vacuum_gradient_extension B
  let k (t : ℝ) := G (t • coordinates 2 (energyData c w))
  have hk : AnalyticAt ℝ k 0 :=
    hG.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hge : g =ᶠ[𝓝 0] k := by
    filter_upwards [hball] with t ht
    dsimp only [g, k]
    rw [← coordinates_smul t hw, hGeq _ ht]
  have hproj : freeProjection ∘ k =ᶠ[𝓝 0] k := by
    filter_upwards [hball, hge] with t ht hh
    rw [Function.comp_apply, ← hh]
    exact freeProjection_eq (B.analytic _ ht).1
  have hcomm (L : Phase →L[ℝ] ℝ) :
      iteratedDeriv 2 (L ∘ g) 0 = L d := by
    rw [(hge.fun_comp L).iteratedDeriv_eq 2, show d = iteratedDeriv 2 g 0 from rfl,
      hge.iteratedDeriv_eq 2]
    unfold iteratedDeriv
    rw [L.iteratedFDeriv_comp_left hk.contDiffAt le_rfl]
    rfl
  have hd : freeProjection d = d := by
    change freeProjection (iteratedDeriv 2 g 0) = iteratedDeriv 2 g 0
    rw [hge.iteratedDeriv_eq 2]
    calc
      freeProjection (iteratedDeriv 2 k 0) = iteratedDeriv 2 (freeProjection ∘ k) 0 := by
        unfold iteratedDeriv
        rw [freeProjection.iteratedFDeriv_comp_left hk.contDiffAt le_rfl]
        rfl
      _ = iteratedDeriv 2 k 0 := hproj.iteratedDeriv_eq 2
  obtain ⟨v, hv, hvc⟩ := freeSpace_realize (hd ▸ freeProjection_mem d)
  refine ⟨v, hv, ?_, fun z => ?_⟩
  · rw [initialClosingForce, show iteratedDeriv 2 g 0 = coordinates 2 v from hvc.symm,
      flightSpeed_coordinates 0 hv, freeFlight_zero]
  let L := -((energyLabelTest c z).comp dropEnergyOrder)
  have he :
      forceRay (fun y => x.Q.cutoff.chart.energy (pulsePlane z w y)) (1, 0) (0, 1)
        =ᶠ[𝓝 0] L ∘ g := by
    filter_upwards [forceRay_eventually B z w, hball] with t ht hb
    rw [ht]
    simp only [Function.comp_apply, L, g, neg_apply, ContinuousLinearMap.comp_apply,
      dropEnergyOrder_coordinates (B.analytic _ hb).1,
      energyLabelTest_coordinates c z (lower_X (by decide : 0 ≤ 2) (B.analytic _ hb).1).1]
  have hh := (he.iteratedDeriv_eq 2).trans (hcomm L)
  rw [cubicRay_coeff, ← hvc] at hh
  simp only [L, neg_apply, ContinuousLinearMap.comp_apply, dropEnergyOrder_coordinates hv,
    energyLabelTest_coordinates c z (lower_X (by decide : 0 ≤ 2) hv).1] at hh
  linarith

end QG.Scalar.Fields
