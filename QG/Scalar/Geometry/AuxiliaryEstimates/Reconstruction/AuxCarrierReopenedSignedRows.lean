import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedDuhamelRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenReachedEnergy

/-! Signed energy and configuration integrals for the localized reopened cutoff flow. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxHeartbeats 5000000 in
/-- The localized signed continuation retains the loss in the entrance
prefactors. The coefficient of the two signed integrals depends only on
the sharp low rate and the constants in the commuted row estimates. -/
theorem exists_carrierReopened_signed_integral_bounds {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {I B A D K T : ℝ}
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hA : 1 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    ∃ δ CE CH C : ℝ, 0 < δ ∧ 0 ≤ CE ∧ 0 ≤ CH ∧ 0 ≤ C ∧
    ∀ {s : ℕ} (hs : 0 < s) (n : ℕ) {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
    (Q : ℝ) (_hQ : 0 ≤ Q) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
    (μ r L₀ : ℝ), 0 ≤ μ → μ ≤ 1 → 0 < r → r ≤ T → 1 ≤ L₀ →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞) →
    u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) →
    (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) =
      cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) →
    (∀ t ∈ Ioo (-r) r, ∀ j, ‖cylinderCutRescaledWeight ε 5 n
      (cylinderCutWaveCos Q n t (cylinderCut n (z₀ j)) - cylinderCut n (z₀ j) +
        cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))))‖ₑ ≤
        ENNReal.ofReal ((B*L₀)*μ^2)) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u 0 (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal ((I*L₀)*μ)) →
    let Z t := configurationSources s n a (u t)
    let z t θ x := reachedConfigurationReadout s n Q θ x a (u t)
    let time t := cylinderUndividedTimeTail P M s (Z t)
    let w (t : ℝ) (k : ReducedRate) := u t (.inr k)
    let E t := Real.sqrt (carrierSymmetricEnergySq ε 5 n (time t) (w t))
    let Hcut t := carrierReachedConfigurationHigh ε 5 n (u t)
    let H t := (B*L₀)*μ^2 + Hcut t
    (∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t) →
    (∀ t ∈ Ioo (-r) r, (u t).FourierReal ∧ P.Fits s (Z t) ∧ M.Fits s (Z t) ∧
      (∀ θ x k, z t θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      (∀ θ x, z t θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) ∧
      ‖cylinderMassSource M s (Z t)‖ < 1 ∧
      (∑ b, ∑ k, ‖time t b k‖) ≤ 1/2 ∧
      (∀ θ x, (reducedInverse (z t θ x)).IsSymm)) →
    (∀ t ∈ Ioo (-r) r, (∀ k, cylinderCut n (u t k) = u t k) ∧
      (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u t (.inl j)))) →
    (∀ t ∈ Ioo (-r) r, ∀ θ x, ‖z t θ x‖ < δ) →
    (∀ i j θ x, ‖(evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
      (cylinderCutReadout n Q θ x (v₀ (i.succ,j))).re‖ ≤ A*μ) →
    (∀ t ∈ Ioo (-r) r, ∀ k θ x,
      ‖(evalMode 0 (fun l ξ => cylinderCut n (w t k) (l,ξ)) θ x).re‖ ≤ A*μ) →
    (∀ t ∈ Ioo (-r) r, ∀ j,
      let p := D*(L₀*μ^2+μ*(2*E t+Hcut t))
      let N (v : CylinderL2) := carrierRescaledNorm ε 5 (fun l ξ => v (l,ξ))
      let V' (b : Index) := cylinderCut n (u t (.inr (b,j)))
      let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
        (coefficientTail P s (Z t) (.inl (i,b)))
      let L (k l : ReducedRate) := accelerationToCylinder s
        (applyCoefficient P s (Z t) (.inr (j,k,l))
          (rateProductL2 s (sourceRate s n (u t) k) (sourceRate s n (u t) l)))
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
      (∀ i b, N (cylinderConfigurationFlux P s n a (u t) j i b) ≤ ENNReal.ofReal p) ∧
      (∀ i b, N (cylinderConvolution (dC i b) (V' b)) ≤ ENNReal.ofReal p) ∧
      (∀ k l, N (L k l) ≤ ENNReal.ofReal p) ∧
      carrierDividedRescaledNorm ε Q 5
        (cylinderCompressedField P M s n Q a (u t) (.inr (0,j)) - cylinderCut n f) ≤ ENNReal.ofReal p) →
    (∀ t ∈ Ioo (-r) r, ∀ j (I : Fin 10 → Option Index) (b : Index),
      let J := cylinderRescaledCutJet ε I n
      let v k := cylinderCompressedField P M s n Q a (u t) (.inr (k,j))
      let R (k l : ReducedRate) := accelerationToCylinder s
        (rateProductL2 s (sourceRate s n (u t) k) (sourceRate s n (u t) l))
      let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
        ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution
          (normalizedCylinderCoefficient s (undividedCoefficientTail P M s (Z t) (.inr (j,k,l)))) (R k l)))
      let C := cylinderUndividedSpaceTail P M s (Z t)
      let comm (p : CylinderL1) (x : CylinderL2) :=
        J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
      ‖J (if b = 0 then F else 0) +
        (∑ i, ∑ k, comm (C i b k) (cylinderCutDerivative Q n i (cylinderCut n (w t (k,j))))) -
        (∑ k, comm (time t b k) (cylinderCut n (v k)))‖ ≤ K * ((1+Q*μ^2)*E t + Q*μ*H t)) →
    ContinuousOn u (Ioo (-r) r) ∧ ContinuousOn E (Ioo (-r) r) ∧
    ∀ t ∈ Ioo (-r) r,
      E t ≤ CE*L₀*μ + C*∫ x in Ι 0 t, ((1+Q*μ^2)*E x+Q*μ*H x) ∧
      H t ≤ CH*L₀*μ^2 + C*μ*∫ x in Ι 0 t, (E x+H x) := by
  obtain ⟨δ,J,hδ,hJ,hMul⟩ := exists_reached_cylinderUndividedCoefficient_physical_prices c
  let c₀ := (Fintype.card Axis : ℝ) * Fintype.card Index
  let c₁ := c₀ + (Fintype.card ReducedRate : ℝ)^2 + 1
  let CD := (c₀ + (1+T)*c₁)*D
  let CH := 2*B + CD*T
  have hCD : 0 ≤ CD := by dsimp [CD,c₁,c₀]; positivity
  have hCH : 0 ≤ CH := by dsimp [CH]; positivity
  let L := 2*J*A
  let p := (1+(Fintype.card Axis : ℝ)) * (‖auxFourierNormalization‖⁻¹ * L)
  let J₀ := (Fintype.card ReducedComponent : ℝ)
  let I₀ := (Fintype.card Index : ℝ)
  let CE := Real.sqrt ((3/2 : ℝ)*J₀*I₀)*I
  let CS := (J₀ * Fintype.card (Fin 10 → Option Index)) * (2*p*I₀^2+2*I₀*K)
  let C := max CS (2*CD)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCS : 0 ≤ CS := by dsimp [CS,p,J₀,I₀]; positivity
  have hC : 0 ≤ C := hCS.trans (le_max_left _ _)
  refine ⟨δ,CE,CH,C,hδ,mul_nonneg (Real.sqrt_nonneg _) hI,hCH,hC,?_⟩
  intro s hs n ε _hε _hε₁ Q hQ a u z₀ v₀ μ r L₀ hμ hμ₁ hr hrT hL₀ ha hMoment
    h₀ hgrad₀ hHom hInitial Z z time w E Hcut H hFlow hChart hOrbit hzNear hTail hLow hRows hForce
  have hL₀' : 0 ≤ L₀ := zero_le_one.trans hL₀
  have hBL : 0 ≤ B*L₀ := mul_nonneg hB hL₀'
  have hIL : 0 ≤ I*L₀ := mul_nonneg hI hL₀'
  have hu : ContinuousOn u (Ioo (-r) r) := fun t ht => (hFlow t ht).continuousAt.continuousWithinAt
  let g (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
  have hLowQ (t : ℝ) (ht : t ∈ Ioo (-r) r) (k : ReducedRate) (θ : ℝ) (x : Space3) :
      ‖(cylinderCutReadout n Q θ x (w t k)).re‖ ≤ A*μ := by
    rw [cylinderCutReadout_apply, ← evalMode_change_carrier 0 Q]
    apply hLow t ht
  have hDeriv (t : ℝ) (ht : t ∈ Ioo (-r) r) (k : Sum ReducedComponent ReducedRate) :=
    hasDerivAt_pi.mp (hFlow t ht) k
  have hEnergyMul (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      (∀ k θ x, ∃ d : ℝ, HasDerivAt (fun τ => (cylinderL1Readout Q θ x
        (cylinderUndividedCoefficient P M s (Z τ) k)).re) d t ∧ ‖d‖ ≤ L) ∧
      (∀ i k θ x, ∃ d : ℝ, HasLineDerivAt ℝ (fun y => (cylinderL1Readout Q θ y
        (cylinderUndividedCoefficient P M s (Z t) (some (.inl (i,k))))).re) d x (axis i) ∧ ‖d‖ ≤ L) := by
    have hNear : ∀ᶠ τ in 𝓝 t, (u τ).FourierReal ∧ P.Fits s (Z τ) ∧ M.Fits s (Z τ) ∧
        (∀ θ x k, z τ θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        (∀ θ x, z τ θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      obtain ⟨hReal,hP,hM,hRadius,hRadiusM,_,_,_⟩ := hChart τ hτ
      exact ⟨hReal,hP,hM,hRadius,hRadiusM⟩
    obtain ⟨hTime,hSpace⟩ := hMul P M s n Q a u t g (A*μ) (fun _ => A*μ) (fun _ => A*μ)
      (hzNear t ht) ha hMoment (fun j => hDeriv t ht (.inl j))
      (fun i j => (hOrbit t ht).2 j i) hNear
      (fun j => hLowQ t ht (0,j)) (fun i j => hLowQ t ht (i.succ,j)) hTail
    have hPrice : J*(A*μ) ≤ J*A :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ₁ hA₀) hJ).trans_eq (by ring)
    constructor
    · intro k θ x
      obtain ⟨d,hd,hBound⟩ := hTime k θ x
      exact ⟨d,hd,hBound.trans (by dsimp [L]; nlinarith only [hPrice,mul_nonneg hJ hA₀])⟩
    · intro i k θ x
      obtain ⟨d,hd,hBound⟩ := hSpace i (some (.inl (i,k))) θ x
      exact ⟨d,hd,hBound.trans (by dsimp [L]; nlinarith only [hPrice])⟩
  obtain ⟨hE,hES⟩ := carrierReachedEnergy_signed_le_of_frozen_forcing_at_order P M hs 5 n ε Q a u
    hμ hQ hr hIL hL hK (mul_nonneg hBL (sq_nonneg _)) ha hDeriv hInitial hChart hEnergyMul hForce
  have hHcut : ContinuousOn Hcut (Ioo (-r) r) :=
    (continuous_carrierReachedConfigurationHigh ε 5 n).comp_continuousOn hu
  have hH : ContinuousOn H (Ioo (-r) r) := continuousOn_const.add hHcut
  have hE₀ (t : ℝ) : 0 ≤ E t := Real.sqrt_nonneg _
  have hH₀ (t : ℝ) : 0 ≤ H t := add_nonneg (mul_nonneg hBL (sq_nonneg _)) (norm_nonneg _)
  have hDuhamel := carrierReachedConfigurationHigh_signed_le_of_homogeneous_row_prices P M hs n
    ε 5 Q a u z₀ v₀ h₀ hgrad₀ hμ hBL hL₀' hD hT hr hrT hHom
    (fun t ht => ⟨hFlow t ht,(hChart t ht).2.1,(hChart t ht).2.2.1,
      (hChart t ht).2.2.2.2.2.1,(hOrbit t ht).1,(hOrbit t ht).2⟩)
    (fun t => 2*E t) (continuousOn_const.mul hE)
    (fun t _ => mul_nonneg (by norm_num) (hE₀ t)) hRows
  refine ⟨hu,hE,fun t ht => ?_⟩
  have hSub : uIcc 0 t ⊆ Ioo (-r) r :=
    ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hr,hr⟩ ht
  have hIntE : 0 ≤ ∫ x in Ι 0 t, ((1+Q*μ^2)*E x+Q*μ*H x) :=
    setIntegral_nonneg measurableSet_uIoc fun x _ =>
      add_nonneg (mul_nonneg (by positivity) (hE₀ x)) (mul_nonneg (mul_nonneg hQ hμ) (hH₀ x))
  have hIntH : 0 ≤ ∫ x in Ι 0 t, (E x + H x) :=
    setIntegral_nonneg measurableSet_uIoc fun x _ => add_nonneg (hE₀ x) (hH₀ x)
  have hIntLe : ∫ x in Ι 0 t, (2*E x + Hcut x) ≤ 2 * ∫ x in Ι 0 t, (E x+H x) := by
    rw [← integral_const_mul]
    have h₁ : IntegrableOn (fun x => 2*E x+Hcut x) (uIcc 0 t) :=
      (((continuousOn_const.mul hE).add hHcut).mono hSub).integrableOn_compact isCompact_uIcc
    have h₂ : IntegrableOn (fun x => 2*(E x+H x)) (uIcc 0 t) :=
      ((continuousOn_const.mul (hE.add hH)).mono hSub).integrableOn_compact isCompact_uIcc
    refine setIntegral_mono_on (h₁.mono_set uIoc_subset_uIcc) (h₂.mono_set uIoc_subset_uIcc)
      measurableSet_uIoc (fun x _ => ?_)
    dsimp only [H]
    nlinarith only [(show 0 ≤ Hcut x from norm_nonneg _),mul_nonneg hBL (sq_nonneg μ)]
  constructor
  · have hEnergy := hES t ht
    change E t ≤ (Real.sqrt ((3/2 : ℝ)*J₀*I₀)*(I*L₀))*μ +
      CS * ∫ x in Ι 0 t, ((1+Q*μ^2)*E x+Q*μ*H x) at hEnergy
    rw [show (Real.sqrt ((3/2 : ℝ)*J₀*I₀)*(I*L₀))*μ = CE*L₀*μ by dsimp only [CE]; ring] at hEnergy
    exact hEnergy.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left CS (2*CD)) hIntE))
  · have h := (hDuhamel t ht).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hIntLe (mul_nonneg hCD hμ)))
    have h' : CD*μ*(2 * ∫ x in Ι 0 t, (E x+H x)) ≤ C*μ*∫ x in Ι 0 t, (E x+H x) := by
      rw [show CD*μ*(2 * ∫ x in Ι 0 t, (E x+H x)) = (2*CD)*μ*∫ x in Ι 0 t, (E x+H x) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ) hIntH
    change Hcut t ≤ (B*L₀+CD*L₀*T)*μ^2 + CD*μ*(2 * ∫ x in Ι 0 t, (E x+H x)) at h
    dsimp only [H,CH]
    nlinarith only [h,h']

end QG.Scalar.Geometry.AuxiliaryPrice
