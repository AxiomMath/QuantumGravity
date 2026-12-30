import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierGlobalDuhamelIncrement
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelBudget

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 2500000 in
/-- The achieved signed Duhamel estimate from ordinary row prices and the
single divided compression defect. The same coefficient works for all
cutoffs and both time signs, and the free position, slow velocity and shifted tail gradients
keep their separate quadratic prices. -/
theorem carrierReachedConfigurationHigh_signed_le_of_split_row_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 0 < s)
    (n : ℕ) {ε : ℝ} (hε : |ε| ≤ 1) {m : ℕ} (hm : m ≤ 22)
    (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
    (gTail : Axis → ReducedComponent → CylinderL2)
    (V G : ReducedComponent → ModeDensity)
    (hV : ∀ j l, Measurable (V j l)) (hG : ∀ j l, Measurable (G j l))
    (hz : ∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2)
    (hv : ∀ j, ⇑(v₀ (0,j)) =ᵐ[phaseFrequencyMeasure] fun p => G j p.1 p.2)
    (h₀ : u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)))
    (hgrad₀ : ∀ j (i : Axis),
      cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) + cylinderCut n (gTail i j))
    {μ B K T r : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hr : 0 < r) (hrT : r ≤ T)
    (hV₀ : ∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B * μ^2))
    (hG₀ : ∀ j, CarrierSlowBound Q 2 (G j) (ENNReal.ofReal (B * μ^2)))
    (hTail : ∀ i j, carrierRescaledNorm ε m (fun l ξ => cylinderCut n (gTail i j) (l,ξ)) ≤
      ENNReal.ofReal (B * μ^2))
    (hOrbit : ∀ t ∈ Ioo (-r) r,
      HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
      P.Fits s (configurationSources s n a (u t)) ∧ M.Fits s (configurationSources s n a (u t)) ∧
      ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1 ∧
      (∀ k, cylinderCut n (u t k) = u t k) ∧
      (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u t (.inl j))))
    (E : ℝ → ℝ) (hE : ContinuousOn E (Ioo (-r) r)) (hE₀ : ∀ t ∈ Ioo (-r) r, 0 ≤ E t) :
    let H t := carrierReachedConfigurationHigh ε m n (u t)
    let p t := K * (μ^2 + μ * (E t + H t))
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l k => v (l,k))
    let W := carrierDividedRescaledNorm ε Q m
    let C := (Fintype.card Axis : ℝ) * Fintype.card Index
    let D := C + (Fintype.card ReducedRate : ℝ)^2 + 1
    (∀ t ∈ Ioo (-r) r, ∀ j,
      let A := configurationSources s n a (u t)
      let V' (b : Index) := cylinderCut n (u t (.inr (b,j)))
      let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
        (coefficientTail P s A (.inl (i,b)))
      let L (k l : ReducedRate) := accelerationToCylinder s
        (applyCoefficient P s A (.inr (j,k,l))
          (rateProductL2 s (sourceRate s n (u t) k) (sourceRate s n (u t) l)))
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
      (∀ i b, N (cylinderConfigurationFlux P s n a (u t) j i b) ≤ ENNReal.ofReal (p t)) ∧
      (∀ i b, N (cylinderConvolution (dC i b) (V' b)) ≤ ENNReal.ofReal (p t)) ∧
      (∀ k l, N (L k l) ≤ ENNReal.ofReal (p t)) ∧
      W (cylinderCompressedField P M s n Q a (u t) (.inr (0,j)) - cylinderCut n f) ≤ ENNReal.ofReal (p t)) →
    ∀ t ∈ Ioo (-r) r,
      H t ≤ ((3+T+T*(Fintype.card Axis : ℝ)) * B + (C + (1+T)*D) * K * T) * μ^2 +
        ((C + (1+T)*D) * K) * μ * ∫ x in Ι 0 t, (E x + H x) := by
  intro H p N W C D hRows t ht
  have hu : ContinuousOn u (Ioo (-r) r) :=
    fun x hx => (hOrbit x hx).1.continuousAt.continuousWithinAt
  have hH : ContinuousOn H (Ioo (-r) r) :=
    (continuous_carrierReachedConfigurationHigh ε m n).comp_continuousOn hu
  have hp : ContinuousOn p (Ioo (-r) r) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (hE.add hH)))
  have hp₀ (x : ℝ) (hx : x ∈ Ioo (-r) r) : 0 ≤ p x :=
    mul_nonneg hK (add_nonneg (sq_nonneg _) (mul_nonneg hμ (add_nonneg (hE₀ x hx) (norm_nonneg _))))
  have hsub : uIcc 0 t ⊆ Ioo (-r) r :=
    ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hr,hr⟩ ht
  have hTabs : |t| ≤ T := (abs_lt.mpr ht).le.trans hrT
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let F := C + (1+T)*D
  have hF : 0 ≤ F := add_nonneg hC (mul_nonneg (by linarith) hD)
  let q := C + (1+|t|)*D
  have hq : 0 ≤ q := add_nonneg hC (mul_nonneg (by positivity) hD)
  have hqF : q ≤ F := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl hTabs) hD)
  have hpInt : 0 ≤ ∫ x in Ι 0 t, p x :=
    setIntegral_nonneg measurableSet_uIoc fun x hx => hp₀ x (hsub (uIoc_subset_uIcc hx))
  have hEI : IntegrableOn (fun x => E x + H x) (Ι 0 t) :=
    (((hE.add hH).mono hsub).integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hpExpand : (∫ x in Ι 0 t, p x) =
      K * (μ^2 * |t| + μ * ∫ x in Ι 0 t, (E x + H x)) := by
    change (∫ x in Ι 0 t, K * (μ^2 + μ * (E x + H x))) = _
    have hConst : IntegrableOn (fun _ : ℝ => μ^2) (Ι 0 t) :=
      integrableOn_const (by simp [Real.volume_uIoc])
    rw [integral_const_mul, integral_add hConst (hEI.const_mul μ), integral_const_mul,
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
    ring_nf
  have hBound : 0 ≤ ((3+T+T*(Fintype.card Axis : ℝ)) * B + F * K * T) * μ^2 +
        (F * K) * μ * ∫ x in Ι 0 t, (E x + H x) := by
    have hEH : 0 ≤ ∫ x in Ι 0 t, (E x + H x) := setIntegral_nonneg measurableSet_uIoc
      (fun x hx => add_nonneg (hE₀ x (hsub (uIoc_subset_uIcc hx)))
        (show 0 ≤ H x from norm_nonneg _))
    positivity
  apply (pi_norm_le_iff_of_nonneg hBound).2
  intro j
  have hDu : cylinderCut n (z₀ j) + u t (.inl j) =
      cylinderCutWaveCos Q n t (cylinderCut n (z₀ j)) +
      cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))) +
      ∫ x in 0..t, cylinderCutWaveSine Q n (t-x) ((cylinderCompressedWaveForcing P M s n Q a (u x) j +
        ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (gTail i j)))) := by
    apply cylinderCompressedIncrement_eq_duhamel_of_split_entrance P M s n Q t a u j (z₀ j) v₀
      (fun i => gTail i j)
      ((hOrbit t ht).2.2.2.2.1 _) (by simp [h₀]) (by simp [h₀]) (hgrad₀ j)
    intro x hx
    obtain ⟨hd,hP,hM,hMass,_,hg⟩ := hOrbit x (hsub hx)
    have hcoord (k : ReducedState) :
        HasDerivAt (fun y => u y k) (cylinderCompressedField P M s n Q a (u x) k) x :=
      (ContinuousLinearMap.proj k : CylinderReducedState →L[ℝ] CylinderL2).hasFDerivAt.comp_hasDerivAt x hd
    exact ⟨hP,hM,hMass,fun k => hcoord (.inl k), hg, fun k => hcoord (.inr (0,k))⟩
  let g : Axis → Index → ℝ → ℝ := fun _ _ => p
  let f : ℝ → ℝ := fun x => D * p x
  have hR (x : ℝ) (hx : x ∈ uIcc 0 t) :
      W (cylinderConfigurationRemainder P M s n Q a (u x) j) ≤ ENNReal.ofReal (f x) := by
    obtain ⟨_,hGrad,hL,hDef⟩ := hRows x (hsub hx) j
    refine (carrierDividedRescaledNorm_configurationRemainder_tame_le P M s n hs ε Q m a (u x) j).trans ?_
    refine (add_le_add (add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => hGrad i b)
      (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hL k l)) hDef).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ = ENNReal.ofReal (D * p x)
    have hp' := hp₀ x (hsub hx)
    rw [show D * p x = (C * p x + (Fintype.card ReducedRate : ℝ)^2 * p x) + p x by dsimp [D]; ring,
      ENNReal.ofReal_add (by positivity) (hp₀ x (hsub hx)),
      ENNReal.ofReal_add (mul_nonneg hC (hp₀ x (hsub hx))) (by positivity),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [C, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, pow_two, mul_assoc]
  have hW := enorm_cylinderConfigurationIncrement_split_le P M s n hε hm Q t a u j (z₀ j) (v₀ (0,j))
    (hV j) (hG j) (hz j) (hv j) (ENNReal.ofReal (B*μ^2)) (ENNReal.ofReal (B*μ^2))
    (hV₀ j) (hG₀ j) (hu.mono hsub)
    (fun x hx => ⟨(hOrbit x (hsub hx)).2.1,(hOrbit x (hsub hx)).2.2.1,(hOrbit x (hsub hx)).2.2.2.1⟩)
    (fun i => gTail i j) (fun _ => B*μ^2) (fun i => ⟨by positivity,hTail i j⟩)
    hDu g f (fun _ _ => hp.mono hsub) (continuousOn_const.mul (hp.mono hsub))
    (fun x hx i b => ⟨hp₀ x (hsub hx),(hRows x (hsub hx) j).1 i b⟩)
    (fun x hx => ⟨mul_nonneg hD (hp₀ x (hsub hx)),hR x hx⟩)
  have hIntegrand : (fun x => (∑ i : Axis, ∑ b : Index, g i b x) + (1+|t|)*f x) =
      fun x => q * p x := by
    funext x
    simp only [g, f, q, C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hRHS : ENNReal.ofReal (2 * (B*μ^2) + (1+|t|)*(B*μ^2) + q * ∫ x in Ι 0 t, p x) =
      2 * ENNReal.ofReal (B*μ^2) + ENNReal.ofReal (1+|t|) * ENNReal.ofReal (B*μ^2) +
        ENNReal.ofReal (q * ∫ x in Ι 0 t, p x) := by
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hq hpInt),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1+|t|)]
  have hTailCost : |t| * (∑ _ : Axis, B*μ^2) = |t| * (Fintype.card Axis : ℝ) * (B*μ^2) := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hTail₀ : 0 ≤ |t| * (Fintype.card Axis : ℝ) * (B*μ^2) := by positivity
  rw [hIntegrand, integral_const_mul, ← ofReal_norm, ← hRHS, hTailCost,
    ← ENNReal.ofReal_add (by positivity) hTail₀] at hW
  have hRHS₀ : 0 ≤ 2 * (B*μ^2) + (1+|t|)*(B*μ^2) + q * (∫ x in Ι 0 t, p x) +
      |t| * (Fintype.card Axis : ℝ) * (B*μ^2) := by positivity
  have hW' := (ENNReal.ofReal_le_ofReal_iff hRHS₀).mp hW
  calc
    _ ≤ (2 * (B*μ^2) + (1+|t|)*(B*μ^2) + q * ∫ x in Ι 0 t, p x) +
        |t| * (Fintype.card Axis : ℝ) * (B*μ^2) := hW'
    _ ≤ (2 * (B*μ^2) + (1+T)*(B*μ^2) + F * ∫ x in Ι 0 t, p x) +
        T * (Fintype.card Axis : ℝ) * (B*μ^2) :=
      add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (add_le_add_right hTabs _) (by positivity)))
        (mul_le_mul_of_nonneg_right hqF hpInt))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTabs (by positivity)) (by positivity))
    _ ≤ _ := by
      rw [hpExpand]
      have htime := mul_le_mul_of_nonneg_left hTabs (show 0 ≤ F*K*μ^2 by positivity)
      nlinarith only [htime]

end QG.Scalar.Geometry.AuxiliaryPrice
