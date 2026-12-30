import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalMultipliers

/-! The physical symmetric energy estimate on the actual projected
Einstein–scalar trajectory, with the original time and space rows. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology InnerProductSpace Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierEnergyColumn from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget

set_option maxHeartbeats 3000000 in
/-- The reached symmetric energy obeys the signed integral estimate
once the physical multiplier derivatives and the exact commuted forcing
have uniform scalar majorants. Energy and configuration keep the same
cutoff, data, coefficient chart and derivative order. -/
theorem carrierReachedEnergy_signed_le_of_frozen_forcing_at_order {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 0 < s) (m n : ℕ)
    (ε Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    {μ r B₀ L K H₀ : ℝ} (hμ : 0 ≤ μ) (hQ : 0 ≤ Q) (hr : 0 < r)
    (hB₀ : 0 ≤ B₀) (hL : 0 ≤ L) (hK : 0 ≤ K) (hH₀ : 0 ≤ H₀)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity s (a j)))
    (hFlow : ∀ t ∈ Ioo (-r) r, ∀ k,
      HasDerivAt (fun τ => u τ k) (cylinderCompressedField P M s n Q a (u t) k) t)
    (hInitial : ∀ k : ReducedRate,
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => cylinderCut n (u 0 (.inr k)) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (B₀*μ)) :
    let A t := configurationSources s n a (u t)
    let z t θ x := reachedConfigurationReadout s n Q θ x a (u t)
    let B t := cylinderUndividedTimeTail P M s (A t)
    let w (t : ℝ) (k : ReducedRate) := u t (.inr k)
    let E t := Real.sqrt (carrierSymmetricEnergySq ε m n (B t) (w t))
    let H t := H₀ + carrierReachedConfigurationHigh ε m n (u t)
    (∀ t ∈ Ioo (-r) r, (u t).FourierReal ∧ P.Fits s (A t) ∧ M.Fits s (A t) ∧
      (∀ θ x k, z t θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      (∀ θ x, z t θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) ∧
      ‖cylinderMassSource M s (A t)‖ < 1 ∧
      (∑ b, ∑ k, ‖B t b k‖) ≤ 1/2 ∧
      (∀ θ x, (reducedInverse (z t θ x)).IsSymm)) →
    (∀ t ∈ Ioo (-r) r,
      (∀ k θ x, ∃ d : ℝ, HasDerivAt (fun τ => (cylinderL1Readout Q θ x
        (cylinderUndividedCoefficient P M s (A τ) k)).re) d t ∧ ‖d‖ ≤ L) ∧
      (∀ i k θ x, ∃ d : ℝ, HasLineDerivAt ℝ (fun y => (cylinderL1Readout Q θ y
        (cylinderUndividedCoefficient P M s (A t) (some (.inl (i,k))))).re) d x (axis i) ∧ ‖d‖ ≤ L)) →
    (∀ t ∈ Ioo (-r) r, ∀ j (I : Fin (2*m) → Option Index) (b : Index),
      let J := cylinderRescaledCutJet ε I n
      let v k := cylinderCompressedField P M s n Q a (u t) (.inr (k,j))
      let R (k l : ReducedRate) := accelerationToCylinder s
        (rateProductL2 s (sourceRate s n (u t) k) (sourceRate s n (u t) l))
      let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
        ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution
          (normalizedCylinderCoefficient s (undividedCoefficientTail P M s (A t) (.inr (j,k,l)))) (R k l)))
      let C := cylinderUndividedSpaceTail P M s (A t)
      let comm (p : CylinderL1) (x : CylinderL2) :=
        J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
      ‖J (if b = 0 then F else 0) +
        (∑ i, ∑ k, comm (C i b k) (cylinderCutDerivative Q n i (cylinderCut n (w t (k,j))))) -
        (∑ k, comm (B t b k) (cylinderCut n (v k)))‖ ≤ K * ((1+Q*μ^2)*E t + Q*μ*H t)) →
    let p := (1+(Fintype.card Axis : ℝ)) * (‖auxFourierNormalization‖⁻¹ * L)
    let J₀ := (Fintype.card ReducedComponent : ℝ)
    let I₀ := (Fintype.card Index : ℝ)
    let D := (J₀ * Fintype.card (Fin (2*m) → Option Index)) * (2*p*I₀^2+2*I₀*K)
    ContinuousOn E (Ioo (-r) r) ∧
    ∀ t ∈ Ioo (-r) r, E t ≤ (Real.sqrt ((3/2 : ℝ)*J₀*I₀)*B₀)*μ +
      D * ∫ x in Ι 0 t, ((1+Q*μ^2)*E x + Q*μ*H x) := by
  intro A z B w E H hChart hMul hForcing p J₀ I₀ D
  have hB (t : ℝ) (ht : t ∈ Ioo (-r) r) : (∑ b, ∑ k, ‖B t b k‖) ≤ 1/2 :=
    (hChart t ht).2.2.2.2.2.2.1
  have hw (t : ℝ) (ht : t ∈ Ioo (-r) r) (k : ReducedRate) :=
    (hFlow t ht (.inr k)).differentiableAt
  have hBd (t : ℝ) (ht : t ∈ Ioo (-r) r) (b k : Index) :
      DifferentiableAt ℝ (fun x => B x b k) t := by
    have hCoef (i : Option ReducedCoefficient) :
        DifferentiableAt ℝ (fun x => cylinderUndividedCoefficient P M s (A x) i) t := by
      obtain ⟨d,hd⟩ := hasDerivAt_cylinderUndividedCoefficient_density P M s n a u t
        (hChart t ht).2.1 (hChart t ht).2.2.1 (fun j => hFlow t ht (.inl j)) i
      exact hd.differentiableAt
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hCoef none
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact hCoef (some (.inl (_,_)))
  have hu : ContinuousOn u (Ioo (-r) r) := continuousOn_pi.mpr fun k t ht =>
    (hFlow t ht k).continuousAt.continuousWithinAt
  have hH : ContinuousOn H (Ioo (-r) r) :=
    continuousOn_const.add ((continuous_carrierReachedConfigurationHigh ε m n).comp_continuousOn hu)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hEd : ContinuousOn E (Ioo (-r) r) := by
    apply Real.continuous_sqrt.comp_continuousOn
    have hCd (t : ℝ) (ht : t ∈ Ioo (-r) r) (j : ReducedComponent) (I : Fin (2*m) → Option Index) :
        DifferentiableAt ℝ (fun x => carrierEnergyColumn ε I n (B x) (w x) j) t := by
      let : InnerProductSpace ℝ CylinderL2 := InnerProductSpace.complexToReal
      let V x b := cylinderRescaledCutJet ε I n (w x (b,j))
      let M x b k := cylinderMatrixTimeBlock n (B x) b k
      have hVd b : DifferentiableAt ℝ (fun x => V x b) t :=
        ((cylinderRescaledCutJet ε I n).restrictScalars ℝ).differentiableAt.comp t (hw t ht (b,j))
      have hMd b k : DifferentiableAt ℝ (fun x => (M x b k).restrictScalars ℝ) t :=
        ((ContinuousLinearMap.restrictScalarsL ℂ CylinderL2 CylinderL2 ℝ ℝ).differentiableAt.comp t
          (hasDerivAt_cylinderMatrixTimeBlock n B b k t _ (hBd t ht b k).hasDerivAt).differentiableAt)
      exact (HasDerivAt.fun_sum (fun b (_ : b ∈ Finset.univ) =>
        HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) =>
          (hVd b).hasDerivAt.inner ℝ ((hMd b k).hasDerivAt.clm_apply (hVd k).hasDerivAt)))).differentiableAt
    intro t ht
    exact (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
      HasDerivAt.fun_sum (fun I (_ : I ∈ Finset.univ) => (hCd t ht j I).hasDerivAt))).continuousAt.continuousWithinAt
  let q t := Q*μ^2*E t + Q*μ*H t
  have hq : ContinuousOn q (Ioo (-r) r) := (continuousOn_const.mul hEd).add (continuousOn_const.mul hH)
  have hq₀ (t : ℝ) (_ : t ∈ Ioo (-r) r) : 0 ≤ q t := by
    exact add_nonneg (mul_nonneg (mul_nonneg hQ (sq_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hQ hμ) (add_nonneg hH₀ (norm_nonneg _)))
  have hEq (t : ℝ) : (1+Q*μ^2)*E t + Q*μ*H t = E t+q t := by
    dsimp only [q]
    ring
  simp only [hEq] at hForcing ⊢
  obtain ⟨hEc,hEst⟩ := carrierSymmetricEnergy_signed_le_of_columns ε m n B w hr hp hK q hq hq₀ hB hBd hw (by
    dsimp only
    intro t ht j I
    let J := cylinderRescaledCutJet ε I n
    let V b := J (w t (b,j))
    have hNear : ∀ᶠ τ in 𝓝 t, (u τ).FourierReal ∧ P.Fits s (A τ) ∧ M.Fits s (A τ) ∧
        (∀ θ x k, z τ θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        (∀ θ x, z τ θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      obtain ⟨hReal,hP,hM,hR,hRM,_,_,_⟩ := hChart τ hτ
      exact ⟨hReal,hP,hM,hR,hRM⟩
    have h := abs_deriv_cylinderUndividedEnergy_le_on_reached_flow P M s n hs Q a u t j J
      (cylinderRescaledCutJet_cut ε I n) (fun i => cylinderRescaledCutJet_cutDerivative ε I Q n i)
      L (fun _ => L) hL (fun _ => hL) ha (hFlow t ht) hNear
      (hChart t ht).2.2.2.2.2.1 (hChart t ht).2.2.2.2.2.2.2
      (hMul t ht).1 (hMul t ht).2
    refine h.trans ?_
    dsimp only
    have hQT : 0 ≤ K*(E t + q t) := mul_nonneg hK (add_nonneg (Real.sqrt_nonneg _) (hq₀ t ht))
    have hSum : (∑ b : Index, ∑ k : Index, (‖auxFourierNormalization‖⁻¹ * L) * (‖V b‖ * ‖V k‖)) +
        (∑ _ : Axis, ∑ b : Index, ∑ k : Index, (‖auxFourierNormalization‖⁻¹ * L) * (‖V b‖ * ‖V k‖)) =
          p * (∑ b : Index, ∑ k : Index, ‖V b‖ * ‖V k‖) := by
      simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [show (∑ b : Index, ∑ k : Index, (‖auxFourierNormalization‖⁻¹ * L) * (‖J (w t (b,j))‖ * ‖J (w t (k,j))‖)) +
        (∑ _ : Axis, ∑ b : Index, ∑ k : Index, (‖auxFourierNormalization‖⁻¹ * L) * (‖J (w t (b,j))‖ * ‖J (w t (k,j))‖)) =
          p * (∑ b : Index, ∑ k : Index, ‖V b‖ * ‖V k‖) from hSum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hForcing t ht j I b)
        (norm_nonneg _)) (by norm_num)))
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hInit := sqrt_carrierSymmetricEnergySq_le_of_rate ε m n (B 0) (w 0) (hB 0 h0)
    (mul_nonneg hB₀ hμ) hInitial
  refine ⟨hEc,fun t ht => (hEst t ht).trans ?_⟩
  rw [mul_assoc]
  exact add_le_add (by simpa only [mul_assoc] using hInit) le_rfl

end QG.Scalar.Geometry.AuxiliaryPrice
