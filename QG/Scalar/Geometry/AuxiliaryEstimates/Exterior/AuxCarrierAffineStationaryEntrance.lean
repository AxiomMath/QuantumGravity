import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineStationarySplit
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineEntrancePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpace

/-! The one unlocalized stationary Newton slice supplies all the prices for
the global affine cutoff evolution. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private symmetricComponent symmetricComponent_swap carrierField_symmetricComponent from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedContinuation

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem exists_eventually_carrierAffineStationaryEntrance (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ᶠ S : ℝ in atTop, ∀ (Q : ℝ) (u : CarrierData),
      CarrierInput S Q B u →
      let μ := weakScale S
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q u a₀)
        (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
        (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
        (F : ReducedComponent → ModeDensity) (z₀ : ReducedComponent → CylinderL2)
        (gTail : Axis → ReducedComponent → CylinderL2),
        auxPrice Q 45 a₀ (A*μ^2) ∧ CarrierEntranceGraph Q S A a₀ ∧ E.AgreesOn V G univ ∧
        CarrierAffineEntrancePrices P M Q μ D a v₀ V G ∧
        (∀ j l, Measurable (F j l)) ∧ (∀ k l, Measurable (G k l)) ∧
        (∀ j, modeSourceNorm 45 2 (F j) ≤ ENNReal.ofReal (D*μ^2)) ∧
        (∀ k, modeSourceNorm 1 1 (G k) ≤ ENNReal.ofReal (D*μ)) ∧
        (∀ j p, p = 1 ∨ p = 2 → CarrierSlowBound Q p (G (0,j)) (ENNReal.ofReal (D*μ^2))) ∧
        (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => F j p.1 p.2) ∧
        (∀ n j (i : Axis), cylinderCut n (v₀ (i.succ,j)) =
          cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) + cylinderCut n (gTail i j)) ∧
        ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ n i j, carrierRescaledNorm ε 22
          (fun l ξ => cylinderCut n (gTail i j) (l,ξ)) ≤ ENNReal.ofReal (D*μ^2) := by
  classical
  obtain ⟨L,hL,K,C,Mslow,hK,hC,hMslow,hEntrance⟩ :=
    exists_initialCarrierReducedCauchy_stationary c B hB
  obtain ⟨W,hW,hSplit⟩ := eventually_carrierAffineSpatialDerivativeSplit_of_stationarySlice c B L
  obtain ⟨δ,hδ,hFit⟩ := exists_carrier_closedTaylorChart P M 2
  let Cf := freeCarrierConstant c
  let Cv := affineValueConstant
  let Cr := affineRateConstant
  let B' := ENNReal.ofReal B
  let L' := ENNReal.ofReal L
  let JV := K*((Cf+1)*B'+Cv*L')
  let JG := C*(Cf*B'+Cr*L')
  let JS := Mslow*((Cf*B'+Cv*L'+Cr*L')*(1+Cf*B'+Cr*L'))
  let JF := Cf*B'
  let J := max JV (max JG (max JS (max JF W)))
  let D := J.toReal
  have hCf : Cf < ∞ := freeCarrierConstant_lt_top c
  have hCv : Cv < ∞ := affineValueConstant_lt_top
  have hCr : Cr < ∞ := affineRateConstant_lt_top
  have hCB := ENNReal.mul_lt_top hCf (ENNReal.ofReal_lt_top (r := B))
  have hVL := ENNReal.mul_lt_top hCv (ENNReal.ofReal_lt_top (r := L))
  have hRL := ENNReal.mul_lt_top hCr (ENNReal.ofReal_lt_top (r := L))
  have hJ : J < ∞ := by
    dsimp only [J,JV,JG,JS,JF]
    exact max_lt (ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hCf,ENNReal.one_lt_top⟩) ENNReal.ofReal_lt_top,hVL⟩))
      (max_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨hCB,hRL⟩))
        (max_lt (ENNReal.mul_lt_top hMslow (ENNReal.mul_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hCB,hVL⟩,hRL⟩)
          (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hCB⟩,hRL⟩)))
          (max_lt hCB hW)))
  have hLift (b : ℝ≥0∞) (hb : b ≤ J) (w : ℝ) : b * ENNReal.ofReal w ≤ ENNReal.ofReal (D*w) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hJ.ne]
    exact mul_le_mul' hb le_rfl
  have hSmall : Tendsto (fun S : ℝ => D * weakScale S^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (weakScale_tendsto_zero.pow 2).const_mul D
  refine ⟨7*L,D,by positivity,ENNReal.toReal_nonneg,?_⟩
  filter_upwards [hEntrance,hSplit,hSmall.eventually_le_const hδ,eventually_ge_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_le_const zero_lt_one] with S hEntrance hSplit hSmall hS hμ₁
  intro Q u hu μ
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hsq : μ^2 ≤ μ := by rw [pow_two]; exact mul_le_of_le_one_left hμ hμ₁
  have hμtop : ENNReal.ofReal μ ≤ 1 := by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
  have hsqtop : ENNReal.ofReal (μ^2) ≤ 1 := (ENNReal.ofReal_le_ofReal hsq).trans hμtop
  obtain ⟨z,hz,hZn,hAux,Vraw,Graw,_,hGrM,hVrR,hGrR,hVn,hGn,_,hSlow,hGrad,hRead⟩ := hEntrance Q u hu
  have hVprice j : modeSourceNorm 45 1 (Vraw j) ≤ ENNReal.ofReal (D*μ^2) := by
    apply (hVn j).trans
    calc
      K*((Cf+1)*ENNReal.ofReal (B*μ^2)+Cv*ENNReal.ofReal (L*μ^2)) =
          JV * ENNReal.ofReal (μ^2) := by
        rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_mul hL.le]
        simp only [JV,B',L',add_mul,mul_assoc]
      _ ≤ _ := hLift JV (le_max_left _ _) _
  have hGprice k p (hp : p = 1 ∨ p = 2) : modeSourceNorm 45 p (Graw k) ≤ ENNReal.ofReal (D*μ) := by
    apply (hGn k p hp).trans
    calc
      C*(Cf*ENNReal.ofReal (B*μ)+Cr*ENNReal.ofReal (L*μ^2)) ≤
          C*(Cf*ENNReal.ofReal (B*μ)+Cr*ENNReal.ofReal (L*μ)) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq hL.le))))
      _ = JG * ENNReal.ofReal μ := by
        rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_mul hL.le]
        simp only [JG,B',L',add_mul,mul_assoc]
      _ ≤ _ := hLift JG ((le_max_left _ _).trans (le_max_right _ _)) _
  have hSlow' j p (hp : p = 1 ∨ p = 2) :
      CarrierSlowBound Q p (Graw (0,j)) (ENNReal.ofReal (D*μ^2)) := by
    have hLin : 1 + Cf * ENNReal.ofReal (B*μ)+Cr*ENNReal.ofReal (L*μ^2) ≤ 1+Cf*B'+Cr*L' := by
      rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_mul hL.le,← mul_assoc Cf,← mul_assoc Cr]
      exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_right' hμtop)) (mul_le_of_le_one_right' hsqtop)
    have hBound : Mslow * initialCarrierSlowPrice c B L S ≤ JS * ENNReal.ofReal (μ^2) := by
      unfold initialCarrierSlowPrice
      calc
        _ ≤ Mslow*((Cf*ENNReal.ofReal (B*μ^2)+Cv*ENNReal.ofReal (L*μ^2)+
            Cr*ENNReal.ofReal (L*μ^2))*(1+Cf*B'+Cr*L')) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hLin)
        _ = JS * ENNReal.ofReal (μ^2) := by
          rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_mul hL.le]
          let f := ENNReal.ofReal (μ^2)
          have hQuad : Cf * (B' * f) + Cv * (L' * f) + Cr * (L' * f) =
              (Cf * B' + Cv * L' + Cr * L') * f := by
            simp only [add_mul,mul_assoc]
          change Mslow*((Cf*(B'*f)+Cv*(L'*f)+Cr*(L'*f))*(1+Cf*B'+Cr*L')) = _
          rw [hQuad]
          unfold JS
          ac_rfl
    have h := hBound.trans (hLift JS (by simp [J,le_max_iff]) _)
    exact ⟨(hSlow j p hp).1.trans h,(hSlow j p hp).2.trans h⟩
  obtain ⟨T,hTm,hTprice,hTae⟩ := hSplit Q u hu z hz hZn Vraw Graw hGrM
    (fun k => (hGprice k 1 (Or.inl rfl)).trans_lt ENNReal.ofReal_lt_top) hGrad
    (fun θ => by obtain ⟨y,Z,hZ,_,hy,_,hG⟩ := hRead θ; exact ⟨y,Z,hZ,hy,hG⟩)
  let a₀ := reconstructedAux Q (fun j => graphDensity 45 (z j))
  choose y Z hZ hStat hy hReadV hReadG using hRead
  let E : CarrierEntranceSlice c Q u a₀ := ⟨y,Z,hZ,hStat,hy⟩
  let V := Vraw ∘ symmetricComponent
  let G (k : ReducedRate) := Graw (k.1,symmetricComponent k.2)
  let F := carrierAffineFreeConfiguration c u ∘ symmetricComponent
  let Tail (i : Axis) (j : ReducedComponent) := T i (symmetricComponent j)
  have hFprice j : modeSourceNorm 45 2 (F j) ≤ ENNReal.ofReal (D*μ^2) := by
    refine (carrierAffineFreeConfiguration_price c hu (symmetricComponent j)).trans ?_
    rw [ENNReal.ofReal_mul hB]
    simpa only [JF,Cf,B',mul_assoc] using hLift JF (by simp [J,le_max_iff]) (μ^2)
  obtain ⟨a,v₀,hPrice,hMake⟩ := exists_carrierAffineEntrancePrices P M hμ hμ₁ ENNReal.toReal_nonneg
    hSmall hFit V G (fun k => hGrM _) (fun j => hVrR _) (fun k => hGrR _)
    (fun i j => congrArg Vraw (symmetricComponent_swap i j))
    (fun b i j => congrArg (fun j => Graw (b,j)) (symmetricComponent_swap i j))
    (fun j => hVprice _) (fun k => hGprice _ 1 (Or.inl rfl)) (fun k => hGprice _ 2 (Or.inr rfl))
    (fun i j => hGrad i (symmetricComponent j))
  have hFm (j : ReducedComponent) := carrierAffineFreeConfiguration_measurable c u (symmetricComponent j)
  obtain ⟨z₀,gTail,hFreeRep,hSplit,hTail⟩ := hMake F Tail hFm (fun i j => hTm i (symmetricComponent j))
    hFprice (fun i j => (hTprice i (symmetricComponent j) 2 (Or.inr rfl)).trans
      (hLift W (by simp [J,le_max_iff]) _)) (fun i j => hTae i (symmetricComponent j))
  refine ⟨a₀,E,a,v₀,V,G,F,z₀,gTail,?_,?_,?_,hPrice,hFm,(fun k => hGrM _),hFprice,
    (fun k => (modeSourceNorm_order_mono (by decide : 1 ≤ 45) 1 _).trans (hGprice _ 1 (Or.inl rfl))),
    (fun j => hSlow' (symmetricComponent j)),hFreeRep,hSplit,hTail⟩
  · simpa only [mul_assoc] using hAux
  · exact CarrierEntranceGraph.mono ⟨z,hz,hZn,rfl⟩ (by linarith [hL.le])
  · intro θ
    refine ⟨fun j x _ => ?_,fun k x _ => ?_⟩
    · simpa only [V, Function.comp_apply, carrierField_symmetricComponent (hZ θ)] using
        hReadV θ (symmetricComponent j) x
    · simpa only [G, carrierField_symmetricComponent (hZ θ)] using
        hReadG θ (k.1,symmetricComponent k.2) x

end QG.Scalar.Geometry.AuxiliaryPrice
