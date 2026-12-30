import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedWeight
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing

/-! Order-thirty finiteness of the actual precompression source. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le carrierRescaledNorm_neg from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private carrierRescaledNorm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum
open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private accelerationToCylinder_cutToRate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

open private carrierRescaledNorm_order_mono_density
  carrierRescaledNorm_smul_l2 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing

private theorem cutDerivative_cut_eq (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    cylinderCutDerivative Q n i (cylinderCut n v) = cylinderCutDerivative Q n i v := by
  apply Lp.ext
  filter_upwards [cylinderCutDerivative_ae Q n i (cylinderCut n v), cylinderCutDerivative_ae Q n i v,
    cylinderCut_ae n v] with p h₁ h₂ h₃
  rw [h₁,h₂]
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [Set.indicator_of_mem hp] at h₃ ⊢
    rw [h₃]
  · simp only [Set.indicator_of_notMem hp]

theorem exists_cylinderReducedAcceleration_ordinary_of_high_uniformRadius {c : Constants}
    (P : ReducedTaylorData c) (s m : ℕ) (hm : 2 ≤ m) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (Q : ℝ) {H E : ℝ≥0∞}, H < ∞ → E < ∞ →
    ∃ G : ℝ≥0∞, G < ∞ ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      H ≤ δ → P.Fits s Z →
      (∀ j, modeSourceNorm (2*m) 1 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε (m+1) (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      eLpNorm (cylinderWeightedMode m (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ G := by
  classical
  choose δ C hδ hC hTail using fun i : ReducedCoefficient =>
    exists_normalizedCoefficient_weighted_L1 P i s (2*m)
  let d := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset ReducedCoefficient).Nonempty) δ
  have hd : 0 < d := (Finset.lt_inf'_iff _).2 fun i _ => hδ i
  refine ⟨d,hd,?_⟩
  intro ε hε hε₁ Q H E hH hE
  let C₀ := ∑ i, C i
  let M₀ : ℝ≥0∞ := ∑ i : ReducedCoefficient, ‖(reducedCoefficient c i 0 : ℂ)‖ₑ
  have hC₀ : C₀ < ∞ := ENNReal.sum_lt_top.mpr fun i _ => hC i
  have hM₀ : M₀ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  obtain ⟨K,hK,hL₁⟩ := exists_cylinderRescaledL1_bound
  let K₀ := K * ENNReal.ofReal (ε ^ (-3/2 : ℝ))
  have hK₀ : K₀ < ∞ := ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top
  have hL (f : ModeDensity) (hf : ∀ l, Measurable (f l)) :
      modeSourceNorm 0 1 f ≤ K₀ * carrierRescaledNorm ε m f :=
    (hL₁ hε hf).trans (mul_le_mul_right (carrierRescaledNorm_order_mono_density ε hm hf) _)
  let D := ENNReal.ofReal (1 + ε⁻¹ + |Q|) * E
  let J := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m)
  let B := J * (K₀ * E * E + K₀ * E * E)
  let L := M₀ + ENNReal.ofReal ((2 : ℝ)^m) * (C₀*H)
  let G₀ : ℝ≥0∞ :=
    (Fintype.card Axis : ℝ≥0∞) * (Fintype.card Index : ℝ≥0∞) * (L * D) +
      (Fintype.card ReducedRate : ℝ≥0∞) * (Fintype.card ReducedRate : ℝ≥0∞) * (L * B)
  have hD₀ : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hJ₀ : J < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hBE : K₀ * E * E < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hK₀ hE) hE
  have hB₀ : B < ∞ := ENNReal.mul_lt_top hJ₀ (ENNReal.add_lt_top.mpr ⟨hBE,hBE⟩)
  have hL₀ : L < ∞ := ENNReal.add_lt_top.mpr ⟨hM₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hC₀ hH)⟩
  have hG₀ : G₀ < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
      (ENNReal.mul_lt_top hL₀ hD₀),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
      (ENNReal.mul_lt_top hL₀ hB₀)⟩
  refine ⟨ENNReal.ofReal ((ε ^ (2*m))⁻¹) * G₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG₀, ?_⟩
  intro n a u j Z hZ hFit hZH hRate f
  let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l ξ => v (l,ξ))
  let C₁ (i : ReducedCoefficient) := normalizedCylinderCoefficient s (coefficientTail P s Z i)
  have hC₁ (i : ReducedCoefficient) :
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => C₁ i (l,ξ))) 1 phaseFrequencyMeasure ≤ C₀ * H := by
    have hMeas (l : ℤ) : Measurable (fun ξ => C₁ i (l,ξ)) :=
      (Lp.stronglyMeasurable (C₁ i)).measurable.comp (measurable_const.prodMk measurable_id)
    refine (eLpNorm_rescaled_L1_le_modeSourceNorm (abs_le.mpr ⟨by linarith, hε₁⟩) m hMeas).trans ?_
    refine (hTail i Z (hZ.trans (Finset.inf'_le _ (Finset.mem_univ i))) hFit hZH).trans ?_
    exact mul_le_mul_left (Finset.single_le_sum (f := C) (fun _ _ => bot_le) (Finset.mem_univ i)) _
  have hPrice (i : ReducedCoefficient) (v : RateSource) {V : ℝ≥0∞}
      (hV : N (accelerationToCylinder s v) ≤ V) :
      N (accelerationToCylinder s (applyCoefficient P s Z i v)) ≤ L * V := by
    let w := accelerationToCylinder s v
    have hF : ‖(reducedCoefficient c i 0 : ℂ)‖ₑ ≤ M₀ :=
      Finset.single_le_sum (f := fun k => ‖(reducedCoefficient c k 0 : ℂ)‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    simp only [applyCoefficient,map_add,map_smul,accelerationToCylinder_multiplyCoefficient]
    refine (carrierRescaledNorm_add_le ε m _ _).trans (add_le_add ?_ ?_)
      |>.trans_eq (show M₀ * V + ENNReal.ofReal ((2 : ℝ)^m) * ((C₀ * H) * V) = L * V from by
        dsimp only [L]
        ring)
    · rw [carrierRescaledNorm_smul_l2]
      exact mul_le_mul' hF hV
    · exact (eLpNorm_cylinderRescaledMode_convolution_le ε m (C₁ i) w).trans
        (mul_le_mul_right (mul_le_mul' (hC₁ i) hV) _)
  have hP (k l : ReducedRate) :
      N (accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))) ≤ B := by
    let v := u (.inr k)
    let w := u (.inr l)
    let F := carrierCutJetDensity n v
    let W := carrierCutJetDensity n w
    have hm (t : CylinderL2) := carrierCutJetDensity_measurable n t
    have hN (t : CylinderL2) :
        carrierRescaledNorm ε m (carrierCutJetDensity n t) ≤
          carrierRescaledNorm ε (m+1) (fun l ξ => cylinderCut n t (l,ξ)) := by
      have he : cylinderRescaledMode ε m (carrierCutJetDensity n t) =ᵐ[phaseFrequencyMeasure]
          cylinderRescaledMode ε m (fun l ξ => cylinderCut n t (l,ξ)) :=
        (carrierCutJetDensity_ae n t).mono fun p hp => by simp only [cylinderRescaledMode, hp]
      refine (eLpNorm_congr_ae he).le.trans ?_
      exact carrierRescaledNorm_order_mono_density ε (Nat.le_succ m)
        (measurable_cylinderL2Density (cylinderCut n t))
    have hv := (hN v).trans (hRate k)
    have hw := (hN w).trans (hRate l)
    have hf₁ := (hL F (hm v)).trans (mul_le_mul_right hv _)
    have hw₁ := (hL W (hm w)).trans (mul_le_mul_right hw _)
    have hEq : N (accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))) =
        carrierRescaledNorm ε m (normalizedModeProduct F W) := by
      apply eLpNorm_congr_ae
      filter_upwards [accelerationToCylinder_rateProductL2_cut_ae s n v w] with p hp
      exact congrArg (fun z : ℂ => (((1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m : ℝ) : ℂ) * z) hp
    rw [hEq]
    refine (carrierRescaledNorm_normalizedModeProduct_le ε m (hm v) (hm w)
      (hf₁.trans_lt (ENNReal.mul_lt_top hK₀ hE)) (hw.trans_lt hE)).trans ?_
    exact mul_le_mul_right (add_le_add (mul_le_mul' hf₁ hw) (mul_le_mul' hw₁ hv)) _
  have hD (i : Axis) (b : Index) : N (accelerationToCylinder s (sourceRateDerivative s n Q u i (b,j))) ≤ D := by
    simp only [sourceRateDerivative, accelerationToCylinder_cutToRate, cylinderCut_cutDerivative]
    have h := eLpNorm_cylinderRescaledMode_cutDerivative_le hε Q m n i (cylinderCut n (u (.inr (b,j))))
    rw [cutDerivative_cut_eq] at h
    exact h.trans (mul_le_mul' (by gcongr; linarith) (hRate (b,j)))
  have hf : N f ≤ G₀ := by
    simp only [f,cylinderReducedAcceleration,map_add,map_sum]
    refine (carrierRescaledNorm_add_le ε m _ _).trans (add_le_add ?_ ?_)
    · refine (carrierRescaledNorm_sum_le ε m _ _).trans ?_
      calc
        _ ≤ ∑ _i : Axis, ∑ _b : Index, L * D := Finset.sum_le_sum fun i _ =>
          (carrierRescaledNorm_sum_le ε m _ _).trans
            (Finset.sum_le_sum fun b _ => hPrice _ _ (hD i b))
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_assoc]
    · refine (carrierRescaledNorm_sum_le ε m _ _).trans ?_
      calc
        _ ≤ ∑ _k : ReducedRate, ∑ _l : ReducedRate, L * B := Finset.sum_le_sum fun k _ =>
          (carrierRescaledNorm_sum_le ε m _ _).trans
            (Finset.sum_le_sum fun l _ => hPrice _ _ (hP k l))
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_assoc]
  exact (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ m 2 (measurable_cylinderL2Density f)).trans
    (mul_le_mul_right hf _)

private theorem ordinaryCylinder_eq_rescaled_one (m : ℕ) (f : ModeDensity) :
    cylinderWeightedMode m f = cylinderRescaledMode 1 m f := by
  funext p
  simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul]

/-- The fixed entrance divergence needs only the lifted derivative price at a
fixed carrier. It uses no smallness hypothesis and is uniform in the cutoff. -/
theorem exists_flatSource_ordinary_bound_with_entrance {c : Constants}
    (P : ReducedTaylorData c) (s m : ℕ) (hm : 2 ≤ m) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (Q : ℝ) {H E E₀ : ℝ≥0∞},
    H < ∞ → E < ∞ → E₀ < ∞ →
    ∃ G : ℝ≥0∞, G < ∞ ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (v₀ : ReducedRate → CylinderL2) (j : ReducedComponent),
    let Z := configurationSources s n a u
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let g := (∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))) -
      (∑ i : Axis, cylinderCutDerivative Q n i (v₀ (i.succ,j)))
    H ≤ δ → P.Fits s Z →
    (∀ k, modeSourceNorm (2*m) 1 (sourceDensity s (Z k)) ≤ H) →
    (∀ k, eLpNorm (cylinderWeightedMode (m+1) (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)))
      2 phaseFrequencyMeasure ≤ E) →
    (∀ k, eLpNorm (cylinderWeightedMode (m+1) (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure ≤ E₀) →
    eLpNorm (cylinderWeightedMode m (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G ∧
    eLpNorm (cylinderWeightedMode m (fun l k => (f-g) (l,k))) 2 phaseFrequencyMeasure ≤ G := by
  obtain ⟨δ,hδ,hA⟩ := exists_cylinderReducedAcceleration_ordinary_of_high_uniformRadius P s m hm
  refine ⟨δ,hδ,?_⟩
  intro Q H E E₀ hH hE hE₀
  obtain ⟨B,hB,hAcc⟩ := hA (ε := 1) (by norm_num) le_rfl Q hH hE
  let D := ENNReal.ofReal (1+|Q|)
  let C := (Fintype.card Axis : ℝ≥0∞)
  let G := B + (C*(D*E) + C*(D*E₀))
  have hD : D < ∞ := ENNReal.ofReal_lt_top
  have hC : C < ∞ := ENNReal.natCast_lt_top _
  have hG : G < ∞ := ENNReal.add_lt_top.mpr ⟨hB, ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hC (ENNReal.mul_lt_top hD hE),
    ENNReal.mul_lt_top hC (ENNReal.mul_lt_top hD hE₀)⟩⟩
  refine ⟨G,hG,?_⟩
  intro n a u v₀ j Z f g hZ hFit hCfg hV hV₀
  simp only [ordinaryCylinder_eq_rescaled_one] at hV hV₀ ⊢
  let N (w : CylinderL2) := carrierRescaledNorm 1 m (fun l k => w (l,k))
  have hf : N f ≤ B := by
    simpa only [ordinaryCylinder_eq_rescaled_one] using hAcc n a u j hZ hFit hCfg hV
  have hSum (v : Axis → CylinderL2) {E' : ℝ≥0∞}
      (hV' : ∀ i, carrierRescaledNorm 1 (m+1) (fun l k => v i (l,k)) ≤ E') :
      N (∑ i, cylinderCutDerivative Q n i (v i)) ≤ C*(D*E') := by
    refine (carrierRescaledNorm_sum_le 1 m _ _).trans ?_
    calc
      _ ≤ ∑ _ : Axis, D*E' := Finset.sum_le_sum fun i _ => by
        have h := eLpNorm_cylinderRescaledMode_cutDerivative_le (ε := 1) (by norm_num) Q m n i (v i)
        simp only [inv_one] at h
        exact h.trans (mul_le_mul_right (hV' i) _)
      _ = _ := by simp [C, Finset.sum_const, nsmul_eq_mul]
  have hSub (v w : CylinderL2) : N (v-w) ≤ N v + N w := by
    rw [sub_eq_add_neg]
    exact (carrierRescaledNorm_add_le 1 m _ _).trans (by rw [carrierRescaledNorm_neg])
  have hg : N g ≤ C*(D*E) + C*(D*E₀) := by
    refine (hSub _ _).trans (add_le_add ?_ ?_)
    · have he : (∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))) =
          ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (u (.inr (i.succ,j)))) :=
        Finset.sum_congr rfl fun i _ => (cutDerivative_cut_eq Q n i _).symm
      rw [he]
      exact hSum (fun i => cylinderCut n (u (.inr (i.succ,j)))) (fun i => hV (i.succ,j))
    · exact hSum (fun i => v₀ (i.succ,j)) (fun i => hV₀ (i.succ,j))
  exact ⟨hf.trans le_self_add, (hSub f g).trans (add_le_add hf hg)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
