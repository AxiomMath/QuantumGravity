import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCoefficientDerivativePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierFullMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart

/-! The actual lifted coefficient matrices meet the ordinary cylinder
energy hypotheses on a fixed small harmonic source ball. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private zero_cylinderL1_reality zero_cylinderDerivativeDensity_ae from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalEnergy
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

private theorem carrierRateBlock_property {E : Type*} [Zero E]
    (p : E → Prop) (h₀ : p 0) {A : Index → Index → E}
    (h : ∀ b k, p (A b k)) (b k : ReducedState) : p (carrierRateBlock A b k) := by
  rcases b with j | ⟨i,j⟩ <;> rcases k with l | ⟨k,l⟩
  · exact h₀
  · exact h₀
  · exact h₀
  · by_cases hl : l = j
    · simpa only [carrierRateBlock, ite_eq_left hl] using h i k
    · simpa only [carrierRateBlock, ite_eq_right hl] using h₀

private theorem cylinderL1_mirror_ae (g : CylinderL1)
    (h : ModeConjugateSymmetric (fun l k => g (l,k))) :
    (fun p => g (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (g p) := by
  exact cylinder_ae_of_mode
    (fun l => (Lp.stronglyMeasurable g).measurable.comp
      (measurable_const.prodMk measurable_neg))
    (fun l => (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp ((Lp.stronglyMeasurable g).measurable.comp
      (measurable_const.prodMk measurable_id))) h

set_option maxRecDepth 4500 in
set_option maxHeartbeats 3500000 in
/-- Fixed harmonic neighborhoods provide positivity, symmetry, Fourier
reality and uniform first coefficient derivative prices for the full
time and spatial matrices. -/
theorem exists_carrierFullMatrix_stability_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (hs : 0 < s) :
    ∃ δ > 0, ∀ (Q R : ℝ), 0 ≤ R → ∃ C U : ℝ, 0 ≤ C ∧ 0 ≤ U ∧
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1)
        (u : ℝ → CylinderReducedState) (t : ℝ),
        let Z τ := configurationSources s n a (u τ)
        let A τ i := carrierRateBlock (cylinderUndividedSpaceTail P M s (Z τ) i)
        let B τ := carrierRateBlock (cylinderUndividedTimeTail P M s (Z τ))
        let K i := carrierRateBlock (cylinderUndividedSpaceFlat i)
        ‖Z t‖ < δ → P.Fits s (Z t) → M.Fits s (Z t) →
        (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
        (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
        (u t).FourierReal → (u t).MetricSymmetric →
        (∀ j, HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0,j))) t) →
        (∀ j, ‖cylinderCutToSource s n (Or.inl rfl) (u t (.inr (0,j)))‖ ≤ R) →
        (∑ b, ∑ k, ‖B t b k‖) ≤ 1 / 2 ∧
        (∀ b k, B t b k = B t k b) ∧
        (∀ b k, (fun p => B t b k (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (B t b k p)) ∧
        (∀ i b k, A t i b k = A t i k b) ∧
        (∀ i b k, (fun p => A t i b k (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (A t i b k p)) ∧
        (∑ i, ∑ j, ∑ b, (|K i j b| + ‖A t i j b‖)) ≤ U ∧
        ∃ (dA : Axis → ReducedState → ReducedState → CylinderL1)
          (dB : ReducedState → ReducedState → CylinderL1),
          (∀ i b k, ⇑(dA i b k) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (A t i b k)) ∧
          (∀ b k, HasDerivAt (fun τ => B τ b k) (dB b k) t) ∧
          (∑ b, ∑ k, ‖dB b k‖) + (∑ i, ∑ b, ∑ k, ‖dA i b k‖) ≤ C := by
  let N := (Fintype.card ReducedState : ℝ)
  let η := (8 * (N^2 + 1))⁻¹
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ₀,hδ₀,hRows⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s hη
  obtain ⟨δt,Lt,hδt,hLt,hTime⟩ := exists_cylinderUndividedCoefficient_time_derivative_le P M s
  obtain ⟨δx,Lx,hδx,hLx,hSpace⟩ := exists_cylinderUndividedSpaceTail_derivative_le P M s hs
  refine ⟨min δ₀ (min δt δx),lt_min hδ₀ (lt_min hδt hδx),?_⟩
  intro Q R hR
  let C := N^2 * (Lt * R) + (Fintype.card Axis : ℝ) * N^2 * (Lx * (1 + |Q|))
  let U := ∑ i : Axis, ∑ b : ReducedState, ∑ k : ReducedState,
    (|carrierRateBlock (cylinderUndividedSpaceFlat i) b k| + η)
  refine ⟨C,U,by dsimp only [C]; positivity,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) hη.le, ?_⟩
  intro n a u t Z A B K hz hp hm ha has hu hus hv hV
  obtain ⟨_,hT,hA,_⟩ := hRows (Z t) (hz.trans_le (min_le_left ..))
  have hT' (b k : Index) : ‖cylinderUndividedTimeTail P M s (Z t) b k‖ ≤ 4 * η :=
    (Finset.single_le_sum (f := fun k => ‖cylinderUndividedTimeTail P M s (Z t) b k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (hT b)
  have hSmall (b k : ReducedState) : ‖B t b k‖ ≤ 4 * η :=
    carrierRateBlock_property (fun y : CylinderL1 => ‖y‖ ≤ 4 * η)
      (by simpa only [norm_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hη.le) hT' b k
  have hSmall' : (∑ b, ∑ k, ‖B t b k‖) ≤ 1/2 := by
    calc
      _ ≤ ∑ _b : ReducedState, ∑ _k : ReducedState, 4 * η :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => hSmall b k
      _ = N^2 * (4 * η) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
      _ ≤ _ := by
        have h : 0 < 8 * (N^2+1) := by positivity
        rw [show N^2 * (4 * η) = (4*N^2) / (8*(N^2+1)) by dsimp only [η, div_eq_mul_inv]; ring]
        exact (div_le_iff₀ h).mpr (by ring_nf; linarith)
  have hzReal := modeConjugateSymmetric_configurationSources s n a ha (u t) hu
  let z θ x := reachedConfigurationReadout s n 0 θ x a (u t)
  have hzP θ x k := reducedTaylor_readout_mem_eball_of_fits P s (Z t) hp 0 θ x k
  have hzM := reachedConfigurationReadout_mem_mass_eball M s n a (u t) hm 0
  have hTS := cylinderUndividedTimeTail_symm P M s hp hm z
    (fun θ x j => evalMode_eq_ofReal_re (hzReal j) θ x) hzP hzM
    (reachedConfigurationReadout_reducedInverse_symm s n a (u t) has hus 0)
  have hReal := cylinderUndividedCoefficient_reality P M s 0 (Z t) hp hm hzReal hzP hzM
  let real (f : CylinderL1) := ModeConjugateSymmetric (fun l ξ => f (l,ξ))
  have hTR (b k : Index) : real (cylinderUndividedTimeTail P M s (Z t) b k) := by
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hReal none
    · exact zero_cylinderL1_reality
    · exact zero_cylinderL1_reality
    · exact hReal (some (.inl (_,_)))
  have hAR (i : Axis) (b k : Index) : real (cylinderUndividedSpaceTail P M s (Z t) i b k) := by
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hReal (some (.inl (i,0)))
    · exact hReal (some (.inl (i,_)))
    · exact hReal (some (.inl (i,_)))
    · exact zero_cylinderL1_reality
  refine ⟨hSmall',carrierRateBlock_symm hTS,fun b k =>
    cylinderL1_mirror_ae _ (carrierRateBlock_property real zero_cylinderL1_reality hTR b k),
    fun i => carrierRateBlock_symm (cylinderUndividedSpaceTail_symm P M s (Z t) i),
    fun i b k => cylinderL1_mirror_ae _ (carrierRateBlock_property real zero_cylinderL1_reality (hAR i) b k),
    ?_,?_⟩
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ =>
      add_le_add le_rfl (carrierRateBlock_property (fun x : CylinderL1 => ‖x‖ ≤ η)
        (by simpa only [norm_zero] using hη.le) (hA i) b k)
  let V (j : ReducedComponent) := cylinderCutToSource s n (Or.inl rfl) (u t (.inr (0,j)))
  have hZt : HasDerivAt Z V t := hasDerivAt_pi.mpr fun j =>
    hasDerivAt_configurationSources_component s n a u j t _ (hv j)
  have hV' : ‖V‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr hV
  have hTbound := hTime Z t V (hz.trans_le ((min_le_right ..).trans (min_le_left ..))) hZt
  have hTimeBase (b k : Index) : ∃ d : CylinderL1,
      HasDerivAt (fun τ => cylinderUndividedTimeTail P M s (Z τ) b k) d t ∧ ‖d‖ ≤ Lt * R := by
    have h₀ : ∃ d : CylinderL1, HasDerivAt (fun _ : ℝ => (0 : CylinderL1)) d t ∧ ‖d‖ ≤ Lt * R :=
      ⟨0,hasDerivAt_const _ _,by simpa only [norm_zero] using mul_nonneg hLt.le hR⟩
    have hq (q : Option ReducedCoefficient) : ∃ d : CylinderL1,
        HasDerivAt (fun τ => cylinderUndividedCoefficient P M s (Z τ) q) d t ∧ ‖d‖ ≤ Lt*R :=
      (hTbound q).imp fun d h => ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hV' hLt.le)⟩
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hq none
    · exact h₀
    · exact h₀
    · exact hq (some (.inl (_,_)))
  choose dA hdA hAd using hSpace (Z t)
    (hz.trans_le ((min_le_right ..).trans (min_le_right ..))) Q
  choose dB hdB hBd using hTimeBase
  refine ⟨fun i => carrierRateBlock (dA i),carrierRateBlock dB,?_,?_,?_⟩
  · intro i b k
    rcases b with j | ⟨b,j⟩ <;> rcases k with l | ⟨k,l⟩
    · exact zero_cylinderDerivativeDensity_ae Q i
    · exact zero_cylinderDerivativeDensity_ae Q i
    · exact zero_cylinderDerivativeDensity_ae Q i
    · by_cases hl : l = j
      · simpa only [A,carrierRateBlock,ite_eq_left hl] using hdA i b k
      · simpa only [A,carrierRateBlock,ite_eq_right hl] using zero_cylinderDerivativeDensity_ae Q i
  · intro b k
    rcases b with j | ⟨b,j⟩ <;> rcases k with l | ⟨k,l⟩
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · by_cases hl : l = j
      · simpa only [B,carrierRateBlock,ite_eq_left hl] using hdB b k
      · simpa only [B,carrierRateBlock,ite_eq_right hl] using hasDerivAt_const t (0 : CylinderL1)
  have hNd (b k : ReducedState) : ‖carrierRateBlock dB b k‖ ≤ Lt*R :=
    carrierRateBlock_property (fun y : CylinderL1 => ‖y‖ ≤ Lt*R)
      (by simpa only [norm_zero] using mul_nonneg hLt.le hR) hBd b k
  have hNa (i : Axis) (b k : ReducedState) : ‖carrierRateBlock (dA i) b k‖ ≤ Lx*(1+|Q|) :=
    carrierRateBlock_property (fun y : CylinderL1 => ‖y‖ ≤ Lx*(1+|Q|))
      (by simpa only [norm_zero] using mul_nonneg hLx.le (by positivity : 0 ≤ 1+|Q|)) (hAd i) b k
  calc
    _ ≤ (∑ _b : ReducedState, ∑ _k : ReducedState, Lt*R) +
        ∑ _i : Axis, ∑ _b : ReducedState, ∑ _k : ReducedState, Lx*(1+|Q|) :=
      add_le_add (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => hNd b k)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => hNa i b k)
    _ = C := by simp only [C,N,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
