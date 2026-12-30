import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighJetSplit
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeWord
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

/-! The exact top time-block commutator controlled by one physical
coefficient derivative and the true projected time rate. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open private carrierRescaledEnvelopeJet_eq_ordered from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
open private exists_weightedEnvelopeJet_Lp carrierRescaledEnvelopeJet_extract
  cylinderEnvelopeDifferentiated_snoc from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutator
open private carrierCutRescaledNorm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
open private eLpNorm_cylinderMode_L1_eq eLpNorm_cylinderMode_L2_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private measurable_cylinderL2_density from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
open private eLpNorm_cylinderRescaledMode_sq_eq_frequency_jets from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz

private local instance : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

private theorem eLpNorm_cylinderConvolutionRaw_eq_normalized
    (v w : CylinderL2) (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :
    eLpNorm (cylinderConvolutionRaw v w) 2 phaseFrequencyMeasure =
      ‖(auxFourierNormalization : ℂ)‖ₑ⁻¹ *
        eLpNorm (fun p : PhaseFrequency =>
          normalizedModeProduct (fun l ξ => v (l,ξ)) (fun l ξ => w (l,ξ)) p.1 p.2)
          2 phaseFrequencyMeasure := by
  let N := (auxFourierNormalization : ℂ)
  have hn : ‖N‖ₑ ≠ 0 := enorm_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by
    dsimp [N,auxFourierNormalization]
    positivity))
  have he := cylinderConvolutionRaw_ae_modeProduct
    (f := fun l ξ => v (l,ξ)) (g := fun l ξ => w (l,ξ))
    (by simpa only [Prod.eta] using (Lp.stronglyMeasurable v).measurable)
    (by simpa only [Prod.eta] using (Lp.stronglyMeasurable w).measurable)
    (by simpa only [Prod.eta] using hv) (by simpa only [Prod.eta] using Lp.memLp w)
  have hN : (fun p : PhaseFrequency => normalizedModeProduct (fun l ξ => v (l,ξ))
      (fun l ξ => w (l,ξ)) p.1 p.2) =ᵐ[phaseFrequencyMeasure] N • cylinderConvolutionRaw v w :=
    he.mono fun p hp => by simp only [normalizedModeProduct,Pi.smul_apply,smul_eq_mul,N,hp]
  rw [eLpNorm_congr_ae hN,eLpNorm_const_smul,← mul_assoc,ENNReal.inv_mul_cancel hn enorm_ne_top,one_mul]

/-- The actual time-block commutator has the physical one-sided tame
price through order ten. The higher ordinary coefficient norm supplies
the approximation and Leibniz justifications and stays outside the price. -/
theorem enorm_cylinderRescaledCutJet_top_orderFortyFour_time_commutator_le (n : ℕ)
    (B : CylinderL1) (b : CylinderL2) (hb : ⇑b =ᵐ[phaseFrequencyMeasure] ⇑B)
    (w : Index → CylinderL2) (z : Index) {ε : ℝ} (hε : |ε| ≤ 1)
    {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ 44) (I : Fin d → Index)
    {Bb Bw : ℝ} (hBb : 0 ≤ Bb) (hBw : 0 ≤ Bw)
    (hblow : ∀ a t x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
      (fun l ξ => b (l,ξ))) t x).re‖ ≤ Bb)
    (hwlow : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n (w z) (l,ξ)) t x).re‖ ≤ Bw)
    (hbr : ModeConjugateSymmetric (fun l ξ => b (l,ξ)))
    (hwr : ModeConjugateSymmetric (fun l ξ => cylinderCut n (w z) (l,ξ)))
    (hbH : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => b (l,ξ))) 2 phaseFrequencyMeasure < ∞)
    (hbO : eLpNorm (cylinderWeightedMode 43 (fun l ξ => b (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
    let J := cylinderRescaledCutJet ε (some ∘ I) n
    let Eb := (eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => b (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := cylinderRescaledCutJetMax ε n 43 w
    let m := d-1
    ‖J (cylinderTimePerturbation n B (w z)) - cylinderTimePerturbation n B (J (w z))‖ₑ ≤
      (2 : ℝ≥0∞)^d * (‖(auxFourierNormalization : ℂ)‖ₑ⁻¹ *
        ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (m : ℝ)) * (m : ℝ)^2))) *
          (Bb * Ew + Eb * Bw))) := by
  classical
  intro J Eb Ew m
  let P := cylinderCut n
  let v := P (w z)
  let f : ModeDensity := fun l ξ => b (l,ξ)
  let g : ModeDensity := fun l ξ => v (l,ξ)
  let T (S : Finset (Fin d)) := cylinderConvolutionRaw
    (fun p => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
    (fun p => carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g p.1 p.2)
  let D := ‖(auxFourierNormalization : ℂ)‖ₑ⁻¹ *
    ENNReal.ofReal ((max 1 (Real.exp (Real.log (2 * (m : ℝ)) * (m : ℝ)^2))) * (Bb * Ew + Eb * Bw))
  have hvO : eLpNorm (cylinderWeightedMode 43 g) 2 phaseFrequencyMeasure < ∞ := by
    have hweight : cylinderWeightedMode 43 g = cylinderRescaledMode 1 43 g := by
      funext p
      simp [cylinderRescaledMode,cylinderWeightedMode]
    rw [hweight]
    exact carrierCutRescaledNorm_lt_top n (w z) 1 43
  have hF (S : Finset (Fin d)) : modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S f) < ∞ := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    let W (i : Fin S.card) := some (I (S.equivFin.symm i))
    have hcard : S.card ≤ d := by simpa using Finset.card_le_univ S
    obtain ⟨u,hu,hL,_⟩ := exists_weightedEnvelopeJet_Lp hε (by omega) W b hbO
    rw [← eLpNorm_cylinderMode_L1_eq _ (cylinderEnvelopeDifferentiated_measurable ε W
      (measurable_cylinderL2_density b)),eLpNorm_congr_ae hu.symm]
    exact hL.eLpNorm_lt_top
  have hG (S : Finset (Fin d)) :
      MemLp (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S g p.1 p.2) 2 phaseFrequencyMeasure := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    let W (i : Fin S.card) := some (I (S.equivFin.symm i))
    have hcard : S.card ≤ d := by simpa using Finset.card_le_univ S
    obtain ⟨u,hu,_,_⟩ := exists_weightedEnvelopeJet_Lp hε (by omega) W v hvO
    exact (Lp.memLp u).ae_eq hu
  have hSingle (S : Finset (Fin d)) (hS : S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅) :
      eLpNorm (T S) 2 phaseFrequencyMeasure ≤ D := by
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    let U := S.erase a
    let V := Finset.univ \ S
    let M (i : Fin U.card) := I (U.equivFin.symm i)
    let N (i : Fin V.card) := I (V.equivFin.symm i)
    have hcard : S.card ≤ d := by simpa using Finset.card_le_univ S
    have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    have hU : U.card = S.card-1 := Finset.card_erase_of_mem ha
    have hV : V.card = d-S.card := by
      simp only [V,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin]
    have hcards : U.card + V.card = m := by dsimp only [m]; omega
    obtain ⟨b₁,hb₁,hb₁L,hb₁O⟩ := exists_weightedEnvelopeJet_Lp hε
      (by decide : 6+1 ≤ 2*43) (fun _ : Fin 1 => some (I a)) b hbO
    obtain ⟨bM,hbM,hbML,_⟩ := exists_weightedEnvelopeJet_Lp hε
      (by omega) (some ∘ Fin.snoc M (I a)) b hbO
    obtain ⟨vN,hvN,_,_⟩ := exists_weightedEnvelopeJet_Lp hε (by omega) (some ∘ N) v hvO
    have hb₁Sup t x : ‖(evalMode 0 (fun l ξ => b₁ (l,ξ)) t x).re‖ ≤ Bb := by
      rw [evalMode_congr_ae 0 t x (cylinder_ae_section hb₁)]
      exact hblow (I a) t x
    have hbound := eLpNorm_normalizedModeProduct_time_split_orderFortyFour_le n b b₁ bM vN w z ε
      (show U.card + V.card ≤ 43 by dsimp only [m] at hcards; omega) hBb hBw
      (I a) M N hb₁ hbM hvN hb₁L hbML hb₁O hb₁Sup hwlow hbr hwr hbH
    have hfirst : carrierRescaledEnvelopeJet ε I S f =
        cylinderEnvelopeDifferentiated ε (some ∘ Fin.snoc M (I a)) f := by
      rw [carrierRescaledEnvelopeJet_extract ε I S ha,carrierRescaledEnvelopeJet_eq_ordered,
        cylinderEnvelopeDifferentiated_snoc]
      rfl
    have hsecond : carrierRescaledEnvelopeJet ε I V g = cylinderEnvelopeDifferentiated ε (some ∘ N) g :=
      carrierRescaledEnvelopeJet_eq_ordered ε I V g
    have he : T S = cylinderConvolutionRaw bM vN := by
      unfold T
      exact convolution_congr _
        ((EventuallyEq.of_eq (congrArg (fun u : ModeDensity => fun p : PhaseFrequency => u p.1 p.2) hfirst)).trans hbM.symm)
        ((EventuallyEq.of_eq (congrArg (fun u : ModeDensity => fun p : PhaseFrequency => u p.1 p.2) hsecond)).trans hvN.symm)
    rw [he,eLpNorm_cylinderConvolutionRaw_eq_normalized bM vN hbML]
    exact mul_le_mul' le_rfl (by simpa only [D,hcards] using hbound)
  have hRaw := carrierRescaledEnvelopeJet_convolutionRaw_commutator_ae ε I
    (measurable_cylinderL2_density b) (measurable_cylinderL2_density v) hF hG
  have hProj := cylinderRescaledCutJet_commutator_ae ε (some ∘ I) n B v (cylinderCut_idem n (w z))
  have hBase : cylinderConvolutionRaw b v = cylinderConvolutionRaw B v := convolution_congr _ hb EventuallyEq.rfl
  have hLead : cylinderConvolutionRaw b (fun p : PhaseFrequency =>
      cylinderEnvelopeDifferentiated ε (some ∘ I) g p.1 p.2) =
      cylinderConvolutionRaw B (fun p : PhaseFrequency =>
      cylinderEnvelopeDifferentiated ε (some ∘ I) g p.1 p.2) := convolution_congr _ hb EventuallyEq.rfl
  have hEq : ⇑(J (cylinderTimePerturbation n B (w z)) - cylinderTimePerturbation n B (J (w z)) : CylinderL2)
      =ᵐ[phaseFrequencyMeasure] (cylinderCutSet n).indicator (∑ S ∈ Finset.univ.powerset.erase ∅, T S) := by
    change ⇑(J (P (cylinderConvolution B v)) - P (cylinderConvolution B (P (J (w z)))) : CylinderL2) =ᵐ[_] _
    rw [← cylinderRescaledCutJet_cut ε (some ∘ I) n (w z)]
    refine hProj.trans ?_
    filter_upwards [hRaw] with p hp
    by_cases hcut : p ∈ cylinderCutSet n
    · simp only [Set.indicator_of_mem hcut]
      rw [← hBase,← hLead]
      simpa only [T,f,g,cylinderEnvelopeDifferentiated,Function.comp_apply,carrierRescaledEnvelopeJet,
        Pi.sub_apply,Finset.prod_empty,one_mul] using hp
    · simp only [Set.indicator_of_notMem hcut]
  rw [Lp.enorm_def,eLpNorm_congr_ae hEq]
  refine (eLpNorm_indicator_le _ (cylinderCutSet_measurable n).nullMeasurableSet).trans ?_
  refine ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum hSingle)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul' _ le_rfl
  have hcards : ((Finset.univ : Finset (Fin d)).powerset.erase ∅).card ≤ 2^d := by simp
  exact_mod_cast hcards

/-- A single finite constant bounds the commutator for every word in the
exact order-44 energy, including words with identity slots. -/
theorem exists_enorm_cylinderRescaledCutJet_top_orderFortyFour_time_commutator_le :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (n : ℕ) (B : CylinderL1)
      (w : Index → CylinderL2) (z : Index) {ε : ℝ}, |ε| ≤ 1 →
      ∀ (I : Fin 44 → Option Index) {Bb Bw : ℝ}, 0 ≤ Bb → 0 ≤ Bw →
      (∀ a t x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
        (fun l ξ => B (l,ξ))) t x).re‖ ≤ Bb) →
      (∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n (w z) (l,ξ)) t x).re‖ ≤ Bw) →
      ModeConjugateSymmetric (fun l ξ => B (l,ξ)) →
      ModeConjugateSymmetric (fun l ξ => cylinderCut n (w z) (l,ξ)) →
      eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure < ∞ →
      eLpNorm (cylinderWeightedMode 43 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure < ∞ →
      let J := cylinderRescaledCutJet ε I n
      let Eb := (eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure).toReal
      ‖J (cylinderTimePerturbation n B (w z)) - cylinderTimePerturbation n B (J (w z))‖ₑ ≤
        K * ENNReal.ofReal (Bb * cylinderRescaledCutJetMax ε n 43 w + Eb * Bw) := by
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ⁻¹
  let L := max 1 (Real.exp (Real.log 86 * (43 : ℝ)^2))
  have hNorm : (auxFourierNormalization : ℝ) ≠ 0 := by
    unfold auxFourierNormalization
    positivity
  have hN : N < ∞ := ENNReal.inv_lt_top.mpr
    (pos_iff_ne_zero.mpr (enorm_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hNorm)))
  refine ⟨2^44 * N * ENNReal.ofReal L,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hN) ENNReal.ofReal_lt_top,?_⟩
  intro n B w z ε hε I Bb Bw hBb hBw hBlow hwlow hBr hwr hBH hBO J Eb
  have hBm : ∀ l, Measurable (fun ξ : Space3 => B (l,ξ)) := fun l =>
    (Lp.stronglyMeasurable B).measurable.comp (measurable_const.prodMk measurable_id)
  have hLpB : MemLp (⇑B) 2 phaseFrequencyMeasure := (eLpNorm_cylinderMode_L2_le ε 22 hBm).trans_lt hBH
  let b := hLpB.toLp (⇑B)
  have hb : ⇑b =ᵐ[phaseFrequencyMeasure] ⇑B := hLpB.coeFn_toLp
  have hEqH : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => b (l,ξ))) 2 phaseFrequencyMeasure =
      eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure :=
    eLpNorm_congr_ae (hb.mono fun p hp => by simp only [cylinderRescaledMode,hp])
  have hEqO : eLpNorm (cylinderWeightedMode 43 (fun l ξ => b (l,ξ))) 2 phaseFrequencyMeasure =
      eLpNorm (cylinderWeightedMode 43 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure :=
    eLpNorm_congr_ae (hb.mono fun p hp => by simp only [cylinderWeightedMode,hp])
  have hblow a t x : ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
      (fun l ξ => b (l,ξ))) t x).re‖ ≤ Bb := by
    have he l : cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a) (fun l ξ => b (l,ξ)) l
        =ᵐ[volume] cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a) (fun l ξ => B (l,ξ)) l :=
      (cylinder_ae_section hb l).mono fun ξ hξ => by simp only [cylinderEnvelopeDifferentiated,hξ]
    rw [evalMode_congr_ae 0 t x he]
    exact hBlow a t x
  have hbr := modeConjugateSymmetric_congr (cylinder_ae_section hb) hBr
  classical
  let S := Finset.univ.filter (fun i => (I i).isSome)
  let W (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
  have hS : S.card ≤ 44 := by simpa using Finset.card_le_univ S
  have hJ : J = cylinderRescaledCutJet ε (some ∘ W) n := cylinderRescaledCutJet_eq_selected ε I n
  rw [hJ]
  by_cases hpos : 0 < S.card
  · let m := S.card - 1
    have hm : m ≤ 43 := by dsimp [m]; omega
    have hL : max 1 (Real.exp (Real.log (2 * (m : ℝ)) * (m : ℝ)^2)) ≤ L := by
      apply max_le (le_max_left _ _)
      apply le_trans _ (le_max_right _ _)
      apply Real.exp_le_exp.mpr
      by_cases hzero : m = 0
      · simp only [hzero,Nat.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
        exact mul_nonneg (Real.log_nonneg (by norm_num)) (sq_nonneg _)
      · have hm' : (m : ℝ) ≤ 43 := by exact_mod_cast hm
        have hpos' : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.pos_of_ne_zero hzero)
        exact mul_le_mul (Real.log_le_log (by linarith) (by linarith))
          (pow_le_pow_left₀ (by positivity) hm' _) (sq_nonneg _) (Real.log_nonneg (by norm_num))
    have hEw : 0 ≤ cylinderRescaledCutJetMax ε n 43 w := (norm_nonneg _).trans
      (norm_cylinderRescaledCutJet_le_max ε n 43 w (fun _ => none) z)
    have hE : 0 ≤ Bb * cylinderRescaledCutJetMax ε n 43 w + Eb * Bw :=
      add_nonneg (mul_nonneg hBb hEw) (mul_nonneg ENNReal.toReal_nonneg hBw)
    have H := enorm_cylinderRescaledCutJet_top_orderFortyFour_time_commutator_le n B b hb w z hε hpos hS W
      hBb hBw hblow hwlow hbr hwr (hEqH.trans_lt hBH) (hEqO.trans_lt hBO)
    dsimp only at H
    rw [hEqH] at H
    calc
      _ ≤ (2 : ℝ≥0∞)^44 * (N * ENNReal.ofReal (L *
          (Bb * cylinderRescaledCutJetMax ε n 43 w + Eb * Bw))) := H.trans
        (mul_le_mul' (pow_le_pow_right' (by norm_num) hS) (mul_le_mul' le_rfl
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hL hE))))
      _ = _ := by rw [ENNReal.ofReal_mul (show 0 ≤ L from zero_le_one.trans (le_max_left _ _)),
        ← mul_assoc, ← mul_assoc]
  · have hzero : S.card = 0 := by omega
    have hCut (v : CylinderL2) : cylinderRescaledCutJet ε (some ∘ W) n v = cylinderCut n v := by
      apply Lp.ext
      filter_upwards [cylinderRescaledCutJet_ae ε (some ∘ W) n v,cylinderCut_ae n v] with p h₁ h₂
      rw [h₁,h₂]
      congr 2
      funext q
      let : IsEmpty (Fin S.card) := by rw [hzero]; infer_instance
      simp [cylinderEnvelopeDifferentiated]
    rw [hCut, hCut]
    simp [cylinderTimePerturbation,cylinderCut_idem]

end QG.Scalar.Geometry.AuxiliaryPrice
