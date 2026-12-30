import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighTopCommutator

/-! The differentiated compressed coefficient spends one derivative
on the coefficient before spending any on the differentiated rate. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRootWeight_nonneg from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution

open private carrierPositiveConvolution_comm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTameConvolution
open private cylinderConvolutionRaw_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private local instance : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private theorem norm_cylinderEnvelopeEnergySymbol_le_root (ε : ℝ) (p : PhaseFrequency)
    (i : Option Index) :
    ‖cylinderEnvelopeEnergySymbol ε i p‖ ≤ carrierRootWeight ε p := by
  apply (sq_le_sq₀ (norm_nonneg _) (carrierRootWeight_nonneg ε p)).mp
  rw [carrierRootWeight,Real.sq_sqrt (by positivity),← sum_norm_sq_cylinderEnvelopeEnergySymbol]
  exact Finset.single_le_sum (f := fun j : Option Index => ‖cylinderEnvelopeEnergySymbol ε j p‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem norm_carrierRescaledEnvelopeJet_le_root (ε : ℝ) {d : ℕ} (I : Fin d → Index)
    (S : Finset (Fin d)) (f : PhaseFrequency → ℂ) (p : PhaseFrequency) :
    ‖carrierRescaledEnvelopeJet ε I S (fun l ξ => f (l,ξ)) p.1 p.2‖ ≤
      ‖carrierRootMode ε S.card f p‖ := by
  rw [norm_carrierRootMode]
  simp only [carrierRescaledEnvelopeJet,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
    norm_cylinderEnvelopeEnergySymbol_le_root ε p (some (I j))

private theorem pow_mul_pow_le_one_sided {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {i j : ℕ} (hi : 0 < i) :
    a^i*b^j ≤ a^(i+j) + a*b^(i+j-1) := by
  rcases le_total b a with h | h
  · exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h _) (pow_nonneg ha _)).trans_eq
      (pow_add a i j).symm).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hp : a^(k+1)*b^j ≤ a*b^(k+j) := by
      rw [pow_succ',pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h _) ha)
        (pow_nonneg hb _)
    exact hp.trans (by rw [show k+1+j-1 = k+j by omega]; exact le_add_of_nonneg_left (by positivity))

set_option maxHeartbeats 1800000 in
/-- Each nonempty Leibniz subset in the projected commutator uses
one low coefficient derivative and a rate with one fewer derivative,
or uses the full coefficient price and the unweighted rate. -/
theorem eLpNorm_carrierRescaledEnvelopeJet_commutator_term_le (ε : ℝ) {d : ℕ}
    (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.Nonempty)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (cylinderConvolutionRaw
      (fun p => carrierRescaledEnvelopeJet ε I S (fun l ξ => f (l,ξ)) p.1 p.2)
      (fun p => carrierRescaledEnvelopeJet ε I (Finset.univ \ S) (fun l ξ => g (l,ξ)) p.1 p.2))
      2 phaseFrequencyMeasure ≤
      eLpNorm (carrierRootMode ε 1 f) 1 phaseFrequencyMeasure *
        eLpNorm (carrierRootMode ε (d-1) g) 2 phaseFrequencyMeasure +
      eLpNorm g 1 phaseFrequencyMeasure *
        eLpNorm (carrierRootMode ε d f) 2 phaseFrequencyMeasure := by
  let F (p : PhaseFrequency) := carrierRescaledEnvelopeJet ε I S (fun l ξ => f (l,ξ)) p.1 p.2
  let G (p : PhaseFrequency) := carrierRescaledEnvelopeJet ε I (Finset.univ \ S) (fun l ξ => g (l,ξ)) p.1 p.2
  let U := carrierRootMode ε 1 f
  let V := carrierRootMode ε (d-1) g
  let X := carrierRootMode ε d f
  let A := (fun p => ‖U p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖V p‖ₑ)
  let B := (fun p => ‖X p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖g p‖ₑ)
  have hU := carrierRootMode_measurable ε 1 hf
  have hV := carrierRootMode_measurable ε (d-1) hg
  have hX := carrierRootMode_measurable ε d hf
  have hF : Measurable F := measurable_from_prod_countable_right
    (carrierRescaledEnvelopeJet_measurable ε I S fun _ => hf.comp (measurable_const.prodMk measurable_id))
  have hG : Measurable G := measurable_from_prod_countable_right
    (carrierRescaledEnvelopeJet_measurable ε I _ fun _ => hg.comp (measurable_const.prodMk measurable_id))
  have hCards : S.card + (Finset.univ \ S).card = d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Finset.card_le_univ S)]
  have hPoint (p : PhaseFrequency) : ‖cylinderConvolutionRaw F G p‖ₑ ≤ ‖(A+B) p‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [A,B,Pi.add_apply,enorm_eq_self,lconvolution_def,neg_add_eq_sub]
    have hMeas : Measurable (fun a : PhaseFrequency => ‖U a‖ₑ * ‖V (p-a)‖ₑ) :=
      hU.enorm.mul (hV.enorm.comp (measurable_const.sub measurable_id))
    rw [← lintegral_add_left (f := fun a : PhaseFrequency => ‖U a‖ₑ * ‖V (p-a)‖ₑ)
      (μ := phaseFrequencyMeasure) hMeas (fun a => ‖X a‖ₑ * ‖g (p-a)‖ₑ)]
    apply lintegral_mono
    intro q
    have hq := (mul_le_mul (norm_carrierRescaledEnvelopeJet_le_root ε I S f q)
      (norm_carrierRescaledEnvelopeJet_le_root ε I (Finset.univ \ S) g (p-q)) (norm_nonneg _) (norm_nonneg _))
    have hPower := pow_mul_pow_le_one_sided (carrierRootWeight_nonneg ε q)
      (carrierRootWeight_nonneg ε (p-q)) (Finset.card_pos.mpr hS)
      (j := (Finset.univ \ S).card)
    rw [hCards] at hPower
    change ‖F q * G (p-q)‖ₑ ≤ ‖U q‖ₑ * ‖V (p-q)‖ₑ + ‖X q‖ₑ * ‖g (p-q)‖ₑ
    simp only [← ofReal_norm,norm_mul,U,V,X]
    rw [← ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖carrierRootMode ε S.card f q‖ * ‖carrierRootMode ε (Finset.univ \ S).card g (p-q)‖ := hq
      _ ≤ ‖carrierRootMode ε 1 f q‖ * ‖carrierRootMode ε (d-1) g (p-q)‖ +
          ‖carrierRootMode ε d f q‖ * ‖g (p-q)‖ := by
        simp only [norm_carrierRootMode,pow_one]
        convert mul_le_mul_of_nonneg_right hPower
          (mul_nonneg (norm_nonneg (f q)) (norm_nonneg (g (p-q)))) using 1 <;> ring
  change eLpNorm (cylinderConvolutionRaw F G) 2 phaseFrequencyMeasure ≤ _
  refine (eLpNorm_mono_enorm (cylinderConvolutionRaw_measurable hF hG).aestronglyMeasurable hPoint).trans
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_))
  · simpa only [A,eLpNorm_enorm _ hU.aestronglyMeasurable,eLpNorm_enorm _ hV.aestronglyMeasurable]
      using cylinderPositiveConv_L2 hU.enorm hV.enorm
  · rw [show B = (fun p => ‖g p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖X p‖ₑ) from
      carrierPositiveConvolution_comm _ _ hX.enorm hg.enorm]
    simpa only [eLpNorm_enorm _ hg.aestronglyMeasurable,eLpNorm_enorm _ hX.aestronglyMeasurable]
      using cylinderPositiveConv_L2 hg.enorm hX.enorm


open private exists_weightedEnvelopeJet_Lp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutator
open private carrierCutRescaledNorm_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
open private measurable_cylinderL2_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
open private carrierRescaledEnvelopeJet_eq_ordered from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz

set_option maxHeartbeats 3200000 in
/-- The projected space and time commutators have the same
one-sided cost on the original cutoff. Extra coefficient
integrability at fixed cutoff justifies the product expansion. -/
theorem enorm_cylinderRescaledCutJet_commutator_fixed_scale_le
    (n : ℕ) (B : CylinderL1) (b : CylinderL2)
    (hb : ⇑b =ᵐ[phaseFrequencyMeasure] ⇑B)
    (v : CylinderL2) (hv : cylinderCut n v = v)
    {ε : ℝ} (hε : |ε| ≤ 1) {d : ℕ} (I : Fin d → Index)
    (hbO : eLpNorm (cylinderWeightedMode (d+6) (fun l ξ => b (l,ξ)))
      2 phaseFrequencyMeasure < ∞) :
    let J := cylinderRescaledCutJet ε (some ∘ I) n
    ‖J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v)‖ₑ ≤
      (2 : ℝ≥0∞)^d *
      (eLpNorm (carrierRootMode ε 1 b) 1 phaseFrequencyMeasure *
        eLpNorm (carrierRootMode ε (d-1) v) 2 phaseFrequencyMeasure +
       eLpNorm v 1 phaseFrequencyMeasure *
        eLpNorm (carrierRootMode ε d b) 2 phaseFrequencyMeasure) := by
  classical
  intro J
  let P := cylinderCut n
  let f : ModeDensity := fun l ξ => b (l,ξ)
  let g : ModeDensity := fun l ξ => v (l,ξ)
  let T (S : Finset (Fin d)) : PhaseFrequency → ℂ := cylinderConvolutionRaw
    (fun p => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
    (fun p => carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g p.1 p.2)
  let D := eLpNorm (carrierRootMode ε 1 b) 1 phaseFrequencyMeasure *
      eLpNorm (carrierRootMode ε (d-1) v) 2 phaseFrequencyMeasure +
    eLpNorm v 1 phaseFrequencyMeasure * eLpNorm (carrierRootMode ε d b) 2 phaseFrequencyMeasure
  have hvO : eLpNorm (cylinderWeightedMode (d+6) g) 2 phaseFrequencyMeasure < ∞ := by
    have hweight : cylinderWeightedMode (d+6) g = cylinderRescaledMode 1 (d+6) g := by
      funext p
      simp [cylinderRescaledMode,cylinderWeightedMode]
    rw [hweight,show g = (fun l ξ => cylinderCut n v (l,ξ)) from by simp [g,hv]]
    exact carrierCutRescaledNorm_lt_top n v 1 (d+6)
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
  have hRaw := carrierRescaledEnvelopeJet_convolutionRaw_commutator_ae ε I
    (measurable_cylinderL2_density b) (measurable_cylinderL2_density v) hF hG
  have hProj := cylinderRescaledCutJet_commutator_ae ε (some ∘ I) n B v hv
  have hBase : cylinderConvolutionRaw b v = cylinderConvolutionRaw B v :=
    convolution_congr _ hb EventuallyEq.rfl
  have hLead : cylinderConvolutionRaw b (fun p : PhaseFrequency =>
      cylinderEnvelopeDifferentiated ε (some ∘ I) g p.1 p.2) =
      cylinderConvolutionRaw B (fun p : PhaseFrequency =>
      cylinderEnvelopeDifferentiated ε (some ∘ I) g p.1 p.2) := convolution_congr _ hb EventuallyEq.rfl
  have hEq : ⇑(J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v) : CylinderL2)
      =ᵐ[phaseFrequencyMeasure] (cylinderCutSet n).indicator (∑ S ∈ Finset.univ.powerset.erase ∅, T S) := by
    change ⇑(J (P (cylinderConvolution B (P v))) - P (cylinderConvolution B (P (J v))) : CylinderL2) =ᵐ[_] _
    rw [show P v = v from hv, ← cylinderRescaledCutJet_cut ε (some ∘ I) n v, hv]
    refine hProj.trans ?_
    filter_upwards [hRaw] with p hp
    by_cases hcut : p ∈ cylinderCutSet n
    · simp only [Set.indicator_of_mem hcut]
      rw [← hBase,← hLead]
      simpa only [T,f,g,cylinderEnvelopeDifferentiated,Function.comp_apply,carrierRescaledEnvelopeJet,
        Pi.sub_apply,Finset.prod_empty,one_mul] using hp
    · simp only [Set.indicator_of_notMem hcut]
  have hSingle (S : Finset (Fin d)) (hS : S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅) :
      eLpNorm (T S) 2 phaseFrequencyMeasure ≤ D :=
    eLpNorm_carrierRescaledEnvelopeJet_commutator_term_le ε I S
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
      (Lp.stronglyMeasurable b).measurable (Lp.stronglyMeasurable v).measurable
  rw [Lp.enorm_def,eLpNorm_congr_ae hEq]
  refine (eLpNorm_indicator_le _ (cylinderCutSet_measurable n).nullMeasurableSet).trans ?_
  refine ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum hSingle)).trans ?_
  change ∑ _S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, D ≤ _
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul' _ le_rfl
  have hcards : ((Finset.univ : Finset (Fin d)).powerset.erase ∅).card ≤ 2^d := by simp
  exact_mod_cast hcards

end QG.Scalar.Geometry.AuxiliaryPrice
