import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeWord
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCommutatorLimit

/-! The physical L² bounds for lower-order envelope jets of the
actual time rate, using the ninth-order projected word maximum. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutJet_support cutJetMeasure from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutJets
open private exists_integrable_carrierReachedJet_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets

private local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
open private cylinderCut_norm_apply from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock

theorem exists_cylinderRescaledCutJet_eq_of_le (ε : ℝ) (n : ℕ) {d m : ℕ} (hd : d ≤ m)
    (I : Fin d → Option Index) :
    ∃ K : Fin m → Option Index, ∀ v, cylinderRescaledCutJet ε I n v = cylinderRescaledCutJet ε K n v := by
  induction m, hd using Nat.le_induction with
  | base => exact ⟨I,fun _ => rfl⟩
  | succ m _ ih =>
    obtain ⟨K,hK⟩ := ih
    exact ⟨Fin.snoc K none,fun v => (hK v).trans (cylinderRescaledCutJet_snoc_none ε K n v).symm⟩

theorem cylinderRescaledCutJet_cut_cross (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (m n : ℕ)
    (v : CylinderL2) :
    cylinderRescaledCutJet ε I m (cylinderCut n v) = cylinderCut m (cylinderRescaledCutJet ε I n v) := by
  apply Lp.ext
  filter_upwards [cylinderRescaledCutJet_ae ε I m (cylinderCut n v),cylinderCut_ae n v,
    cylinderCut_ae m (cylinderRescaledCutJet ε I n v),cylinderRescaledCutJet_ae ε I n v]
    with p hI hn hm hJ
  by_cases hpm : p ∈ cylinderCutSet m <;> by_cases hpn : p ∈ cylinderCutSet n <;>
    simp [hI,hn,hm,hJ,hpm,hpn,cylinderEnvelopeDifferentiated]

/-- A further temporary approximation cutoff on the time rate cannot
increase any of its physical ordinary jets through order nine. -/
theorem eLpNorm_carrierCutOrderedJet_le_timeWordMax (ε : ℝ) (n m : ℕ)
    (v : Index → CylinderL2) (a : Index) {d : ℕ} (hd : d ≤ 9) (I : Fin d → Index) :
    eLpNorm (carrierReachedOrderedJet (carrierCutJetModes m) ε
      (carrierCutJetDensity m (cylinderCut n (v a))) d I) 2 cutJetMeasure ≤
      ENNReal.ofReal (cylinderRescaledCutJetMax ε n 9 v) := by
  let w := cylinderCut n (v a)
  have hParseval : eLpNorm (carrierReachedOrderedJet (carrierCutJetModes m) ε
      (carrierCutJetDensity m w) d I) 2 cutJetMeasure ≤
      ‖cylinderRescaledCutJet ε (some ∘ I) m w‖ₑ := by
    let f := cylinderEnvelopeDifferentiated ε (some ∘ I) (carrierCutJetDensity m w)
    let J := carrierCutJetModes m
    have hm := cylinderEnvelopeDifferentiated_measurable ε (some ∘ I) (carrierCutJetDensity_measurable m w)
    have h₁ := exists_integrable_carrierReachedJet_mode J f
      (carrierCutJet_sourcePrices_finite m w ε 1 (some ∘ I)).1
    let u (p : CarrierPhase × Space3) := carrierPhaseReadout J f p.1 p.2
    have hu := continuous_carrierPhaseReadout J f h₁
    change eLpNorm (fun p => (u p).re) 2 cutJetMeasure ≤ _
    refine (eLpNorm_mono (Complex.continuous_re.comp hu).aestronglyMeasurable
      (fun p => Complex.abs_re_le_norm (u p))).trans ?_
    change eLpNorm u 2 cutJetMeasure ≤ _
    rw [show eLpNorm u 2 cutJetMeasure = _ from eLpNorm_carrierPhaseReadout_eq J f
      (cutJet_support m w ε (some ∘ I)) hm h₁ (fun l _ => carrierCutJet_mode_memLp m w ε _ l),Lp.enorm_def]
    refine (eLpNorm_congr_ae ?_).le
    filter_upwards [cylinderRescaledCutJet_ae ε (some ∘ I) m w] with p hp
    rw [hp]
    by_cases hcut : p ∈ cylinderCutSet m <;> simp [f,hcut,carrierCutJetDensity,cylinderEnvelopeDifferentiated]
  refine hParseval.trans ?_
  rw [cylinderRescaledCutJet_cut_cross]
  obtain ⟨W,hW⟩ := exists_cylinderRescaledCutJet_eq_of_le ε n hd (some ∘ I)
  rw [hW,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact (cylinderCut_norm_apply m _).trans (norm_cylinderRescaledCutJet_le_max ε n 9 v W a)

end QG.Scalar.Geometry.AuxiliaryPrice
