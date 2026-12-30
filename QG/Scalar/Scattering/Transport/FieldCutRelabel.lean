import QG.Scalar.Scattering.Transport.FieldCutTest
import QG.Scalar.Scattering.Products.FieldPhaseSymmetry
import QG.Scalar.Scattering.PhaseSpace.Invariance

/-! Closure of the scalar cut tests under momentum relabelling and bounded masks. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private cutBlocks_relabel from QG.Scalar.Scattering.Products.FieldBlockCount
open private signedPhaseRelabel_inverse from QG.Scalar.Scattering.Products.FieldPhaseSymmetry

variable {c : Constants} {g k : ℕ}

private theorem fieldCutPhase_relabel {u : ℝ → Sector k} (hu : FieldCutPhase c g u)
    (σ : Equiv.Perm (Fin k)) : FieldCutPhase c g (fun t q => u t (q ∘ σ)) := by
  obtain ⟨a, ha, haZero, haWave⟩ := hu
  let b (p : SignedPhasePartition k) (q : Shell k) := a (signedPhaseRelabel σ p) (q ∘ σ)
  refine ⟨b, fun p s => (ha (signedPhaseRelabel σ p) s).comp_measurePreserving
    (Boson.shell_perm_preserving σ), ?_, fun t => ?_⟩
  · intro p hp
    have hp' : ¬ (FieldBlocks g (signedPhaseRelabel σ p) ∧
        ∀ a ∈ signedPhaseRelabel σ p, a.1.card ≤ 2) := by
      intro h
      exact hp (signedPhaseRelabel_inverse σ p ▸ cutBlocks_relabel σ.symm h)
    funext q s
    simp only [b, haZero _ hp', Pi.zero_apply]
  · filter_upwards [(Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae (haWave t)] with q hq
    rw [hq]
    funext s
    simp only [signedPhaseSector, b]
    rw [← (signedPhaseRelabel σ).sum_comp]
    exact Finset.sum_congr rfl fun p _ => by rw [signedPhaseFactor_relabel]

/-- Momentum coordinates may be relabelled without changing the scalar test. -/
theorem FieldCutTest.relabel {v : ℕ → Shell k → ℂ} (h : FieldCutTest c g v)
    (σ : Equiv.Perm (Fin k)) : FieldCutTest c g (fun j q => v j (q ∘ σ)) where
  square j := (h.square j).comp_measurePreserving (Boson.shell_perm_preserving σ)
  pair u hu huLp t ht s := by
    have hpair := h.pair _ (fieldCutPhase_relabel hu σ.symm)
      (fun t s => (huLp t s).comp_measurePreserving (Boson.shell_perm_preserving σ.symm)) t ht s
    refine hpair.congr fun j => ?_
    let e := shellPermHomeomorph σ
    have he : MeasurePreserving (e : Shell k → Shell k) volume volume := by
      rw [show (e : Shell k → Shell k) = (fun q => q ∘ σ) from funext (shellPermHomeomorph_apply σ)]
      exact Boson.shell_perm_preserving σ
    let F (q : Shell k) := conj (v j q) * u (t j) (q ∘ σ.symm) s
    change (∫ q, F q) = _
    rw [← he.integral_comp e.measurableEmbedding F]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      have hc : (q ∘ σ) ∘ σ.symm = q := funext fun i => congrArg q (σ.apply_symm_apply i)
      simp only [e, F, shellPermHomeomorph_apply, hc]

private theorem fieldCutPhase_mask {u : ℝ → Sector k} (hu : FieldCutPhase c g u)
    {m : Shell k → ℂ} (hm : MemLp m ∞ volume) :
    FieldCutPhase c g (fun t q s => m q * u t q s) := by
  obtain ⟨a, ha, haZero, haWave⟩ := hu
  refine ⟨fun p q s => m q * a p q s, fun p s => hm.mul (ha p s), ?_, fun t => ?_⟩
  · intro p hp
    funext q s
    simp only [haZero p hp, Pi.zero_apply, mul_zero]
  · filter_upwards [haWave t] with q hq
    funext s
    rw [hq]
    simp only [signedPhaseSector, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _

/-- A bounded measurable momentum mask transfers to the cut-phase coefficient
after complex conjugation. -/
theorem FieldCutTest.mul {v : ℕ → Shell k → ℂ} (h : FieldCutTest c g v)
    {m : Shell k → ℂ} (hm : Measurable m) {B : ℝ} (hb : ∀ q, ‖m q‖ ≤ B) :
    FieldCutTest c g (fun j q => m q * v j q) := by
  have hmTop : MemLp m ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have hmAdj : MemLp (fun q => conj (m q)) ∞ volume := hmTop.star
  refine ⟨fun j => hmTop.mul (h.square j), fun u hu huLp t ht s => ?_⟩
  refine (h.pair _ (fieldCutPhase_mask hu hmAdj) (fun t s => hmAdj.mul (huLp t s)) t ht s).congr
    fun j => integral_congr_ae (ae_of_all _ fun q => ?_)
  change conj (v j q) * (conj (m q) * u (t j) q s) = conj (m q * v j q) * u (t j) q s
  rw [map_mul]
  ac_rfl

end QG.Scalar.Scattering
