import QG.Scalar.Scattering.Delay.DelayStarQuartic
import QG.Scalar.Scattering.Collision.Generators.LiftSymmetry

/-! Hermiticity on the cut conserving measure. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

open private ActiveColumn pairSlotTerm from QG.Scalar.Scattering.Delay.DelayStarSchur
open private pairSlotMeasure AllActiveColumns activeCutQuartic activeCutQuartic_apply from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private leftCartesian rightCartesian shellEnergySet measurableSet_shellEnergySet
  from QG.Scalar.Scattering.LowerClock.LiftIntegrability

private theorem pairSlot_swap_preserving (p : Packets x) (D : ℝ) (n : ℕ) :
    MeasurePreserving (fun z : Shell n × (Shell 2 × Shell 2) => (z.1, z.2.swap))
      (pairSlotMeasure p D n) (pairSlotMeasure p D n) := by
  let μ := p.measure 2 2
  let S := shellEnergySet 2 2 D
  let hμ := p.coarea 2 2 (by decide) (by decide)
  have hs := conservation_swap_preserving hμ hμ
  have hS : Prod.swap ⁻¹' S = S := by
    ext z
    exact and_comm
  have hp : MeasurePreserving Prod.swap (μ.restrict S) (μ.restrict S) := by
    refine ⟨measurable_swap, ?_⟩
    have he := Measure.restrict_map (μ := μ) measurable_swap (measurableSet_shellEnergySet 2 2 D)
    rw [hs.map_eq, hS] at he
    exact he.symm
  let := conservation_sigmaFinite hμ
  exact (MeasurePreserving.id (volume : Measure (Shell n))).prod hp

private theorem pairSlot_swap_integral (p : Packets x) (K : KernelRS 2 2)
    (hadj : ∀ p q i j, total p = total q → K q p j i = conj (K p q i j))
    (D : ℝ) (n : ℕ) (i j : Spins 2) (u v : ActiveColumn n) :
    (∫ z, pairSlotTerm c K j i v u z ∂pairSlotMeasure p D n) =
      conj (∫ z, pairSlotTerm c K i j u v z ∂pairSlotMeasure p D n) := by
  let ρ := pairSlotMeasure p D n
  let e : (Shell n × (Shell 2 × Shell 2)) ≃ᵐ Shell n × (Shell 2 × Shell 2) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm
  have h := pairSlot_swap_preserving p D n
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let := conservation_sigmaFinite hμ
  have hc : ∀ᵐ z : Shell n × (Shell 2 × Shell 2) ∂ρ, total z.2.1 = total z.2.2 :=
    (quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
      (ν := (p.measure 2 2).restrict (shellEnergySet 2 2 D))).ae
      (ae_mono Measure.restrict_le_self (hμ.1.mono fun _ hz => hz.2.2))
  rw [← h.integral_comp e.measurableEmbedding, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hc] with z hz
  change pairSlotTerm c K j i v u (z.1, z.2.swap) = conj (pairSlotTerm c K i j u v z)
  simp only [pairSlotTerm, Prod.fst_swap, Prod.snd_swap, leftCartesian, rightCartesian,
    hadj z.2.1 z.2.2 i j hz, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

private theorem activeCutQuartic_hermitian (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (hadj : ∀ p q i j, total p = total q → K q p j i = conj (K p q i j))
    (D : ℝ) (hW : ShellWeightedMarginals p K D) (n : ℕ) (u v : AllActiveColumns n) :
    activeCutQuartic p K hK D hW n v u = conj (activeCutQuartic p K hK D hW n u v) := by
  simp only [activeCutQuartic_apply, map_mul, Complex.conj_ofReal, _root_.map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    pairSlot_swap_integral p K hadj D n i j (u a i) (v a j)

end QG.Scalar.Scattering
