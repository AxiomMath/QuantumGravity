import QG.Scalar.Laboratory.Communication.Probes.PlaneLeg

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem planeLeg_congr (L : Spins 3 → MomentumPair → ℂ) {F G : Amp}
    (he : F =ᵐ[volume] G) : planeLeg L F = planeLeg L G := by
  unfold planeLeg
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (screened (i 2))
  funext k
  apply integral_congr_ae
  filter_upwards [he] with l hl
  change realPlane (L i) (l,k) * F l (i 1) = realPlane (L i) (l,k) * G l (i 1)
  rw [hl]

theorem planeLeg_add_smul {L : Spins 3 → MomentumPair → ℂ}
    (hL : ∀ i, MemLp (L i) 2 volume) {F G : Amp} (hF : Amplitude F) (hG : Amplitude G)
    (z : ℂ) : planeLeg L (F + z • G) =ᵐ[volume] planeLeg L F + z • planeLeg L G := by
  have hLine (i : Spins 3) :
      screened (i 2) (partialPlane (L i) fun k => (F + z • G) k (i 1)) =ᵐ[volume]
        screened (i 2) (partialPlane (L i) fun k => F k (i 1)) +
          z • screened (i 2) (partialPlane (L i) fun k => G k (i 1)) := by
    have h := partialPlane_add_smul (hL i) (hF.1 (i 1)) (hG.1 (i 1)) z
    have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae h
    filter_upwards [hNeg] with k hk
    simp only [screened, Pi.add_apply, Pi.smul_apply] at hk ⊢
    erw [hk]
    rw [add_smul, smul_assoc]
  filter_upwards [ae_all_iff.mpr hLine] with k hk
  unfold planeLeg
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  simpa only [Finset.sum_apply] using
    (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hk i)

end QG.Scalar.Measurements.Laboratory.ProbeTerm
