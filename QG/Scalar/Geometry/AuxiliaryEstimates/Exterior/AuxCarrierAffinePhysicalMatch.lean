import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferGerms
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpace

/-! A global affine solution and a glued physical wait with the same
entrance have equal germs throughout the comparison slab. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel QG.Canonical
open QG.Scalar.Geometry.Gauge
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem CarrierUncutComparison.wholeSpace_of_entrance
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {d : CarrierData} {a₀ : ℝ → Aux} (E : CarrierEntranceSlice c Q d a₀)
    {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u) (hρ : 0 < ρ)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hGrad : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[MeasureTheory.volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity}
    (hV : ∀ j l, sourceDensity 2 (a j) l =ᵐ[MeasureTheory.volume] V j l)
    (hG : ∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2)
    (hTrace : E.AgreesOn V G univ)
    (hADM : ∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p)) :
    CarrierWholeSpaceSlab c ρ E.development U.development := by
  have hReduced θ := hU.development_three_reduced ha hGrad θ
  have hEinstein (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab ρ) :=
    hU.development_einstein_on_cone hρ ha hGrad hV hG (E.slice θ) θ
      (o := p.2) (R := 5 * (1 + |p.1|) + 1)
      (fun j x _ => (hTrace θ).1 j x (mem_univ _))
      (fun k x _ => (hTrace θ).2 k x (mem_univ _))
      (fun q hq => hADM θ q ⟨hq,mem_univ _⟩) p hp.1 (by rw [dist_self,zero_add]; linarith)
  refine ⟨fun θ => (hReduced θ).1,fun θ => (hReduced θ).2.1,
    fun θ => (hReduced θ).2.2,hADM,fun θ p hp => (hEinstein θ p hp).1,
    fun θ p hp => (hEinstein θ p hp).2,?_⟩
  intro θ x
  obtain ⟨hg,hφ,hgD,hφD,_⟩ := hU.development_entrance_firstJet hρ hGrad hV hG (E.slice θ) θ x
    (fun j => (hTrace θ).1 j x (mem_univ _)) (fun k => (hTrace θ).2 k x (mem_univ _))
  exact ⟨hg,hφ,fun k => Matrix.ext fun i j => by
    rw [matrixD_apply,matrixD_apply]; exact hgD k i j,hφD⟩

theorem CarrierWholeSpaceSlab.germs_of_common_entrance {c : Constants} {ρ : ℝ}
    {E F G : ℝ → Development} (hρ : 0 < ρ)
    (hF : CarrierWholeSpaceSlab c ρ E F) (hG : CarrierWholeSpaceSlab c ρ E G)
    (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab ρ) :
    (F θ).1 =ᶠ[𝓝 p] (G θ).1 ∧ (F θ).2 =ᶠ[𝓝 p] (G θ).2 := by
  have hSame (q : Four) (hq : q ∈ carrierSignedSlab ρ) :
      (F θ).1 q = (G θ).1 q ∧ (F θ).2 q = (G θ).2 q := by
    let R := 5 * (1 + |q.1|) + 1
    have hPatchF : CarrierConePatch c ρ R q.2 (E θ) (F θ) :=
      ⟨hF.metric_three θ,hF.scalar_three θ,hF.reduced θ,hF.adm θ,
        fun x _ => hF.entrance θ x,fun p hp => hF.harmonic θ p hp.1⟩
    have hPatchG : CarrierConePatch c ρ R q.2 (E θ) (G θ) :=
      ⟨hG.metric_three θ,hG.scalar_three θ,hG.reduced θ,hG.adm θ,
        fun x _ => hG.entrance θ x,fun p hp => hG.harmonic θ p hp.1⟩
    have hq' : q ∈ carrierConeRegion ρ R q.2 := ⟨hq,by dsimp [R]; rw [dist_self,zero_add]; linarith⟩
    exact hPatchF.eq_at_overlap hρ hPatchG hq' hq'
  have hSlab : ∀ᶠ q in 𝓝 p, q ∈ carrierSignedSlab ρ := (isOpen_carrierSignedSlab ρ).mem_nhds hp
  exact ⟨hSlab.mono fun q hq => (hSame q hq).1,hSlab.mono fun q hq => (hSame q hq).2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
