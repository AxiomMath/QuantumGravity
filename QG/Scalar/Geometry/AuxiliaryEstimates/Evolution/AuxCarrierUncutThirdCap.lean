import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutDerivativeCap
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCauchyWords

/-! The fixed order-ten price controls every third Cauchy word on the
same physical cutoff limit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge

open private norm_eval_cylinder_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutDerivativeCap
open private hasFDerivAt_evalMode_of_shiftedGradient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpatialRateJets
open private carrier_spaceDeriv_of_d4 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

private theorem carrier_thirdWord_perm {L : List Index} (hL : L.length = 3)
    (hTime : L.count 0 ≤ 1) :
    ∃ (i k : Axis) (a : Index), L.Perm [i.succ,k.succ,a] := by
  obtain ⟨a,b,d,rfl⟩ : ∃ a b d, L = [a,b,d] := by
    cases L with
    | nil => simp at hL
    | cons a L =>
      cases L with
      | nil => simp at hL
      | cons b L =>
        cases L with
        | nil => simp at hL
        | cons d L =>
          have hNil : L = [] := by
            apply List.length_eq_zero_iff.mp
            simp only [List.length_cons] at hL
            omega
          exact ⟨a,b,d,by rw [hNil]⟩
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => simp at hTime
    | succ b =>
      induction d using Fin.cases with
      | zero => simp [Fin.succ_ne_zero] at hTime
      | succ d =>
        exact ⟨b,d,0,(List.Perm.swap b.succ 0 [d.succ]).trans
          (List.Perm.cons b.succ (List.Perm.swap d.succ 0 []))⟩
  | succ a =>
    induction b using Fin.cases with
    | zero =>
      induction d using Fin.cases with
      | zero => simp [Fin.succ_ne_zero] at hTime
      | succ d => exact ⟨a,d,0,List.Perm.cons a.succ (List.Perm.swap d.succ 0 [])⟩
    | succ b => exact ⟨a,b,d,List.Perm.refl _⟩

/-- Two shifted spatial derivatives of the Fourier rates use only the
original order-ten bound. The cap is independent of cutoff, phase,
position and the chosen translated entrance. -/
theorem exists_carrierDevelopment_thirdCauchy_cap (Q ρ : ℝ) {H : ℝ≥0∞} (hH : H < ⊤) :
    ∃ D ≥ (0 : ℝ), ∀ {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
      {S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
      CarrierUncutComparison S B U u →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
      (∀ t ∈ Icc (-ρ) ρ, ∀ b,
        eLpNorm (cylinderWeightedMode 5 (fun l k => U.state t b (l,k))) 2 phaseFrequencyMeasure ≤ H) →
      ∀ θ : ℝ, ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
        ∀ (j : ReducedComponent) (L : List Index), L.length = 3 → L.count 0 ≤ 1 →
          ‖exteriorD4Word L (carrierField (U.development θ) j) p‖ ≤ D := by
  obtain ⟨K,hK,hCost⟩ := exists_developedSource_cylinderL2_constant
  let A := ENNReal.ofReal (1+|Q|)
  let N := A * (A * H)
  have hA : A < ⊤ := ENNReal.ofReal_lt_top
  have hN : N < ⊤ := ENNReal.mul_lt_top hA (ENNReal.mul_lt_top hA hH)
  refine ⟨(‖(auxFourierNormalization : ℂ)‖ₑ * K * N).toReal,ENNReal.toReal_nonneg,?_⟩
  intro c P M S B a v₀ U u hU ha hEntrance hHigh θ p hp j L hL hTime
  let O := Ioo (-ρ) ρ ×ˢ (univ : Set Space3)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hpO : p ∈ O := ⟨hp,mem_univ _⟩
  let F := U.configurationField θ j
  have hField : carrierField (U.development θ) j = F := by
    cases j with
    | inl ij =>
      funext q
      change flat4 ij.1 ij.2 + U.configurationField θ (.inl ij) q - flat4 ij.1 ij.2 = _
      ring
    | inr j => rfl
  have hF : ContDiffOn ℝ 3 F O := hU.configuration_contDiffOn_three ha hEntrance θ j
  obtain ⟨i,k,b,hPerm⟩ := carrier_thirdWord_perm hL hTime
  have hFL : ContDiffOn ℝ (L.length : ℕ∞ω) F O := by rw [hL]; exact hF
  rw [hField,exteriorD4Word_perm hO hPerm hFL hpO]
  let f := U.gradient p.1 k (.inr (b,j))
  have hF4 : eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ A * H :=
    (eLpNorm_cylinderWeightedDerivative_le Q k 4 (U.gradient_density _ (Ioo_subset_Icc_self hp) k _)).trans
      (mul_le_mul_right (hHigh _ (Ioo_subset_Icc_self hp) _) A)
  have hMem (m : ℕ) (hm : m ≤ 4) : MemLp (cylinderWeightedMode m (fun l ξ => f (l,ξ)))
      2 phaseFrequencyMeasure :=
    ((eLpNorm_weightedCylinder_mono m 4 hm f).trans hF4).trans_lt (ENNReal.mul_lt_top hA hH)
  let g (l : Axis) := cylinderUncutDerivative Q l f (hMem 1 (by decide))
  have hg (l : Axis) : eLpNorm (cylinderWeightedMode 2 (fun p k => g l (p,k))) 2 phaseFrequencyMeasure ≤ N :=
    (eLpNorm_cylinderWeightedDerivative_le Q l 2 (cylinderUncutDerivative_ae Q l f (hMem 1 (by decide)))).trans
      (mul_le_mul_right ((eLpNorm_weightedCylinder_mono 3 4 (by decide) f).trans hF4) A)
  have hSlope := hasFDerivAt_evalMode_of_shiftedGradient Q θ p.2 f (hMem 3 (by decide)) g
    (fun l => cylinderUncutDerivative_ae Q l f (hMem 1 (by decide)))
  have hLine : HasLineDerivAt ℝ (fun x => (evalMode Q (fun l ξ => f (l,ξ)) θ x).re)
      (evalMode Q (fun l ξ => g i (l,ξ)) θ p.2).re p.2 (axis i) := by
    simpa [sum_apply,smul_apply,EuclideanSpace.proj,
      axis,PiLp.single_apply, smul_eq_mul] using hSlope.hasLineDerivAt (v := axis i)
  let W := exteriorD4Word [k.succ,b] F
  have hW : ContDiffOn ℝ 1 W O := exteriorD4Word_contDiffOn hO [k.succ,b] 1 hF
  have he (x : Space3) : W (p.1,x) = (evalMode Q (fun l ξ => f (l,ξ)) θ x).re :=
    (hU.configuration_contDiffOn_two hEntrance θ j).2.2 (p.1,x) ⟨hp,mem_univ x⟩ k.succ b
  have hLineW := carrier_spaceDeriv_of_d4
    ((hW.contDiffAt (hO.mem_nhds hpO)).differentiableAt one_ne_zero) i
  have hSlice : (fun x => W (p.1,x)) = (fun x => (evalMode Q (fun l ξ => f (l,ξ)) θ x).re) :=
    funext he
  rw [hSlice] at hLineW
  change ‖d4 W i.succ p‖ ≤ _
  rw [hLineW.unique hLine]
  exact norm_eval_cylinder_le hK hN (fun hf => hCost 0 hf) (hg i)

end QG.Scalar.Geometry.AuxiliaryPrice
