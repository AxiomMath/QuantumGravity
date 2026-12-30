import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMatrixEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierProjectedMatrixCommutation
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledCutJet

/-! The undivided energy of the attained projected orbit, with physical
bounds on the derivatives of its actual coefficient readouts. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1800000

open private modeConjugateSymmetric_configurationSources from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

private theorem zero_cylinderL1_reality : ModeConjugateSymmetric (fun l ξ => (0 : CylinderL1) (l,ξ)) :=
  modeConjugateSymmetric_congr (cylinder_ae_section (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure))
    (fun _ => .of_forall fun _ => by simp)

private theorem zero_cylinderDerivativeDensity_ae (Q : ℝ) (i : Axis) :
    ⇑(0 : CylinderL1) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (0 : CylinderL1) := by
  filter_upwards [Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure] with p hp
  change (0 : CylinderL1) p = 0 at hp
  change (0 : CylinderL1) p = auxModeMultiplier Q i p.1 p.2 * (0 : CylinderL1) p
  rw [hp, mul_zero]

/-- A physical derivative bound for each actual coefficient readout
bounds the signed derivative for each commuted column of the exact
cutoff energy, with both commutators in the forcing. -/
theorem abs_deriv_cylinderUndividedEnergy_le_on_reached_flow {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (hs : 0 < s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ) (j : ReducedComponent)
    (J : CylinderL2 →L[ℂ] CylinderL2)
    (hCut : ∀ x, J (cylinderCut n x) = cylinderCut n (J x))
    (hD : ∀ i x, J (cylinderCutDerivative Q n i x) = cylinderCutDerivative Q n i (J x))
    (pTime : ℝ) (pSpace : Axis → ℝ)
    (hTime : 0 ≤ pTime) (hSpace : ∀ i, 0 ≤ pSpace i)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity s (a j)))
    (hFlow : ∀ k, HasDerivAt (fun τ => u τ k) (cylinderCompressedField P M s n Q a (u t) k) t)
    (hChart : ∀ᶠ τ in 𝓝 t, (u τ).FourierReal ∧ P.Fits s (configurationSources s n a (u τ)) ∧
      M.Fits s (configurationSources s n a (u τ)) ∧
      (∀ θ x i, reachedConfigurationReadout s n Q θ x a (u τ) ∈
        eball (0 : ReducedComponent → ℝ) (P.radius i)) ∧
      (∀ θ x, reachedConfigurationReadout s n Q θ x a (u τ) ∈
        eball (0 : ReducedComponent → ℝ) M.radius))
    (hMass : ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1)
    (hSymm : ∀ θ x, (reducedInverse (reachedConfigurationReadout s n Q θ x a (u t))).IsSymm)
    (hTimeRead : ∀ k θ x, ∃ d : ℝ,
      HasDerivAt (fun τ => (cylinderL1Readout Q θ x
        (cylinderUndividedCoefficient P M s (configurationSources s n a (u τ)) k)).re) d t ∧
      ‖d‖ ≤ pTime)
    (hSpaceRead : ∀ i k θ x, ∃ d : ℝ,
      HasLineDerivAt ℝ (fun y => (cylinderL1Readout Q θ y (cylinderUndividedCoefficient P M s
        (configurationSources s n a (u t)) (some (.inl (i,k))))).re) d x (axis i) ∧
      ‖d‖ ≤ pSpace i) :
    let A τ := configurationSources s n a (u τ)
    let w (τ : ℝ) (k : Index) := u τ (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a (u t) (.inr (k,j))
    let B τ := cylinderUndividedTimeTail P M s (A τ)
    let L (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n (u t) k) (sourceRate s n (u t) l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • L k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s (A t) (.inr (j,k,l)))) (L k l)))
    let Aspace := cylinderUndividedSpaceTail P M s (A t)
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    let g (b : Index) := J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (Aspace i b k) (cylinderCutDerivative Q n i (cylinderCut n (w t k)))) -
      (∑ k, comm (B t b k) (cylinderCut n (v k)))
    |deriv (fun τ => ∑ b, ∑ k, (⟪J (w τ b), cylinderMatrixTimeBlock n (B τ) b k (J (w τ k))⟫_ℂ).re) t| ≤
      (∑ b, ∑ k, (‖auxFourierNormalization‖⁻¹ * pTime) * (‖J (w t b)‖ * ‖J (w t k)‖)) +
        (∑ i, ∑ b, ∑ k, (‖auxFourierNormalization‖⁻¹ * pSpace i) * (‖J (w t b)‖ * ‖J (w t k)‖)) +
        2 * (∑ b, ‖J (w t b)‖ * ‖g b‖) := by
  intro A w v B L F C comm g
  have hZ (τ : ℝ) (θ : ℝ) (x : Space3) :
      reachedConfigurationReadout s n Q θ x a (u τ) =
        fun j => (evalMode Q (sourceDensity s (A τ j)) θ x).re := rfl
  have hr : ∀ᶠ τ in 𝓝 t, ∀ k, ModeConjugateSymmetric
      (fun l ξ => cylinderUndividedCoefficient P M s (A τ) k (l,ξ)) := by
    filter_upwards [hChart] with τ ⟨hu,hP,hM,hR,hRM⟩
    exact cylinderUndividedCoefficient_reality P M s Q (A τ) hP hM
      (modeConjugateSymmetric_configurationSources s n a ha (u τ) hu) hR hRM
  obtain ⟨hu,hP,hM,hR,hRM⟩ := hChart.self_of_nhds
  have hB (b k : Index) : B t b k = B t k b := by
    let z θ (x : Space3) := reachedConfigurationReadout s n Q (θ - Q * x 2) x a (u t)
    apply cylinderUndividedTimeTail_symm P M s hP hM z _ _ _ _
    · intro θ x l
      change evalMode 0 (sourceDensity s (A t l)) θ x =
        ((reachedConfigurationReadout s n Q (θ - Q * x 2) x a (u t) l : ℝ) : ℂ)
      rw [hZ]
      have he := evalMode_eq_ofReal_re (Q := Q)
        (modeConjugateSymmetric_configurationSources s n a ha (u t) hu l) (θ - Q * x 2) x
      have hePhase : evalMode Q (sourceDensity s (A t l)) (θ - Q * x 2) x =
          evalMode 0 (sourceDensity s (A t l)) θ x := by
        simp only [evalMode, auxFourierMode, zero_mul, add_zero, sub_add_cancel]
      rw [← hePhase]
      exact he
    · intro θ x i
      exact hR (θ - Q * x 2) x i
    · intro θ x
      exact hRM (θ - Q * x 2) x
    · intro θ x
      exact hSymm (θ - Q * x 2) x
  have hflowConfig (l : ReducedComponent) :
      HasDerivAt (fun τ => u τ (.inl l)) (u t (.inr (0,l))) t := hFlow (.inl l)
  have hTimeNonzero (k : Option ReducedCoefficient) : ∃ d : CylinderL1,
      HasDerivAt (fun τ => cylinderUndividedCoefficient P M s (A τ) k) d t ∧
      ModeConjugateSymmetric (fun l ξ => d (l,ξ)) ∧
      (∀ θ x, ‖(cylinderL1Readout 0 θ x d).re‖ ≤ pTime) := by
    obtain ⟨d,hd⟩ := hasDerivAt_cylinderUndividedCoefficient_density P M s n a u t hP hM hflowConfig k
    refine ⟨d,hd,cylinderL1_deriv_conjugateSymmetric hd (hr.mono fun _ h => h k),?_⟩
    intro θ x
    rw [cylinderL1Readout_unshift Q]
    obtain ⟨D,hD,hDb⟩ := hTimeRead k (θ - Q * x 2) x
    rwa [(hasDerivAt_cylinderL1Readout Q (θ - Q * x 2) x hd).unique hD]
  have hdBexists (b k : Index) : ∃ d : CylinderL1,
      HasDerivAt (fun τ => B τ b k) d t ∧ ModeConjugateSymmetric (fun l ξ => d (l,ξ)) ∧
      (∀ θ x, ‖(cylinderL1Readout 0 θ x d).re‖ ≤ pTime) := by
    have hz : ∃ d : CylinderL1, HasDerivAt (fun _ : ℝ => (0 : CylinderL1)) d t ∧
        ModeConjugateSymmetric (fun l ξ => d (l,ξ)) ∧
        (∀ θ x, ‖(cylinderL1Readout 0 θ x d).re‖ ≤ pTime) :=
      ⟨0,hasDerivAt_const _ _,zero_cylinderL1_reality,fun θ x => by simpa using hTime⟩
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hTimeNonzero none
    · exact hz
    · exact hz
    · rename_i b k
      exact hTimeNonzero (some (.inl (b,k.succ)))
  choose dB hdB hrdB hpB using hdBexists
  have hrB (b k : Index) : ModeConjugateSymmetric (fun l ξ => B t b k (l,ξ)) := by
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hr.self_of_nhds none
    · exact zero_cylinderL1_reality
    · exact zero_cylinderL1_reality
    · rename_i b k
      exact hr.self_of_nhds (some (.inl (b,k.succ)))
  have hrCnonzero (i : Axis) (k : Index) :
      ModeConjugateSymmetric
        (fun l ξ => normalizedCylinderCoefficient s (undividedCoefficientTail P M s (A t) (.inl (i,k))) (l,ξ)) :=
    hr.self_of_nhds (some (.inl (i,k)))
  have hrC (i : Axis) (b k : Index) : ModeConjugateSymmetric (fun l ξ => C i b k (l,ξ)) := by
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hrCnonzero i 0
    · exact hrCnonzero i _
    · exact hrCnonzero i _
    · exact zero_cylinderL1_reality
  have hCnonzero (i : Axis) (k : Index) :
      let f := undividedCoefficientTail P M s (A t) (.inl (i,k))
      ∃ d : CylinderL1, ⇑d =ᵐ[phaseFrequencyMeasure]
          cylinderDerivativeDensity Q i (normalizedCylinderCoefficient s f) ∧
        ModeConjugateSymmetric (fun l ξ => d (l,ξ)) ∧
        (∀ θ x, ‖(cylinderL1Readout 0 θ x d).re‖ ≤ pSpace i) := by
    intro f
    refine ⟨normalizedCylinderCoefficientDerivative s hs Q i f,
      normalizedCylinderCoefficientDerivative_ae s hs Q i f,
      normalizedCylinderCoefficientDerivative_reality s hs Q i f (hrCnonzero i k),?_⟩
    intro θ x
    rw [cylinderL1Readout_unshift Q]
    obtain ⟨D,hD,hDb⟩ := hSpaceRead i k (θ - Q * x 2) x
    have hd := hasLineDerivAt_normalizedCylinderCoefficient s hs Q (θ - Q * x 2) x i f
    rwa [hd.unique hD]
  have hdCexists (i : Axis) (b k : Index) : ∃ d : CylinderL1,
      ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (C i b k) ∧
      ModeConjugateSymmetric (fun l ξ => d (l,ξ)) ∧
      (∀ θ x, ‖(cylinderL1Readout 0 θ x d).re‖ ≤ pSpace i) := by
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hCnonzero i 0
    · exact hCnonzero i _
    · exact hCnonzero i _
    · exact ⟨0,zero_cylinderDerivativeDensity_ae Q i,zero_cylinderL1_reality,
        fun θ x => by simpa using hSpace i⟩
  choose dC hdC hrdC hpC using hdCexists
  have hJetDeriv (b : Index) : HasDerivAt (fun τ => J (w τ b)) (J (v b)) t :=
    (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hFlow (.inr (b,j)))
  have hJetFlow := cylinderMatrixFlow_commute Q n J hCut hD cylinderUndividedSpaceFlat C (B t)
    (w t) v (fun b => if b = 0 then F else 0)
    (cylinderCompressedField_eq_undividedMatrix P M s n Q a (u t) j hMass hB)
  exact abs_deriv_cylinder_matrix_energy_le_physicalSup Q n cylinderUndividedSpaceFlat
    cylinderUndividedSpaceFlat_symm C dC (cylinderUndividedSpaceTail_symm P M s (A t))
    hdC hrC hrdC B dB (fun τ k => J (w τ k)) t (fun k => J (v k)) g
    hB hrB hdB hrdB (fun _ _ => pTime) (fun i _ _ => pSpace i) (fun _ _ => hTime)
    (fun i _ _ => hSpace i) hpB hpC hJetDeriv hJetFlow

end QG.Scalar.Geometry.AuxiliaryPrice
