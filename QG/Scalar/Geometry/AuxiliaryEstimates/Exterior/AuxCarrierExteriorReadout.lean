import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorADMChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorSobolev
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorState

/-! Pointwise configuration readout of the once-commuted exterior energy. -/

noncomputable section
open Metric Set QG.ScalarModel QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM Fields Gauge
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation

/-- The same energy used on the exterior balls controls the configuration at
their centre, with one constant for every phase and configuration component.
The spatial regularity and the wave states belong to the same development. -/
theorem exists_carrierExterior_configuration_of_energy {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∃ a > 0, ∃ C > 0, ∀ (Z : Development) (t : ℝ),
      (∀ j, ContDiff ℝ 2 (fun x => carrierField Z j (t,x))) →
      (∀ j k x, DifferentiableAt ℝ (carrierField Z j) (t,x) ∧
        DifferentiableAt ℝ (d4 (carrierField Z j) k) (t,x)) →
      (∀ x ∈ ball (0 : Space3) r, (Z.1 (t,x)).IsSymm ∧
        ‖fun j => carrierField Z j (t,x)‖ < ε) →
      let E : Function3 := fun x => admWaveSystemEnergy (spatialBlock (Z.1 (t,x)))
        (fun i => admScalarWaveState (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q))
          (carrierExteriorWaveField Z i) (t,x))
      Continuous E → ∀ A ≥ 0, (∫ x in ball (0 : Space3) r, E x) ≤ a * A ^ 2 →
        ∀ j, ‖carrierField Z j (t, (0 : Space3))‖ ≤ C * A := by
  obtain ⟨ε,hε,a,ha,hCoerce⟩ := exists_carrierExteriorADM_coercive
  obtain ⟨C,hC,hPoint⟩ := exists_carrierExterior_pointwise_of_energy hr
  refine ⟨ε,hε,a,ha,C,hC,?_⟩
  intro Z t hSpatial hDiff hClose E hE A hA hEnergy j
  let h (x : Space3) := spatialBlock (Z.1 (t,x))
  let U (x : Space3) (i : ReducedComponent ⊕ ReducedRate) :=
    admScalarWaveState (fun q => blockLapse (Z.1 q)) (fun q => shiftOf (Z.1 q))
      (carrierExteriorWaveField Z i) (t,x)
  have hFlat : flat4.IsSymm := by
    unfold flat4
    exact assemble_symm _ _ _ Matrix.isSymm_one
  have hBlock (x : Space3) (hx : x ∈ ball (0 : Space3) r) (i : ReducedComponent ⊕ ReducedRate) :
      a * ‖U x i‖ ^ 2 ≤ admWaveEnergyPair (h x) (U x i) (U x i) := by
    obtain ⟨hSym,hSmall⟩ := hClose x hx
    let z := fun j => carrierField Z j (t,x)
    have hz (i j : Index) : z (.inl (i,j)) = z (.inl (j,i)) := by
      change Z.1 (t,x) i j - flat4 i j = Z.1 (t,x) j i - flat4 j i
      exact congrArg₂ (· - ·) (hSym.apply i j).symm (hFlat.apply i j).symm
    have hResult := hCoerce z hSmall hz (U x i)
    simpa only [z,h,reducedMetric_carrierField] using hResult
  have hSlot (x : Space3) (hx : x ∈ ball (0 : Space3) r) (i : ReducedComponent ⊕ ReducedRate)
      {s : ℝ} (hs : ‖s‖ ≤ ‖U x i‖) : a * ‖s‖ ^ 2 ≤ E x := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) ha.le).trans
      ((hBlock x hx i).trans ?_)
    apply Finset.single_le_sum (f := fun i => admWaveEnergyPair (h x) (U x i) (U x i))
      (fun k _ => (by positivity : 0 ≤ a * ‖U x k‖ ^ 2).trans (hBlock x hx k))
      (Finset.mem_univ i)
  refine hPoint _ E (hSpatial j) hE ha hA (fun x hx => ⟨?_,?_,?_⟩) hEnergy
  · exact hSlot x hx (.inl j)
      ((norm_snd_le (U x (.inl j)).2).trans (norm_snd_le (U x (.inl j))))
  · intro i
    rw [← d4_space (hDiff j 0 x).1]
    exact hSlot x hx (.inl j)
      ((norm_le_pi_norm (U x (.inl j)).2.1 i).trans
        ((norm_fst_le (U x (.inl j)).2).trans (norm_snd_le (U x (.inl j)))))
  · intro i k
    have he : partialD (fun y => carrierField Z j (t,y)) i =
        fun y => d4 (carrierField Z j) i.succ (t,y) :=
      funext fun y => (d4_space (hDiff j i.succ y).1 i).symm
    rw [he,← d4_space (hDiff j i.succ x).2]
    exact hSlot x hx (.inr (i.succ,j))
      ((norm_le_pi_norm (U x (.inr (i.succ,j))).2.1 k).trans
        ((norm_fst_le (U x (.inr (i.succ,j))).2).trans (norm_snd_le (U x (.inr (i.succ,j))))))

end QG.Scalar.Geometry.AuxiliaryPrice
