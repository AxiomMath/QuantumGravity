import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealSymmetricFlow
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRowBounds
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Continuity and invariance for the actual reached bootstrap chart. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderStateCut cylinderStateCut_apply cylinderCompressedField_cut_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private contDiffAt_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
open private contDiffAt_cylinderUndividedCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
open private carrierEnergyColumn from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect

set_option maxHeartbeats 2300000 in
theorem continuousOn_carrierReached_energy {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (ε : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (U : Set CylinderReducedState)
    (hU : ∀ u ∈ U, P.Fits s (configurationSources s n a u) ∧ M.Fits s (configurationSources s n a u)) :
    ContinuousOn (fun u => Real.sqrt (carrierSymmetricEnergySq ε 5 n
      (cylinderUndividedTimeTail P M s (configurationSources s n a u)) (fun k => u (.inr k)))) U := by
  have hTime (b k : Index) : ContinuousOn (fun u => cylinderUndividedTimeTail P M s
        (configurationSources s n a u) b k) U := by
    intro u hu
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact ((contDiffAt_cylinderUndividedCoefficient P M s _ (hU u hu).1 (hU u hu).2 none).continuousAt.comp
        (contDiffAt_configurationSources s n a u).continuousAt).continuousWithinAt
    · exact continuousWithinAt_const
    · exact continuousWithinAt_const
    · exact ((contDiffAt_cylinderUndividedCoefficient P M s _ (hU u hu).1 (hU u hu).2 (some (.inl (_, _)))).continuousAt.comp
        (contDiffAt_configurationSources s n a u).continuousAt).continuousWithinAt
  apply Real.continuous_sqrt.comp_continuousOn
  unfold carrierSymmetricEnergySq carrierEnergyColumn
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun I _ =>
    continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun k _ => ?_
  have hJet (d : Index) : Continuous (fun u : CylinderReducedState => cylinderRescaledCutJet ε I n (u (.inr (d,j)))) :=
    (cylinderRescaledCutJet ε I n).continuous.comp (continuous_apply _)
  have hBlock : ContinuousOn (fun u => cylinderMatrixTimeBlock n (cylinderUndividedTimeTail P M s
      (configurationSources s n a u)) b k) U :=
    continuousOn_const.add ((cylinderTimePerturbation n).continuous.comp_continuousOn (hTime b k))
  exact Complex.continuous_re.comp_continuousOn
    ((hJet b).continuousOn.inner (hBlock.clm_apply (hJet k).continuousOn))

theorem norm_cylinderCut_le_carrierRescaledNorm (ε : ℝ) (m n : ℕ) (v : CylinderL2) :
    ‖cylinderCut n v‖ₑ ≤ carrierRescaledNorm ε m (fun l ξ => cylinderCut n v (l,ξ)) := by
  have hf l : Measurable (fun ξ => cylinderCut n v (l,ξ)) :=
    (Lp.stronglyMeasurable (cylinderCut n v)).measurable.comp (measurable_const.prodMk measurable_id)
  refine (le_of_eq ?_).trans (carrierRescaledNorm_order_mono_density ε (Nat.zero_le m) hf)
  rw [Lp.enorm_def,carrierRescaledNorm]
  congr 1
  funext p
  simp [cylinderRescaledMode]

set_option maxHeartbeats 5000000 in
theorem carrierReached_real_symmetric_on_interval {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    {r : ℝ} (hr : 0 < r) (U : Set CylinderReducedState) (hU : IsOpen U)
    (hChart : ∀ w ∈ U, let Z := configurationSources s n a w; P.Fits s Z ∧ M.Fits s Z ∧
      ‖cylinderMassSource M s Z‖ < 1)
    (haR : ∀ j, ModeConjugateSymmetric (sourceDensity s (a j)))
    (haS : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i)))
    (h₀ : (u 0).FourierReal ∧ (u 0).MetricSymmetric)
    (hFlow : ∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
      u t ∈ U ∧ (∀ k, cylinderCut n (u t k) = u t k)) :
    ∀ t ∈ Ioo (-r) r, (u t).FourierReal ∧ (u t).MetricSymmetric := by
  let I := Ioo (-r) r
  let F := cylinderCompressedField P M s n Q a
  let K : Set I := {t | cylinderRealMetricProjection (u t) = u t}
  have hCont : ContinuousOn u I := fun t ht => (hFlow t ht).1.continuousAt.continuousWithinAt
  have hContI : Continuous (fun t : I => u t) := continuousOn_iff_continuous_domRestrict.mp hCont
  have hClosed : IsClosed K :=
    isClosed_eq (cylinderRealMetricProjection.continuous.comp hContI) hContI
  have hOpen : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hAround : ∀ᶠ τ in 𝓝 (0 : ℝ), (t : ℝ)+τ ∈ I := by
      have hAdd : ContinuousAt (fun τ : ℝ => (t : ℝ)+τ) 0 := continuousAt_const.add continuousAt_id
      apply hAdd.eventually
      simpa only [add_zero] using (show ∀ᶠ y in 𝓝 (t : ℝ), y ∈ I from isOpen_Ioo.mem_nhds t.property)
    have hFlow' : ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (fun x => u ((t : ℝ)+x))
        (fun k => cylinderCut n (F (u ((t : ℝ)+τ)) k)) τ := by
      filter_upwards [hAround] with τ hτ
      obtain ⟨hd,hUτ,hProj⟩ := hFlow _ hτ
      have hCut := cylinderCompressedField_cut_eq P M s n Q a _ (funext hProj) (hChart _ hUτ).2.2
      exact (hd.comp_const_add (t : ℝ) τ).congr_deriv hCut.symm
    have hStart : (u ((t : ℝ)+0)).FourierReal ∧ (u ((t : ℝ)+0)).MetricSymmetric := by
      rw [add_zero]
      exact (cylinderRealMetricProjection_eq_iff _).mp ht
    have hChart' : ∀ᶠ w in 𝓝 (u ((t : ℝ)+0)), P.Fits s (configurationSources s n a w) ∧
        M.Fits s (configurationSources s n a w) ∧ ‖cylinderMassSource M s (configurationSources s n a w)‖ < 1 := by
      rw [add_zero]
      have hMem : ∀ᶠ w in 𝓝 (u t), w ∈ U := hU.mem_nhds (hFlow (t : ℝ) t.property).2.1
      exact hMem.mono fun w hw => hChart w hw
    have hInv := eventually_cylinderCompressed_real_symmetric P M s n Q a
      (fun x => u ((t : ℝ)+x)) hStart haR haS hChart' hFlow'
    have hShift : Tendsto (fun z : I => (z : ℝ) - (t : ℝ)) (𝓝 t) (𝓝 0) := by
      have hContShift : ContinuousAt (fun z : I => (z : ℝ) - (t : ℝ)) t :=
        (continuous_subtype_val.sub continuous_const).continuousAt
      simpa only [sub_self] using hContShift.tendsto
    filter_upwards [hShift.eventually hInv] with z hz
    exact (cylinderRealMetricProjection_eq_iff _).mpr (by simpa only [add_sub_cancel] using hz)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (-r) r).isPreconnected
  have hK : K = univ := IsClopen.eq_univ ⟨hClosed,hOpen⟩
    ⟨⟨0,neg_lt_zero.mpr hr,hr⟩,(cylinderRealMetricProjection_eq_iff _).mpr h₀⟩
  intro t ht
  apply (cylinderRealMetricProjection_eq_iff _).mp
  exact show (⟨t,ht⟩ : I) ∈ K from hK.symm ▸ mem_univ _

end QG.Scalar.Geometry.AuxiliaryPrice
