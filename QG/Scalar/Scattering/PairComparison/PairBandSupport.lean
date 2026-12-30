import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.Collision.Angular.PairAngles
import QG.Scalar.Scattering.PhaseSpace.PairConservation
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure

/-! The pair poles have zero mass in the canonical conserving chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

local instance pairBandPhaseTwoFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem measurable_pairFraction :
    Measurable (fun z : Angle × Angle => pairFraction z.1 z.2) := by
  unfold pairFraction
  dsimp only
  fun_prop

private theorem ae_pairFraction_pos (a : Angle) : ∀ᵐ b ∂phaseTwo, 0 < pairFraction a b := by
  let S : Set Angle := {b | ¬ 0 < pairFraction a b}
  have hcap (ε : ℝ) (hε : 0 < ε) : phaseTwo.real S ≤ 288 * ε * phaseTwo.real univ :=
    (measureReal_mono (show S ⊆ {b | pairFraction a b ≤ ε} from
      fun _ hb => (le_of_not_gt hb).trans hε.le)).trans (phaseTwo_pair_caps_le a hε)
  have ht : Tendsto (fun ε : ℝ => 288 * ε * phaseTwo.real univ) (𝓝[>] 0) (𝓝 0) := by
    have hin : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul] using (hin.const_mul (288 : ℝ)).mul_const (phaseTwo.real univ)
  have hle : phaseTwo.real S ≤ 0 := ge_of_tendsto ht
    (eventually_mem_nhdsWithin.mono (fun ε hε => hcap ε hε))
  apply ae_iff.mpr
  exact (measureReal_eq_zero_iff (μ := phaseTwo) (s := S)).mp (le_antisymm hle ENNReal.toReal_nonneg)

theorem pairDistance_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1)
    (a b : Angle) (i j : Spins 2) :
    pairDistance (boostedRestPair P a) (boostedRestPair P b) i j = 4 * pairFraction a b := by
  unfold pairDistance
  rw [← pairFraction_boostedRestPair P hP a b i j]
  ring

/-- Polar directions can be removed simultaneously for every spin entry
and every active arity on the prescribed conserving measures. -/
theorem activeBands_offPairPoles {c : Constants} {x : Realized c} (p : Packets x)
    (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∀ᵐ z ∂p.measure r s, OffPairPoles r s z.1 z.2 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  rcases r with _ | r <;> rcases s with _ | s <;> try exact Eventually.of_forall fun _ => trivial
  rw [show p.measure 2 2 = pairRestConservingMeasure from
    conservation_unique (p.coarea 2 2 (by decide) (by decide)) pairRestConservingMeasure_spec]
  let ν : Measure (Four × (Angle × Angle)) :=
    (volume.restrict futureCone).prod (phaseTwo.prod phaseTwo)
  have hP : ∀ᵐ z ∂ν, z.1 ∈ futureCone :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem isOpen_futureCone.measurableSet)
  have hangle : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, 0 < pairFraction z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_pairFraction)).mpr
      (Eventually.of_forall ae_pairFraction_pos)
  have hgood : ∀ᵐ z ∂ν, OffPairPoles 2 2 (pairConservationMap z).1 (pairConservationMap z).2 := by
    filter_upwards [hP, Measure.quasiMeasurePreserving_snd.ae hangle] with z hp ha i j
    change 0 < pairDistance (boostedRestPair z.1 z.2.1) (boostedRestPair z.1 z.2.2) i j
    rw [pairDistance_boostedRestPair z.1 hp]
    positivity
  have hm : MeasurableSet {z : Shell 2 × Shell 2 | OffPairPoles 2 2 z.1 z.2} := by
    change MeasurableSet {z : Shell 2 × Shell 2 | ∀ i j, 0 < pairDistance z.1 z.2 i j}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have hdist : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
      measurable_const.sub ((measurable_pairCos i j).pow_const 2)
    exact measurableSet_lt measurable_const hdist
  have hmap := (ae_map_iff measurable_pairConservationMap.aemeasurable hm).mpr hgood
  exact Measure.ae_smul_measure hmap _

end QG.Scalar.Scattering
