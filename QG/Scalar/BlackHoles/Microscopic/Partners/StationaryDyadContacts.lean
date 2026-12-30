import QG.Scalar.BlackHoles.Microscopic.Partners.DyadicMixerSelection
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryMixerSelection

/-! Simultaneous drainage and joint tests on a single dyad. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic

variable {K : Type*} [Fintype K] {s : K → IdleLaw.Setting} {d : ∀ i, Mesh (s i)}
  {F : Barrier} (allocation : ∀ i, Allocation (d i))
  (levels : K → Finset ℕ)

private abbrev dimensions (i : K) (m : levels i) := dimension (d i) m.val

private def testedMixer (i : K) (G : StationaryContactData (d i)) :
    MixerTuple (dimensions (d := d) levels i) :=
  fun m => ⟨G.mix m.val, G.unitary m.val⟩

/-- All local and coupled strict tests can be retained while completing
every finite tuple to a draining stationary contact. The product uses
the actual Haar law at each live key, even when the dimensions vary. -/
theorem exists_stationaryDyadContacts (base : ∀ i, StationaryContactData (d i))
    (hRadiates : ∀ i m, main (d i) m ∨ lowRange (d i) m →
      ∃ k, ordinaryVacuumResidual (allocation i) F m k < 1)
    (good : ∀ i, Set (MixerTuple (dimensions (d := d) levels i)))
    (hgood : ∀ i, IsOpen (good i))
    (joint : Set (∀ i, MixerTuple (dimensions (d := d) levels i))) (hjoint : IsOpen joint)
    (hbudget : (∑ i, mixerTupleHaar (dimensions (d := d) levels i) (good i)ᶜ) +
      Measure.pi (fun i => mixerTupleHaar (dimensions (d := d) levels i)) jointᶜ < 1) :
    ∃ G : ∀ i, StationaryContactData (d i),
      (∀ i, testedMixer levels i (G i) ∈ good i) ∧
      (fun i => testedMixer levels i (G i)) ∈ joint ∧
      ∀ i m, 0 < m → Tendsto
        (fun n : ℕ => ‖stationaryVacuum (stationaryGates (G i) (allocation i) F) m ^ n‖)
        atTop (𝓝 0) := by
  let accepts : Set (∀ i, MixerTuple (dimensions (d := d) levels i)) :=
    (⋂ i, (fun z => z i) ⁻¹' good i) ∩ joint
  have hopen : IsOpen accepts :=
    (isOpen_iInter_of_finite fun i => (hgood i).preimage (continuous_apply i)).inter hjoint
  obtain ⟨z, hz, hzjoint⟩ :=
    exists_commonDyadMixer (dimensions (d := d) levels) (fun i => (good i)ᶜ)
      (fun i => (hgood i).isClosed_compl.measurableSet) jointᶜ hbudget
  have hne : accepts.Nonempty :=
    ⟨z, mem_iInter.mpr (fun i => not_not.mp (hz i)), not_not.mp hzjoint⟩
  let draining (i : K) : Set (MixerTuple (dimensions (d := d) levels i)) :=
    {u | ∃ G : StationaryContactData (d i), testedMixer levels i G = u ∧
      ∀ m, 0 < m → Tendsto (fun n : ℕ => ‖stationaryVacuum
        (stationaryGates G (allocation i) F) m ^ n‖) atTop (𝓝 0)}
  have hdense (i : K) : Dense (draining i) := by
    apply dense_iff_inter_open.mpr
    intro V hV hVne
    obtain ⟨G, hG, hdecay⟩ :=
      stationary_mix_of_open (base i) (allocation i) (hRadiates i) (levels i) V hV hVne
    exact ⟨testedMixer levels i G, hG, ⟨G, rfl, hdecay⟩⟩
  obtain ⟨u, hu, haccepts⟩ :=
    (dense_pi univ (fun i _ => hdense i)).exists_mem_open hopen hne
  have hread (i : K) : u i ∈ draining i := hu i trivial
  choose G hG hdecay using hread
  refine ⟨G, fun i => (hG i).symm ▸ mem_iInter.mp haccepts.1 i, ?_, hdecay⟩
  have htuple : (fun i => testedMixer levels i (G i)) = u := funext hG
  exact htuple ▸ haccepts.2

end QG.Scalar.Microscopic
