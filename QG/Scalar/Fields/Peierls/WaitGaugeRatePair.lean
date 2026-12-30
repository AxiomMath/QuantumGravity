import QG.Scalar.Fields.Peierls.WaitGaugeGeneratorJets
import QG.Scalar.Fields.Peierls.WaitGaugePairingNorms

/-! Mixed orthogonality for the two strong restoring gauge fields. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

/-- The canonical gauge direction from the realized strong multipliers
has square-integrable slots and L⁶ configuration slots at the same date. -/
theorem gaugeGenerator_sliceNorms
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials} {m : Function3} {Y : Vector3}
    (H : HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) m Y z.pi (partialD z.phi)) :
    CanonicalDirectionL2 (generator c z p m Y) ∧
      (∀ i j, MemLp (fun x => (generator c z p m Y x).metric i j) 6 volume) ∧
      MemLp (fun x => (generator c z p m Y x).phi) 6 volume := by
  obtain ⟨hm,hP,hφ,hπ,_⟩ := gaugeGenerator_spatialJets H
  exact ⟨⟨fun i j => (hm i j).value, fun i j => (hP i j).value, hφ.value,hπ.value⟩,
    gaugeGenerator_config_memLp_six H⟩

/-- The two generators built from strong auxiliary directions on the
same constrained slice have zero full pairing. The spatial cutoff
is removed in the critical dual norms of the actual coefficients. -/
theorem fullCanonicalForm_realizedGauge_pair
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials} {N : Function3} {V : Vector3}
    (H : HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) N V z.pi (partialD z.phi))
    (hreg : RegularState c z p) (heq : z.AdmEquations c p)
    (hφ : ContDiff ℝ 3 z.phi)
    {a b : Auxiliary 2} (ha : ContDiff ℝ ∞ (fun x : Space3 => auxShift x a))
    (hb : ContDiff ℝ ∞ (fun x : Space3 => auxShift x b)) :
    let G := generator c z p (realizeAux a).2.1 (realizeAux a).2.2
    let R := generator c z p (realizeAux b).2.1 (realizeAux b).2.2
    Integrable (fun x => pairing (G x) (R x)) ∧ fullCanonicalForm G R = 0 := by
  intro G R
  have hA := gaugeRateJetBounds_of_translation H ha
  have hB := gaugeRateJetBounds_of_translation H hb
  obtain ⟨hG,_,_⟩ := gaugeGenerator_sliceNorms hA
  obtain ⟨hR,hRm,hRφ⟩ := gaugeGenerator_sliceNorms hB
  have hS (i : AuxiliarySlot) (n : ℕ) :
      ContDiff ℝ n (fun x => scalarValue x (slot i a)) := by
    change ContDiff ℝ n (⇑(scalarDerivativeBCF [] (by simp) (slot i a)))
    rw [← auxiliarySlot_realizeAux]
    exact ((spatialJets_realizeAux_of_translation ha i).1 0).smooth n
  have hLs (i : Option Axis) :=
    gaugeScalarMultiplier_norms (slot (true,i) a) (hS (true,i))
  have hn₆ : MemLp (realizeAux a).2.1 6 volume := (hLs none).2.1
  have hnD (j : Axis) : MemLp (partialD (realizeAux a).2.1 j) 2 volume := (hLs none).2.2.1 j
  have hY₆ (j : Axis) : MemLp ((realizeAux a).2.2 j) 6 volume := (hLs (some j)).2.1
  obtain ⟨hFirst,hSecond⟩ := gaugeCutoffCoefficients_of_rateJets hA hn₆ hnD hY₆ hRm hR.momentum hRφ
  exact ⟨integrable_canonical_pairing_of_l2 hG hR,
    fullCanonicalForm_generator_pairing_zero_of_cutoffCoefficients hreg heq
      (fun i j => (H.metric i j).smooth 3) (fun i j => (H.momentum i j).smooth 2) hφ
      (hA.lapse.smooth 3) (hB.lapse.smooth 3) (fun i => (hA.shift i).smooth 3)
      (fun i => (hB.shift i).smooth 3) hG hR hFirst hSecond⟩

end QG.Scalar.Fields
