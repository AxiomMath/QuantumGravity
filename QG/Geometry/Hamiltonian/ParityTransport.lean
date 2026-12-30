import QG.Geometry.Constraints.Covariance
import QG.Geometry.Hamiltonian.WeightedParity

/-! Momentum reversal and scalar reflection act on the same weighted
TT ball. Test-label identities extend by continuity on that ball. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Parity
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} (e : Parity)

theorem momentum_weighted {s : ℕ} (Z : FreeData s) :
    (readData (e.dataMap s Z)).momentum3 =
      match e with
      | .reversal => -(readData Z).momentum3
      | .scalar => (readData Z).momentum3 := by
  cases e with
  | scalar =>
    have hφ : (readData (scalar.dataMap s Z)).phi = -(readData Z).phi :=
      funext fun x => map_neg (sobEval (s+2) 0 x) Z.1.2
    have hπ : (readData (scalar.dataMap s Z)).pi = -(readData Z).pi :=
      funext fun x => map_neg (sobEval (s+1) 1 x) Z.2.2
    simp only [Fields.momentum3, Fields.translation, hφ, hπ, Pi.neg_apply, partialD_neg, neg_mul_neg]
    rfl
  | reversal =>
    have hp : (readData (reversal.dataMap s Z)).p = -(readData Z).p :=
      funext fun i => funext fun j => funext fun x => map_neg (sobEval (s+1) 1 x) (Z.2.1 i j)
    have hπ : (readData (reversal.dataMap s Z)).pi = -(readData Z).pi :=
      funext fun x => map_neg (sobEval (s+1) 1 x) Z.2.2
    simp only [Fields.momentum3, Fields.translation, hp, hπ, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, ← neg_add, integral_neg, ← WithLp.toLp_neg, Pi.neg_def]
    rfl

private theorem read_map {s : ℕ} (u : Unknown s) :
    readPotential (e.potentialMap s u) = e.potentials (readPotential u) := by
  rw [e.potentialMap_apply, e.read_unknown]

private theorem test_common (D : ReductionBall c) (z : Label)
    (hz : ‖includeLabel 5 z‖ < D.radius) :
    let Z := includeLabel 5 z
    let S := einsteinGerm c 5
    let G := einsteinGauge c 5
    S.solve (e.dataMap 5 Z) = e.potentialMap 5 (S.solve Z) ∧
      G.correction (e.dataMap 5 Z) = e.potentialMap 5 (G.correction Z) := by
  intro Z S G
  have ht : (readData Z).IsTT := by
    rw [show Z = includeLabel 5 z from rfl, readData_include]
    exact fields_tt z
  have h := D.reduced Z hz ht
  have h' := D.reduced (e.dataMap 5 Z) (by rwa [e.norm_dataMap]) (e.dataMap_tt ht)
  have ha : readData (e.dataMap 5 Z) = fields (e.act z) := by
    rw [show Z = includeLabel 5 z from rfl, e.dataMap_label, readData_include]
  have hc : Constraints c z (readPotential (S.solve Z)) := by
    rw [← fields_constraints, ← readData_include 5 z]
    exact h.constraints
  have hs : S.solve (e.dataMap 5 Z) = e.potentialMap 5 (S.solve Z) := by
    apply Eq.symm
    apply h'.unique
    · rw [e.norm_potentialMap]
      exact h.small
    · rw [ha, e.read_map]
      exact e.constraints hc
  refine ⟨hs, ?_⟩
  have hg : PreservesGauge c (fields z) (readPotential (S.solve Z))
      (readPotential (G.correction Z)) := by
    rw [← readData_include 5 z]
    exact (h.preserves _).mpr rfl
  apply Eq.symm
  apply (h'.preserves _).mp
  change PreservesGauge c _ (readPotential (S.solve (e.dataMap 5 Z))) _
  rw [ha, hs, e.read_map, e.read_map]
  exact e.preserves hg

theorem weighted_common (D : ReductionBall c) {Z : FreeData 5}
    (ht : (readData Z).IsTT) (hz : ‖Z‖ < D.radius) :
    let S := einsteinGerm c 5
    let G := einsteinGauge c 5
    S.solve (e.dataMap 5 Z) = e.potentialMap 5 (S.solve Z) ∧
    G.correction (e.dataMap 5 Z) = e.potentialMap 5 (G.correction Z) ∧
    S.energy (e.dataMap 5 Z) = S.energy Z := by
  intro S G
  let f := fun W => (S.solve W, G.correction W)
  let P := (e.potentialMap 5).prodMap (e.potentialMap 5)
  have ha {W : FreeData 5} (hw : ‖W‖ < D.radius) (h : (readData W).IsTT) :
      ContinuousAt f W :=
    (D.reduced W hw h).solution.continuousAt.prodMk
      (D.reduced W hw h).lapse_shift.continuousAt
  have hb : ContinuousAt (f ∘ e.dataMap 5) Z :=
    (ha (by rwa [e.norm_dataMap]) (e.dataMap_tt ht)).comp (e.dataMap 5).continuous.continuousAt
  have hc : ContinuousAt (P ∘ f) Z := P.continuous.continuousAt.comp (ha hz ht)
  obtain ⟨W, hW, hl⟩ := mem_closure_iff_seq_limit.mp (tt_approx Z ht)
  have he : f (e.dataMap 5 Z) = P (f Z) := by
    apply tendsto_nhds_unique_of_eventuallyEq (hb.tendsto.comp hl) (hc.tendsto.comp hl)
    filter_upwards [hl.norm.eventually_lt_const hz] with n hn
    obtain ⟨z, he⟩ := hW n
    change f (e.dataMap 5 (W n)) = P (f (W n))
    rw [← he] at hn ⊢
    exact Prod.ext (e.test_common D z hn).1 (e.test_common D z hn).2
  have hs : S.solve (e.dataMap 5 Z) = e.potentialMap 5 (S.solve Z) := congrArg Prod.fst he
  refine ⟨hs, congrArg Prod.snd he, ?_⟩
  rw [SolutionGerm.energy, hs, e.read_map]
  cases e <;> rfl

end QG.Geometry.Parity
