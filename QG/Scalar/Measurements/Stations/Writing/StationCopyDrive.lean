import QG.Scalar.Measurements.Stations.Writing.StationCopyDeriv
import QG.Scalar.Measurements.Stations.Writing.StationCopyChange
import QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-! Ordinary prefix evolutions with one field and with a separate field per band. -/

noncomputable section

open Set QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {K Y : Hilbert} {α : Type} [Fintype α]

/-- Sum the returned commands on their assigned fields, including the
original equipment. Different dates may act on the same field. -/
def stationCopyDrive (R : Split x.H K Y) (Q : α → StationCopy x) (G : α → Op Y) : Op Y :=
  ∑ i, ((Q i).install R).left.pull (G i)

private theorem stationSumSolution (G : α → ℝ → Op Y) (M : α → ℝ)
    (ha : ∀ i s, (G i s).adjoint = -G i s) (hb : ∀ i s, ‖G i s‖ ≤ M i)
    (hc : ∀ i v, Continuous (fun t => G i t v)) (a : ℝ) :
    (∀ s, ‖∑ i, G i s‖ ≤ ∑ i, M i) ∧
    ∃ U : ℝ → Unitary Y Y, (∀ v, U a v = v) ∧
      ∀ s v, HasDerivAt (fun t => U t v) ((∑ i, G i s) (U s v)) s := by
  have h (s : ℝ) : ‖∑ i, G i s‖ ≤ ∑ i, M i :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i s)
  refine ⟨h,Fields.exists_strongUnitaryEvolution (fun s => ∑ i, G i s)
    (fun s => ?_) (fun v => ?_) (fun _ _ => ?_) a⟩
  · simp only [map_sum,ha,Finset.sum_neg_distrib]
  · simp only [sum_apply]
    exact continuous_finsetSum _ (fun i _ => hc i v)
  · exact ⟨⟨_,(norm_nonneg _).trans (h a)⟩,fun s _ => h s⟩

/-- Solve both equations at once. The generator for each independent
field uses the original command on its whole trajectory. -/
theorem stationCopySolutions (R : Split x.H K Y) (Q : α → StationCopy x)
    (G : α → ℝ → Op Y) (M : α → ℝ) (ha : ∀ i s, (G i s).adjoint = -G i s)
    (hb : ∀ i s, ‖G i s‖ ≤ M i) (hc : ∀ i v, Continuous (fun t => G i t v)) (a : ℝ) :
    (∀ s, ‖∑ i, G i s‖ ≤ ∑ i, M i) ∧
    ∃ U V : ℝ → Unitary Y Y, (∀ v, U a v = v) ∧ (∀ v, V a v = v) ∧
      (∀ s v, HasDerivAt (fun t => U t v) ((∑ i, G i s) (U s v)) s) ∧
      ∀ s v, HasDerivAt (fun t => V t v) (stationCopyDrive R Q (fun i => G i s) (V s v)) s := by
  obtain ⟨h,U,hu,hU⟩ := stationSumSolution G M ha hb hc a
  let P (i : α) := (Q i).install R
  let F (i : α) (s : ℝ) := (P i).left.pull (G i s)
  have hFa (i : α) (s : ℝ) : (F i s).adjoint = -F i s := by
    exact (pullAdjoint (P i).left.toOperation _).symm.trans (by rw [ha,map_neg])
  have hFb (i : α) (s : ℝ) : ‖F i s‖ ≤ M i :=
    (pullNorm (P i).left.toOperation _).trans (hb i s)
  have hFc (i : α) (v : Y.E) : Continuous fun t => F i t v :=
    continuous_iff_continuousAt.mpr fun _ =>
      splitLeft_strong (P i) (hb i) (fun u => (hc i u).continuousAt) v
  obtain ⟨_,V,hv,hV⟩ := stationSumSolution F M hFa hFb hFc a
  exact ⟨h,U,V,hu,hv,hU,hV⟩

/-- Every prefix has one estimate after any earlier word of bounded
Weyl cost. The only date-dependent tests are on the individual commands. -/
theorem stationCopyEvolve (R : Split x.H K Y) (P : StationCopy x) (Q : α → StationCopy x)
    (U V : ℝ → Unitary Y Y) (G : α → ℝ → Op Y) {a b M : ℝ}
    (hb : ∀ s, ‖∑ i, G i s‖ ≤ M) (hu : ∀ v, U a v = v) (hv : ∀ v, V a v = v)
    (hU : ∀ s v, HasDerivAt (fun t => U t v) ((∑ i, G i s) (U s v)) s)
    (hV : ∀ s v, HasDerivAt (fun t => V t v) (stationCopyDrive R Q (fun i => G i s) (V s v)) s)
    (C δ : α → ℝ)
    (hG : ∀ s ∈ Icc a b, ∀ i, StationWeylCost (originalSectors x) R (G i s) (C i))
    (hΔ : ∀ s ∈ Icc a b, ∀ i, StationColumnChange x R ((P.install R).left.pull (G i s))
      (((Q i).install R).left.pull (G i s)) (δ i))
    (t : ℝ) (ht : t ∈ Icc a b) :
    StationWeylCost (originalSectors x) R (unitaryOp (U t)) ((t-a)*∑ i, C i) ∧
    StationColumnChange x R ((P.install R).left.pull (unitaryOp (U t))) (unitaryOp (V t))
      ((t-a)*(∑ i, δ i)*(1+(t-a)*∑ i, C i)) := by
  let F (s : ℝ) := ∑ i, G i s
  have hF (s : ℝ) (hs : s ∈ Icc a b) :
      StationWeylCost (originalSectors x) R (F s) (∑ i, C i) :=
    StationWeylCost.sum _ _ _ (fun i _ => hG s hs i)
  have hC := (hF t ht).1
  refine ⟨(StationWeylCost.evolve U F hC hu (fun s _ => hU s) hF t ht).1,?_⟩
  let W (s : ℝ) := stationPrefixIdleLift (P.install R) (U s)
  have hw : unitaryOp (U a) = 1 := ContinuousLinearMap.ext hu
  have hw' (v : Y.E) : W a v = v := by
    have h : unitaryOp (W a) = 1 := by
      dsimp only [W]
      rw [stationPrefixIdleLift_op,hw,(P.install R).left.total]
    exact DFunLike.congr_fun h v
  have hW := stationCopyDerivative (P.install R) U F ((norm_nonneg _).trans (hb a)) hb hU
  have hδ : 0 ≤ ∑ i, δ i := Finset.sum_nonneg fun i _ => (hΔ t ht i).1
  rw [← stationPrefixIdleLift_op]
  refine StationColumnChange.evolve W V (fun s => (P.install R).left.pull (F s))
    (fun s => stationCopyDrive R Q (fun i => G i s)) hC hδ hw' hv
    (fun s _ => hW.2 s) (fun s _ => hV s) (fun s hs => P.cost R (hF s hs)) ?_ t ht
  intro s hs
  dsimp only [F]
  rw [map_sum]
  exact StationColumnChange.sum _ _ _ _ (fun i _ => hΔ s hs i)

end QG.Scalar.Measurements.Stations
