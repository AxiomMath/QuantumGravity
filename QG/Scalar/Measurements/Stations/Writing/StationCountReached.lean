import QG.Scalar.Measurements.Stations.Writing.StationCountRect
import QG.Scalar.Measurements.Stations.Writing.StationCountSlice
import QG.Scalar.Measurements.Stations.Writing.StationCountProbe
import QG.Scalar.Measurements.Stations.Writing.StationWeylEvolution

/-! The first number form along an ordinary path, including an inserted matrix. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private physicalExpVec_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {K Y : Hilbert} {J : Split x.H K Y}
    {A : Op Y} {C : ℝ}

theorem StationSplitNumberBound.mono {v : Y.E} {B D : ℝ}
    (h : StationSplitNumberBound x J v B) (hBD : B ≤ D) :
    StationSplitNumberBound x J v D :=
  ⟨h.1.trans hBD,fun s => (h.2 s).trans (pow_le_pow_left₀ h.1 hBD _)⟩

/-- A square-sum commutator bound charges a single vacuum column with
arbitrary equipment. The bound is homogeneous in that equipment input. -/
theorem StationWeylCost.number (x : Realized c) {J : Split x.H K Y}
    (h : StationWeylCost (originalSectors x) J A C) (z : K.E) :
    StationSplitNumberBound x J (A (J.pair x.F.o z)) ((‖A‖+C)*‖z‖) := by
  let S := originalSectors x
  let v := J.pair S.vac z
  have ho : x.F.o = S.vac := physicalExpVec_eq x.F zero_amplitude
  have hn : ‖v‖ = ‖z‖ := by simp only [v,pairNorm,S.vac_norm,one_mul]
  rw [ho]
  obtain ⟨ι,⟨B⟩⟩ := QG.Scalar.Laboratory.oneDateCappedScreen_existsBasis
  obtain ⟨κ,E,_⟩ := exists_hilbertBasis ℂ K.E
  let f (i : ι) := QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)
  have hf (i : ι) : Amplitude (f i) := QG.Scalar.Laboratory.oneDateCappedScreenProbe_valid 0 1 (B i)
  let L₀ (i : ι) := Classical.choice (QG.Scalar.Laboratory.oneDateLadder_exists S (hf i))
  choose a b ha using fun i j => h.slice (hf i) (L₀ i) z (E j)
  have hPrice : ‖A v‖ + C*‖v‖ ≤ (‖A‖+C)*‖z‖ := by
    rw [add_mul,← hn]
    exact add_le_add (A.le_opNorm v) le_rfl
  apply StationSplitNumberBound.mono _ hPrice
  apply stationCountRect x J B E L₀ (A v) a b (mul_nonneg h.1 (norm_nonneg v))
    (fun i j => (ha i j).1)
  let q (i : ι) (t : ℝ) := stationCountQuotient S J (f i) (A v) t -
    A (stationCountQuotient S J (f i) v t)
  refine stationCountRectangleLimit J E q a (fun i j => (ha i j).2) ?_
  intro s t ht
  exact h.row (fun i : ↥s => f i.val) v ht ⟨abs_nonneg t,
    fun i => Fields.line_valid (hf i.val) t,fun _ hg => stationCountProbe B s t hg⟩

/-- Costs for all stopped evolutions and their inverses. -/
theorem stationEvolvedNumber (x : Realized c) (J : Split x.H K Y)
    (U : ℝ → Unitary Y Y) (G : ℝ → Op Y) {a b : ℝ} (hC : 0 ≤ C)
    (hStart : ∀ v, U a v = v)
    (hU : ∀ s ∈ Set.Icc a b, ∀ v, HasDerivAt (fun r => U r v) (G s (U s v)) s)
    (hG : ∀ s ∈ Set.Icc a b, StationWeylCost (originalSectors x) J (G s) C)
    (t : ℝ) (ht : t ∈ Set.Icc a b) (z : K.E) :
    let v := J.pair x.F.o z
    let D := (1+(t-a)*C)*‖z‖
    StationSplitNumberBound x J (U t v) D ∧ StationSplitNumberBound x J ((U t).symm v) D := by
  obtain ⟨hu,hv⟩ := StationWeylCost.evolve U G hC hStart hU hG t ht
  have h (V : Unitary Y Y) (hw : StationWeylCost (originalSectors x) J (unitaryOp V) ((t-a)*C)) :
      StationSplitNumberBound x J (V (J.pair x.F.o z)) ((1+(t-a)*C)*‖z‖) := by
    have hn : ‖unitaryOp V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v => (V.norm_map v).le.trans_eq (one_mul _).symm
    exact (hw.number x z).mono (mul_le_mul_of_nonneg_right (add_le_add hn le_rfl) (norm_nonneg _))
  exact ⟨h _ hu,h _ hv⟩

end QG.Scalar.Measurements.Stations
