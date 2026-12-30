import QG.Scalar.Measurements.Stations.Pulses.StationPulseStock
import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! The lifted writer projections characterize the bare input with an arbitrary idle. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000

open Records (swapLegs split_commute right_outer)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationLevel_pos from QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
open private pairWith_left_adjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

theorem stationAppliedIdle {N : ℕ} (k : Scale N)
    {τ Key' Group' Slot' : Type} [Fintype τ] [Fintype Key'] [Fintype Group'] [Fintype Slot']
    {Z I V : Hilbert} (d : Fin k.s → Unit) (d' : Group' → Slot') :
    let H := StationEquipment k.Ports (Key k) (Fin k.s) Unit
    let H' := StationEquipment τ Key' Group' Slot'
    let e := stationEquipmentBasis τ Key' Group' Slot' ((0,fun _ => true),d')
    ∀ (X : Split H H' Z) (U : Split Z I V) (Q : Fin k.s → Op H),
      (∀ i, (Q i).adjoint = Q i ∧ Q i * Q i = Q i) →
      (∀ i j, Commute (Q i) (Q j)) →
      (∀ i b, Q i (stationLetterWord (Key := Key k) d k.level b) =
        stationLetterWord d k.level b) →
      (∀ v : H.E, (∀ i, Q i v = v) →
        ∃ z : k.Codewords → ℂ, v = ∑ b, z b • stationLetterWord (Key := Key k) d k.level b) →
    let P := fun j => U.left.pull (X.left.pull (Q j) * X.right.pull (outer e e))
    (∀ i, (P i).adjoint = P i ∧ P i * P i = P i) ∧
    (∀ i j, Commute (P i) (P j)) ∧
    ∀ {c : Constants} (x : Realized c) {Y : Hilbert} (R : Split x.H V Y),
      let inputs := stationBareInput x X U R d d' k.level
      (∀ v ∈ inputs, ∀ i, R.right.pull (P i) v = v) ∧
      ∀ u : V.E, ‖u‖ ≤ 1 → (∀ i, P i u = u) → R.pair x.o u ∈ inputs := by
  intro H H' e X U Q hQ hComm hWord hRange P
  let writer (b : k.Codewords) : H.E := stationLetterWord (Key := Key k) d k.level b
  let column (b : k.Codewords) : Z.E := X.pair (writer b) e
  let reader : Op H' := outer e e
  let E := X.right.pull reader
  let A (i : Fin k.s) := X.left.pull (Q i)
  let C (i : Fin k.s) := A i * E
  have he : ⟪e, e⟫_ℂ = 1 := by
    dsimp only [e]
    rw [stationBasis_inner, ite_eq_left rfl]
  have hReaderFix : reader e = e := by
    simp only [reader, outer, InnerProductSpace.rankOne_apply, he, one_smul]
  have hReaderIdem : reader * reader = reader := by
    apply ContinuousLinearMap.ext
    intro v
    change reader (reader v) = reader v
    change reader (⟪e, v⟫_ℂ • e) = ⟪e, v⟫_ℂ • e
    rw [map_smul, hReaderFix]
  have hEAdj : E.adjoint = E := by
    change (X.right.pull reader).adjoint = X.right.pull reader
    rw [← pullAdjoint X.right.toOperation, show reader.adjoint = reader from
      InnerProductSpace.adjoint_rankOne _ _]
  have hEIdem : E * E = E := by
    change (swapLegs X).left.pull reader * (swapLegs X).left.pull reader = _
    rw [stationLeft_mul, hReaderIdem]
    rfl
  have hAAdj (i : Fin k.s) : (A i).adjoint = A i := by
    change (X.left.pull (Q i)).adjoint = X.left.pull (Q i)
    rw [← pullAdjoint X.left.toOperation, (hQ i).1]
  have hAIdem (i : Fin k.s) : A i * A i = A i := by
    change X.left.pull (Q i) * X.left.pull (Q i) = X.left.pull (Q i)
    rw [stationLeft_mul, (hQ i).2]
  have hAE (i : Fin k.s) : Commute (A i) E := split_commute X (Q i) reader
  have hAComm (i j : Fin k.s) : Commute (A i) (A j) := by
    show X.left.pull (Q i) * X.left.pull (Q j) = X.left.pull (Q j) * X.left.pull (Q i)
    rw [stationLeft_mul, stationLeft_mul, (hComm i j).eq]
  have hCAdj (i : Fin k.s) : (C i).adjoint = C i := by
    change ((A i).comp E).adjoint = A i * E
    rw [ContinuousLinearMap.adjoint_comp, hEAdj, hAAdj]
    exact (hAE i).eq.symm
  have hCIdem (i : Fin k.s) : C i * C i = C i := by
    change (A i * E) * (A i * E) = A i * E
    rw [(hAE i).symm.mul_mul_mul_comm, hAIdem, hEIdem]
  have hCComm (i j : Fin k.s) : Commute (C i) (C j) :=
    ((hAComm i j).mul_right (hAE i)).mul_left ((hAE j).symm.mul_right (Commute.refl E))
  have hCColumn (i : Fin k.s) (b : k.Codewords) : C i (column b) = column b := by
    change (X.left.pull (Q i) * X.right.pull reader) (X.pair (writer b) e) = _
    rw [mul_apply_eq_comp, X.second, hReaderFix, X.first, hWord i b]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (U.left.pull (C i)).adjoint = U.left.pull (C i) ∧
      U.left.pull (C i) * U.left.pull (C i) = U.left.pull (C i)
    constructor
    · rw [← pullAdjoint U.left.toOperation, hCAdj]
    · rw [stationLeft_mul, hCIdem]
  · intro i j
    show U.left.pull (C i) * U.left.pull (C j) = U.left.pull (C j) * U.left.pull (C i)
    rw [stationLeft_mul, stationLeft_mul, (hCComm i j).eq]
  intro c x Y R inputs
  constructor
  · intro v hv i
    obtain ⟨_, w, hw⟩ := hv
    rw [hw, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [R.second]
    change R.pair x.o (U.left.pull (C i) (U.pair (column b) (w b))) = _
    rw [U.first, hCColumn]
  intro u hn hu
  let M : Op Z := ∑ b, outer (column b) (column b)
  have hInner (b r : k.Codewords) :
      ⟪column b, column r⟫_ℂ = if b = r then 1 else 0 := by
    change ⟪X.pair (writer b) e, X.pair (writer r) e⟫_ℂ = _
    rw [X.inner, he, mul_one]
    exact stationLetterWord_inner (Key := Key k) d (stationLevel_pos k) b r
  have hMColumn (b : k.Codewords) : M (column b) = column b := by
    simp only [M, sum_apply, outer, InnerProductSpace.rankOne_apply, hInner]
    rw [Finset.sum_eq_single b]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  have hMFixed (z : Z.E) (hz : ∀ i, C i z = z) : M z = z := by
    have hA (i : Fin k.s) : A i z = z := by
      have hProduct : A i * C i = C i := by
        change A i * (A i * E) = A i * E
        rw [← mul_assoc, hAIdem]
      calc
        A i z = A i (C i z) := congrArg (A i) (hz i).symm
        _ = C i z := DFunLike.congr_fun hProduct z
        _ = z := hz i
    let i : Fin k.s := ⟨0, k.usable.1⟩
    have hE : E z = z := by
      have hProduct : E * C i = C i := by
        change E * (A i * E) = A i * E
        rw [← mul_assoc, (hAE i).eq.symm, mul_assoc, hEIdem]
      calc
        E z = E (C i z) := congrArg E (hz i).symm
        _ = C i z := DFunLike.congr_fun hProduct z
        _ = z := hz i
    let v := (pairWith X e).adjoint z
    have hv (i : Fin k.s) : Q i v = v := by
      change Q i ((pairWith X e).adjoint z) = (pairWith X e).adjoint z
      rw [← pairWith_left_adjoint X, show X.left.pull (Q i) z = z from hA i]
    obtain ⟨a, ha⟩ := hRange v hv
    have hzExpand : z = ∑ b, a b • column b := by
      calc
        z = E z := hE.symm
        _ = pairWith X e v := by
          change X.right.pull (outer e e) z = _
          rw [right_outer, ContinuousLinearMap.comp_apply]
        _ = ∑ b, a b • column b := by rw [ha, map_sum]; simp only [map_smul]; rfl
    rw [hzExpand, map_sum]
    simp only [map_smul, hMColumn]
  have hLiftFixed : U.left.pull M u = u := by
    apply eqByTotal (pairTotal U)
    rintro ⟨z,t⟩
    change ⟪pairWith U t z, U.left.pull M u⟫_ℂ = ⟪pairWith U t z, u⟫_ℂ
    rw [← (pairWith U t).adjoint_inner_right, ← (pairWith U t).adjoint_inner_right z u,
      pairWith_left_adjoint U, hMFixed]
    intro i
    rw [← pairWith_left_adjoint U, show U.left.pull (C i) u = u from hu i]
  let idle (b : k.Codewords) : I.E := (pairWith (swapLegs U) (column b)).adjoint u
  have hExpand : u = ∑ b, U.pair (column b) (idle b) := by
    calc
      u = U.left.pull M u := hLiftFixed.symm
      _ = _ := by
        rw [show M = ∑ b, outer (column b) (column b) from rfl, map_sum, sum_apply]
        apply Finset.sum_congr rfl
        intro b _
        change (swapLegs U).right.pull (outer (column b) (column b)) u = _
        rw [right_outer, ContinuousLinearMap.comp_apply]
        rfl
  refine ⟨?_, idle, ?_⟩
  · rw [pairNorm, Cutoffs.vacuumNorm x.D, one_mul]
    exact hn
  · let ground := pairWith (swapLegs R) x.o
    calc
      R.pair x.o u = ∑ b : k.Codewords, ground (U.pair (column b) (idle b)) := by
        change ground u = _
        rw [← map_sum, ← hExpand]
      _ = _ := by
        apply Finset.sum_congr
        · ext b
          simp
        · intro b _
          rfl

end QG.Scalar.Measurements.Stations
