import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixDerivative

/-! Chronological folds of sharp exchanges on pairwise disjoint groups. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {H : Hilbert} {ι Row : Type}

structure StationPrefixStep (orbit : Amp → ℝ → Op H) (B : AxisIndex ι → Op H)
    (P : ι → Op H) (I : Finset ι) where
  axes : AxisIndex ↥I → Amp
  shift : Shift (fun i => axes (i,false)) (fun i => axes (i,true))
  unitary : Unitary H H
  derivative : ∀ f, Amplitude f → ∀ v p : H.E,
    (∀ i ∈ I, P i v = v) →
    HasDerivAt (fun t => orbit (stationReturnedResidual axes f) t v) (Complex.I • p) 0 →
    HasDerivAt (fun t => orbit f t (unitary v))
      (Complex.I • unitary (p + ∑ j : AxisIndex ↥I, stationReturnedCoeff axes f j • B (j.1.val,j.2) v)) 0
  preservesCut : ∀ i ∉ I, Commute (unitaryOp unitary) (P i)
  preservesLadder : ∀ j : AxisIndex ι, j.1 ∉ I → Commute (unitaryOp unitary) (B j)

variable {orbit : Amp → ℝ → Op H} {B : AxisIndex ι → Op H}
  {P : ι → Op H} {ports : Row → Finset ι}

def stationPrefixUnused (ports : Row → Finset ι) (l : List Row) (unused : Set ι) : Set ι :=
  l.foldl (fun U i => U \ (↑(ports i) : Set ι)) unused

def stationPrefixRun (S : ∀ i, StationPrefixStep orbit B P (ports i))
    (l : List Row) (v : H.E) : H.E :=
  l.foldl (fun z i => (S i).unitary z) v

def stationPrefixRunCovariance (S : ∀ i, StationPrefixStep orbit B P (ports i)) (d : ℝ)
    (l : List Row) (C : Amp → Amp → ℝ) : Amp → Amp → ℝ :=
  l.foldl (fun D i => stationPrefixCovariance d (S i).axes D) C

/-- Fold the strong derivative and the ordinary, cross, and equipment
covariances in list order. The same cutoff operators test the whole prefix. -/
theorem stationPrefix_fold (S : ∀ i, StationPrefixStep orbit B P (ports i))
    (l : List Row) (hPair : l.Pairwise fun i j => Disjoint (ports i) (ports j))
    {unused : Set ι} {v : H.E} {C : Amp → Amp → ℝ} {d : ℝ}
    (hAvail : ∀ i ∈ l, (↑(ports i) : Set ι) ⊆ unused)
    (hCut : ∀ i ∈ unused, P i v = v)
    (M : StationPrefixMoments orbit B unused v C d) :
    Nonempty (StationPrefixMoments orbit B (stationPrefixUnused ports l unused)
      (stationPrefixRun S l v) (stationPrefixRunCovariance S d l C) d) ∧
      ∀ i ∈ stationPrefixUnused ports l unused, P i (stationPrefixRun S l v) = stationPrefixRun S l v := by
  induction l generalizing unused v C with
  | nil => exact ⟨⟨M⟩, hCut⟩
  | cons j rest ih =>
    obtain ⟨hDis, hTail⟩ := List.pairwise_cons.mp hPair
    have hJ := hAvail j (List.mem_cons_self ..)
    let U := (S j).unitary
    let next := unused \ (↑(ports j) : Set ι)
    have hNewCut (i : ι) (hi : i ∈ next) : P i (U v) = U v := by
      have h := DFunLike.congr_fun ((S j).preservesCut i hi.2).eq v
      change U (P i v) = P i (U v) at h
      rwa [hCut i hi.1, eq_comm] at h
    have hNewAvail (i : Row) (hi : i ∈ rest) : (↑(ports i) : Set ι) ⊆ next := by
      intro p hp
      exact ⟨hAvail i (List.mem_cons_of_mem _ hi) hp,
        fun hj => (Finset.disjoint_left.mp (hDis i hi)) hj hp⟩
    let new := stationPrefixMoments_step M (S j).axes (S j).shift hJ U
      (fun f hf => (S j).derivative f hf v _ (fun i hi => hCut i (hJ hi))
        (M.derivative _ (stationReturnedResidual_orthogonal (S j).axes (S j).shift hf).1))
      (fun j' hj' => (S j).preservesLadder j' hj'.2)
    exact ih hTail hNewAvail hNewCut new

end QG.Scalar.Measurements.Stations
