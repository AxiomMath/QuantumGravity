import QG.Scalar.BlackHoles.Records.Release.OldRegisterSuffix
import QG.Scalar.BlackHoles.Records.Memory.MeasuredSuffixEntropy
import QG.Scalar.BlackHoles.Records.Release.OldTrainSuffix

/-! Split the measured suffix into transported train sites and join-only sites. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Canonical.BH.Page (curve)

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- The literal measured suffix has the mapped train suffix as a subcut.
The complementary subcut within it is independent of the pre-admission date. -/
theorem oldSuffix_lattice_subcut (Q : Plan M A i h d ε C δ) (hR : 0 < R) {y : ℝ}
    (hy : y < 120) :
    let place := Q.oldList.fromLattice.trans
      (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n)
    let lattice := (Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y).map place
    let suffix := Q.tape.through 120 \ Q.tape.through y
    lattice ⊆ suffix ∧ suffix \ lattice = Q.radiation.old \ Finset.univ.map place := by
  intro place lattice suffix
  have htrain : Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y =
      Finset.univ.filter (fun k : Fin Q.oldTrain.tape.n => y < Q.oldTrain.tape.time k) := by
    ext j
    simp only [Tape.through, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le, (Q.oldTrain.dated j).1.2]
  have hsplit : suffix = lattice ∪ (Q.radiation.old \ Finset.univ.map place) := by
    simpa only [suffix, lattice, htrain, place] using oldSuffix_eq_lattice_and_join Q hR hy
  have hdis : Disjoint lattice (Q.radiation.old \ Finset.univ.map place) := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_sdiff.mp hj').2 (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  rw [hsplit]
  refine ⟨Finset.subset_union_left, ?_⟩
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hj, hn⟩ => hj.resolve_left hn,
    fun ⟨hj, hn⟩ => ⟨Or.inr ⟨hj, hn⟩, fun hl => (Finset.disjoint_left.mp hdis hl) (Finset.mem_sdiff.mpr ⟨hj, hn⟩)⟩⟩

/-- The mounted train-suffix upper reading and one join-only upper reading
suffice for the whole old suffix, on the same final-record state. -/
theorem centralOldSuffix_entropy_upper_of_parts (V : Run Q r) (ν : State Q.tape.H)
    {y latticeError joinError : ℝ} (hR : 0 < R) (hy : y < 120)
    (hlattice :
      let place := Q.oldList.fromLattice.trans
        (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n)
      ∃ L, V.read.d.size ν ((Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y).map place) L ∧
        L / R ^ 2 ≤ curve B.pair F i 120 - curve B.pair F i y + latticeError)
    (hjoin :
      let place := Q.oldList.fromLattice.trans
        (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n)
      ∃ J, V.read.d.size ν (Q.radiation.old \ Finset.univ.map place) J ∧
        J / R ^ 2 ≤ joinError) :
    ∃ T, V.read.d.size ν (Q.tape.through 120 \ Q.tape.through y) T ∧
      T / R ^ 2 ≤ curve B.pair F i 120 - curve B.pair F i y + latticeError + joinError := by
  obtain ⟨hsub, hdiff⟩ := oldSuffix_lattice_subcut Q hR hy
  obtain ⟨L, hL, hLup⟩ := hlattice
  obtain ⟨J, hJ, hJup⟩ := hjoin
  rw [← hdiff] at hJ
  let S := Q.tape.through 120 \ Q.tape.through y
  let : FiniteDimensional ℂ (V.read.d.H S).E :=
    FiniteDimensional.of_injective (V.occupiedRead.coords.layout S).symm.toLinearEquiv.toLinearMap
      (V.occupiedRead.coords.layout S).symm.injective
  obtain ⟨a, ha₀⟩ := channelState (V.read.d.split S).left ν
  have ha : V.read.d.size ν S (entropy a) := ⟨a, fun T => (ha₀ T).symm, finiteEntropy a⟩
  obtain ⟨L', hL', hsum⟩ := installedSize_subadditive V.occupiedRead.coords hsub ν ha hJ
  rw [measuredSize_unique V.read.d hL' hL] at hsum
  have hscaled := div_le_div_of_nonneg_right hsum (sq_nonneg R)
  rw [add_div] at hscaled
  exact ⟨entropy a, ha, by linarith only [hscaled, hLup, hJup]⟩

end QG.Scalar.Records
