import QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedTrainEntropy
import QG.Scalar.BlackHoles.Records.Memory.Coordinates

/-! The literal old suffix and the bounded matrix units of the old cut. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ}

/-- At admission the whole old register is received and no guide has arrived. -/
theorem admission_cut_eq_old (Q : Plan M A i h d ε C δ) (hR : 0 < R) :
    Q.tape.through 120 = Q.radiation.old := by
  ext j
  simp only [Tape.through, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hj => ?_, fun hj => Q.radiation.oldDates j hj⟩
  by_contra hn
  have hf := (Set.ext_iff.mp Q.radiation.split j).not.mp hn
  obtain ⟨⟨u, k⟩, rfl⟩ := Classical.not_not.mp hf
  change Q.tape.time (Q.radiation.fresh u k) ≤ 120 at hj
  rw [Q.radiation.newDates] at hj
  exact (admission_lt_recv Q hR u).not_ge hj

/-- The unreceived old suffix is the union of later train sites and
the old labels that have no train-lattice address and arrive at the join. -/
theorem oldSuffix_eq_lattice_and_join (Q : Plan M A i h d ε C δ) (hR : 0 < R)
    {y : ℝ} (hy : y < 120) :
    let place := Q.oldList.fromLattice.trans
      (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n)
    Q.tape.through 120 \ Q.tape.through y =
      ((Finset.univ.filter fun k : Fin Q.oldTrain.tape.n => y < Q.oldTrain.tape.time k).map place) ∪
        (Q.radiation.old \ Finset.univ.map place) := by
  intro place
  rw [admission_cut_eq_old Q hR, preAdmission_cut_eq Q hR hy]
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
    Tape.through, Finset.mem_filter, Finset.mem_univ, true_and]
  have hinj : Function.Injective place := place.injective
  have hmem (k : Fin Q.oldTrain.tape.n) : place k ∈ Q.radiation.old :=
    (Q.oldList.fromLattice k).property
  constructor
  · rintro ⟨hj, hnot⟩
    by_cases haddress : ∃ k, place k = j
    · obtain ⟨k, rfl⟩ := haddress
      exact Or.inl ⟨k, lt_of_not_ge fun hk => hnot ⟨k, hk, rfl⟩, rfl⟩
    · exact Or.inr ⟨hj, haddress⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨hj, hnot⟩)
    · exact ⟨hmem k, fun ⟨l, hl, he⟩ => hk.not_ge (hinj he ▸ hl)⟩
    · exact ⟨hj, fun ⟨l, _, he⟩ => hnot ⟨l, he⟩⟩

/-- Equality on all bounded digit matrix units, including the overflow
labels, implies equality of the two linear pulls on the exact register. -/
theorem linear_pull_eq_of_digit_matrixUnits {ι : Type} [Fintype ι]
    {H : Hilbert} (Φ Ψ : Op (Register ι) →L[ℂ] Op H)
    (hunit : ∀ a b, Φ (mu a b) = Ψ (mu a b)) : Φ = Ψ := by
  apply ContinuousLinearMap.ext
  intro T
  nth_rw 1 [expand_mu T]
  conv_rhs => rw [expand_mu T]
  simp only [map_sum, map_smul, hunit]

end QG.Scalar.Records
