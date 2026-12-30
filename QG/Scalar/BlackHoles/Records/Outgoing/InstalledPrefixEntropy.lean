import QG.Scalar.BlackHoles.Records.Memory.EarlyRankEntropy
import QG.Scalar.BlackHoles.Records.Memory.RunSizes

/-! A typical subspace test on the actual charged pre-admission cut. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- It suffices to bound one bad projection per cut on the installed
channel. The basis of the charged space may differ from the digit basis. -/
theorem centralEarlyEntropyUpper_of_typical_effect (V : Run Q r) (ρ : State Letters)
    {tol : ℝ} (hR : 0 < R)
    (htests : ∀ y ∈ Ico (0 : ℝ) 120, y ≤ V.read.last →
      let S := Q.tape.through y
      let L := V.occupiedLabels S
      let I := occupiedIso V.occupiedRead.coords L
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (b : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (b j) (b j)
        good.Nonempty ∧
        (ρ.read (V.read.record.pull (V.read.d.read S
          (oneKraus I.toContinuousLinearMap.adjoint bad)))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) + e * Real.log (L.card : ℝ)) / R ^ 2 ≤
          Canonical.BH.Page.curve B.pair F i y + tol) :
    CentralEarlyEntropyUpper V ρ tol := by
  intro ν hν y hy hlast
  let S := Q.tape.through y
  let L := V.occupiedLabels S
  let I := occupiedIso V.occupiedRead.coords L
  let : DecidableEq ↥L := Classical.decEq _
  obtain ⟨b, good, e, hg, hbad, hbudget⟩ := htests y hy hlast
  obtain ⟨σ, hσ⟩ := channelState (V.read.d.split S).left ν
  have hσ' : Reduced (V.read.d.read S) ν σ := fun T => (hσ T).symm
  obtain ⟨a, ha⟩ := occupied_compress V.occupiedRead.coords L (run_occupied V hν S) hσ'
  let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (b j) (b j)
  let lifted := oneKraus I.toContinuousLinearMap.adjoint bad
  have hpull : isometry I lifted = bad := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [lifted, isometry, oneKraus, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [adjointIso (H := Register ↥L) (K := V.read.d.H S) I,
      adjointIso (H := Register ↥L) (K := V.read.d.H S) I]
  have htail : ∑ j ∈ goodᶜ, basisProb a b j ≤ e := by
    have heq : (∑ j ∈ goodᶜ, basisProb a b j) =
        (a.read bad).re := by
      change (∑ j ∈ goodᶜ, (readFunctional a (outer (b j) (b j))).re) = _
      rw [← Complex.re_sum, ← map_sum]
      rfl
    rw [heq, ← hpull, ← ha lifted, hσ', hν]
    exact hbad
  have hu := entropy_le_typical_rank a b good hg htail
  change entropy a ≤ Real.log 2 + Real.log (good.card : ℝ) +
    e * Real.log (Module.finrank ℂ (EuclideanSpace ℂ ↥L) : ℝ) at hu
  rw [finrank_euclideanSpace, Fintype.card_coe] at hu
  exact ⟨entropy a, ⟨σ, hσ', (EntropyRead_isometry I ha _).mpr (finiteEntropy a)⟩,
    ((div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).mpr hu).trans hbudget⟩

end QG.Scalar.Records
