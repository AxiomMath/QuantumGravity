import QG.Scalar.BlackHoles.Records.Outgoing.InstalledPrefixEntropy
import QG.Scalar.BlackHoles.Records.Memory.PhysicalEarlyReceipt

/-! Transfer one leakage test from an earlier guarded receiver or centered tape. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

/-- A complete comparison bounds the change in the expectation of a
single contraction, including the leakage test on a fixed input. -/
theorem read_test_le_of_complete_error {H K : Hilbert} {Φ Ψ : Pull H K}
    {η e : ℝ} (herror : ErrorLE Φ Ψ η) (ρ : State H)
    (T : Op K) (hT : ‖T‖ ≤ 1) (he : (ρ.read (Ψ T)).re ≤ e) :
    (ρ.read (Φ T)).re ≤ e + η := by
  obtain ⟨A, B, heq, hab⟩ := herror
  obtain ⟨σ, hσ⟩ := channelState A ρ
  obtain ⟨τ, hτ⟩ := channelState B ρ
  have hσ' : Reduced Φ ρ σ := fun U => (hσ U).symm.trans (congrArg ρ.read (heq U).1.symm)
  have hτ' : Reduced Ψ ρ τ := fun U => (hτ U).symm.trans (congrArg ρ.read (heq U).2.symm)
  have hd := predual_of_error (show ErrorLE Φ Ψ η from ⟨A, B, heq, hab⟩) (Set.mem_univ ρ) hσ' hτ'
  have hn := (predualBound σ τ zero_lt_one hT).trans (by simpa only [one_mul] using hd)
  have hl := (Complex.re_le_norm (σ.read T - τ.read T)).trans hn
  rw [Complex.sub_re, hσ', hτ'] at hl
  linarith only [hl, he]

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Every old cut uses the same reached time, including the admission date. -/
theorem preAdmission_ageAt_eq (Q : Plan M A i h d ε C δ) (hR : 0 < R)
    {y : ℝ} (hy : y ≤ 120) : ageAt (L := Q.route) y = loadTime R + 2 := by
  have hempty : {q : ℝ | ∃ u : Q.timing.Port, q = Q.route.recv u ∧ q / R ^ 3 ≤ y} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro q ⟨u, rfl, hu⟩
    exact (admission_lt_recv Q hR u).not_ge (hu.trans hy)
  have ht : 0 ≤ loadTime R + 2 := by unfold loadTime; positivity
  unfold ageAt
  have hset : insert (0 : ℝ) (∅ : Set ℝ) = {0} := by ext z; simp
  rw [hempty, hset, csSup_singleton, max_eq_left ht]

/-- Only the Born effect at the guarded reached date is needed. The
charged run comparison pays its error on the same final record. -/
theorem centralEarlyEntropyUpper_of_reached_typical_effect (V : Run Q r) (ρ : State Letters)
    {tol : ℝ} (hR : 0 < R) (hcharge : V.charge ε)
    (htests : ∀ y ∈ Ico (0 : ℝ) 120, y ≤ V.read.last →
      let S := Q.tape.through y
      let L := V.occupiedLabels S
      let I := occupiedIso V.occupiedRead.coords L
      let q := loadTime R + 2 + 2 * width R
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (b : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (b j) (b j)
        let E := oneKraus I.toContinuousLinearMap.adjoint bad
        good.Nonempty ∧ ‖E‖ ≤ 1 ∧
        (ρ.read (V.line.reached Q.incoming q (V.read.d.past y E))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) +
          (e + R ^ (-17/8 + ε)) * Real.log (L.card : ℝ)) / R ^ 2 ≤
          Canonical.BH.Page.curve B.pair F i y + tol) :
    CentralEarlyEntropyUpper V ρ tol := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hreach⟩ := hcharge
  apply centralEarlyEntropyUpper_of_typical_effect V ρ hR
  intro y hy hlast
  obtain ⟨b, good, e, hg, hnorm, htail, hbudget⟩ := htests y hy hlast
  refine ⟨b, good, e + R ^ (-17/8 + ε), hg, ?_, hbudget⟩
  have hc := (hreach y ⟨hy.1, hlast⟩).2
  rw [preAdmission_ageAt_eq Q hR hy.2.le] at hc
  exact read_test_le_of_complete_error hc ρ _ hnorm htail

end QG.Scalar.Records
