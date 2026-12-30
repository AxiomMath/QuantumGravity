import QG.Scalar.BlackHoles.Records.Release.OldSuffixParts
import QG.Scalar.BlackHoles.Records.Histories.MeasuredStop

/-! Transport the occupied train's suffix to its installed subcut. -/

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

/-- Every subcut of the admission record inherits the same complete
comparison at the common physical guard date. -/
theorem oldSubcut_reached_error (V : Run Q r) (hc : V.charge ε)
    {S : Q.tape.Part} (hS : S ⊆ Q.tape.through 120) :
    ErrorLE (V.read.record.pull ∘ V.read.d.read S)
      (V.line.reached Q.incoming (loadTime R + 2 + 2 * width R) ∘ V.read.d.read S)
      (R ^ (-17/8 + ε)) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hstop := Q.timing.solution.1.le.trans (run_stop_ge_thermalEnd V)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hreach⟩ := hc
  have hguard := (hreach 120 ⟨by norm_num, hstop⟩).2
  rw [preAdmission_ageAt_eq Q hR le_rfl] at hguard
  let K := V.occupiedRead.coords
  let E : Channel (Register (CutString (Q.tape.through 120))) (Register (CutString S)) :=
    restriction hS
  let D := postChannel (inclusionChannel (K.layout (Q.tape.through 120)).symm.toLinearIsometry)
    (postChannel E (inclusionChannel (K.layout S).toLinearIsometry))
  have hcoord (T : Q.tape.Part) (X : Op (Register (CutString T))) :
      V.read.d.read T (isometry (K.layout T).symm.toLinearIsometry X) =
        (canonicalMarginals Q.tape).read T X := by
    apply op_ext_ket
    intro u v
    rw [K.action, read_entry]
    rfl
  have hp (T : Op (V.read.d.H S)) : V.read.d.past 120 (D.pull T) = V.read.d.read S T := by
    simp only [D, postChannel_pull, inclusion_pull, Marginals.past]
    rw [hcoord]
    let X := isometry (K.layout S).toLinearIsometry T
    calc
      _ = (canonicalMarginals Q.tape).read S X := (read_restriction hS X).symm
      _ = _ := by
        rw [← hcoord]
        dsimp only [X]
        rw [unitary_cancel]
  have hpull : V.read.d.past 120 ∘ D.pull = V.read.d.read S := funext hp
  have hpost := ErrorLE_post D hguard
  change ErrorLE (V.read.record.pull ∘ (V.read.d.past 120 ∘ D.pull))
    (V.line.reached Q.incoming (loadTime R + 2 + 2 * width R) ∘ (V.read.d.past 120 ∘ D.pull)) _ at hpost
  rwa [hpull] at hpost

/-- The occupied train gives the leading entropy increment on the mounted
lattice part once its literal old suffix agrees in complete distance with
the guarded measured lattice part. Join-only modes are absent from this
transport. -/
theorem centralOldLattice_entropy_upper_of_reached_train (V : Run Q r) (hc : V.charge ε)
    (ρ : State Letters) (ν : State Q.tape.H) (hν : Reduced V.read.record.pull ρ ν)
    {U : Iso Letters x.H} {η γ e latticeError y : ℝ} (hy : y ∈ Ico 0 120)
    (he : e + R ^ (-17/8 + ε) ≤ 1) (hpage : 120 < QG.Canonical.BH.Page.pageDate B.pair F i)
    (hocc : Q.oldTrain.occupied U 1 η γ)
    (htransport :
      let place := Q.oldList.fromLattice.trans
        (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n)
      let oldPart := Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y
      let S := oldPart.map place
      ∃ (I : Iso (Q.oldTrain.cuts.H oldPart) (V.read.d.H S))
        (K : Hilbert) (W : Iso K (V.read.d.H S)) (_ : FiniteDimensional ℂ K.E),
        let old := isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read oldPart ∘ isometry I
        let budget := e + R ^ (-17/8 + ε)
        ErrorLE (V.line.reached Q.incoming (loadTime R + 2 + 2 * width R) ∘ V.read.d.read S) old e ∧
          V.read.record.pull (V.read.d.read S (projector W)) = 1 ∧ old (projector W) = 1 ∧
          budget * (2 + Real.log (Module.finrank ℂ K.E) - Real.log budget) / R ^ 2 ≤ latticeError - η) :
    let place := Q.oldList.fromLattice.trans
      (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n)
    ∃ L, V.read.d.size ν ((Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y).map place) L ∧
      L / R ^ 2 ≤ curve B.pair F i 120 - curve B.pair F i y + latticeError := by
  intro place
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let oldPart := Q.oldTrain.tape.through 120 \ Q.oldTrain.tape.through y
  let S := oldPart.map place
  have hsubset : S ⊆ Q.tape.through 120 :=
    (oldSuffix_lattice_subcut Q hR hy.2).1.trans (Finset.sdiff_subset)
  obtain ⟨I, K, W, hfinite, hnear, hact, hold, hbudget⟩ := htransport
  let _ : FiniteDimensional ℂ K.E := hfinite
  let old := isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.read oldPart ∘ isometry I
  have herr := ErrorLE_triangle (oldSubcut_reached_error V hc hsubset) hnear
  rw [add_comm] at herr
  obtain ⟨β, hβ, htrain⟩ := trainOccupied_external_suffix hR hocc ρ
  obtain ⟨b, ⟨α, ha, hS⟩, hb⟩ := htrain y ⟨hy.1, hy.2.le⟩
  obtain ⟨σ, hσ⟩ := channelState (inclusionChannel I) α
  have hσI : Reduced (isometry I) α σ := fun X => by
    simpa only [inclusion_pull] using (hσ X).symm
  have hσ' : Reduced old ρ σ := fun X => (hσI X).trans ((ha _).trans (hβ _))
  obtain ⟨τ, hτ⟩ := channelState (V.read.d.split S).left ν
  have hτ' : Reduced (V.read.d.read S) ν τ := fun X => (hτ X).symm
  have hτ'' : Reduced (V.read.record.pull ∘ V.read.d.read S) ρ τ :=
    fun X => (hτ' X).trans (hν _)
  have hdist := predual_of_error herr (Set.mem_univ ρ) hτ'' hσ'
  have hτW : τ.read (projector W) = 1 := by rw [hτ'', Function.comp_apply, hact, readOne]
  have hσW : σ.read (projector W) = 1 := by
    rw [hσ', (show old (projector W) = 1 from hold), readOne]
  obtain ⟨s, b', hs, hsb, hab⟩ := entropy_common_support W hτW hσW hdist he
  have hb' := entropyRead_unique hsb ((EntropyRead_isometry I hσI b).mpr hS)
  have hclip := (div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).mpr (abs_le.mp hab).2
  rw [sub_div, hb'] at hclip
  rw [preAdmission_oldEntropy_eq_curve hpage le_rfl,
    preAdmission_oldEntropy_eq_curve hpage hy.2.le] at hb
  exact ⟨s, ⟨τ, hτ', hs⟩, by linarith only [hclip, (abs_le.mp hb).2, hbudget]⟩

end QG.Scalar.Records
