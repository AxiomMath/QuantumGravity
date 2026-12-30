import QG.Scalar.BlackHoles.Records.Outgoing.InstalledLeakageTransfer

/-! Two-sided entropy transfer from the occupied old train. -/

noncomputable section
open Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The two-sided raw entropy comparison before admission on the reached
record of the original input. -/
def CentralEarlyEntropyProfile (V : Run Q r) (ρ : State Letters) (tol : ℝ) : Prop :=
  ∀ (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
    ∀ y ∈ Ico 0 120, y ≤ V.read.last →
      ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
        |H / R ^ 2 - Canonical.BH.Page.curve B.pair F i y| ≤ tol

theorem CentralEarlyEntropyProfile.upper {V : Run Q r} {ρ : State Letters} {tol : ℝ}
    (h : CentralEarlyEntropyProfile V ρ tol) : CentralEarlyEntropyUpper V ρ tol := by
  intro ν hν y hy hlast
  obtain ⟨H, hH, hcmp⟩ := h ν hν y hy hlast
  exact ⟨H, hH, by linarith only [(abs_le.mp hcmp).2]⟩

/-- Transport both sides of the old train's occupied entropy profile in
the same charged support. The comparison uses all bounded cut observables,
including the overflow letters. -/
theorem centralEarlyEntropyProfile_of_train (V : Run Q r) (ρ : State Letters)
    {U : Iso Letters x.H} {η γ e tol : ℝ} {n : ℕ} (hR : 0 < R) (he : e ≤ 1)
    (hpage : 120 < Canonical.BH.Page.pageDate B.pair F i)
    (hocc : Q.oldTrain.occupied U n η γ)
    (htransport : ∀ y ∈ Ico 0 120, y ≤ V.read.last →
      ∃ (I : Iso (Q.oldTrain.cuts.H (Q.oldTrain.tape.through y))
                     (V.read.d.H (Q.tape.through y)))
        (K : Hilbert) (W : Iso K (V.read.d.H (Q.tape.through y)))
        (_ : FiniteDimensional ℂ K.E),
        let actual := V.read.record.pull ∘ V.read.d.past y
        let old := isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.past y ∘ isometry I
        ErrorLE actual old e ∧ actual (projector W) = 1 ∧ old (projector W) = 1 ∧
          e * (2 + Real.log (Module.finrank ℂ K.E) - Real.log e) / R ^ 2 ≤ tol - η) :
    CentralEarlyEntropyProfile V ρ tol := by
  obtain ⟨β, hβ, htrain⟩ := trainOccupied_external_prefix hR hocc ρ
  intro ν hν y hy hlast
  obtain ⟨I, K, W, hfinite, hnear, hact, hold, hbudget⟩ := htransport y hy hlast
  let _ : FiniteDimensional ℂ K.E := hfinite
  obtain ⟨b, ⟨α, ha, hS⟩, hb⟩ := htrain y ⟨hy.1, hy.2.le⟩
  obtain ⟨σ, hσ⟩ := channelState (inclusionChannel I) α
  have hσI : Reduced (isometry I) α σ := fun X => by
    simpa only [inclusion_pull] using (hσ X).symm
  have hσ' : Reduced
      (isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.past y ∘ isometry I) ρ σ :=
    fun X => (hσI X).trans ((ha _).trans (hβ _))
  obtain ⟨τ, hτ⟩ := channelState (V.read.d.split (Q.tape.through y)).left ν
  have hτ' : Reduced (V.read.d.past y) ν τ := fun X => (hτ X).symm
  have hτ'' : Reduced (V.read.record.pull ∘ V.read.d.past y) ρ τ :=
    fun X => (hτ' X).trans (hν _)
  have hdist := predual_of_error hnear (Set.mem_univ ρ) hτ'' hσ'
  have hτW : τ.read (projector W) = 1 := by rw [hτ'', hact, readOne]
  have hσW : σ.read (projector W) = 1 := by rw [hσ', hold, readOne]
  obtain ⟨s, b', hSτ, hSσ, herr⟩ := entropy_common_support W hτW hσW hdist he
  have hb' := entropyRead_unique hSσ ((EntropyRead_isometry I hσI b).mpr hS)
  have hclip : |s / R ^ 2 - b / R ^ 2| ≤ tol - η := by
    rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hR)]
    rw [hb'] at herr
    exact (div_le_div_of_nonneg_right herr (sq_nonneg R)).trans hbudget
  rw [preAdmission_oldEntropy_eq_curve hpage hy.2.le] at hb
  exact ⟨s, ⟨τ, hτ', hSτ⟩, (abs_sub_le _ (b / R ^ 2) _).trans
    ((add_le_add hclip hb).trans_eq (by ring))⟩

/-- Complete comparison against the external old train at the common
guard date suffices. The charged comparison adds its own complete error
on the same cut and same original input. -/
theorem centralEarlyEntropyProfile_of_reached_train (V : Run Q r) (ρ : State Letters)
    {U : Iso Letters x.H} {η γ e tol : ℝ} {n : ℕ} (hR : 0 < R)
    (he : e + R ^ (-17/8 + ε) ≤ 1) (hcharge : V.charge ε)
    (hpage : 120 < Canonical.BH.Page.pageDate B.pair F i)
    (hocc : Q.oldTrain.occupied U n η γ)
    (htransport : ∀ y ∈ Ico 0 120, y ≤ V.read.last →
      ∃ (I : Iso (Q.oldTrain.cuts.H (Q.oldTrain.tape.through y))
                     (V.read.d.H (Q.tape.through y)))
        (K : Hilbert) (W : Iso K (V.read.d.H (Q.tape.through y)))
        (_ : FiniteDimensional ℂ K.E),
        let actual := V.read.record.pull ∘ V.read.d.past y
        let reached := V.line.reached Q.incoming (loadTime R + 2 + 2 * width R) ∘ V.read.d.past y
        let old := isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.past y ∘ isometry I
        let budget := e + R ^ (-17/8 + ε)
        ErrorLE reached old e ∧ actual (projector W) = 1 ∧ old (projector W) = 1 ∧
          budget * (2 + Real.log (Module.finrank ℂ K.E) - Real.log budget) / R ^ 2 ≤ tol - η) :
    CentralEarlyEntropyProfile V ρ tol := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hreach⟩ := hcharge
  apply centralEarlyEntropyProfile_of_train V ρ hR he hpage hocc
  intro y hy hlast
  obtain ⟨I, K, W, hfinite, hnear, hactual, hold, hbudget⟩ := htransport y hy hlast
  have hguard := (hreach y ⟨hy.1, hlast⟩).2
  rw [preAdmission_ageAt_eq Q hR hy.2.le] at hguard
  have hcomm : R ^ (-17/8 + ε) + e = e + R ^ (-17/8 + ε) := add_comm _ _
  refine ⟨I, K, W, hfinite, ?_, hactual, hold, hbudget⟩
  exact hcomm ▸ ErrorLE_triangle hguard hnear

end QG.Scalar.Records
