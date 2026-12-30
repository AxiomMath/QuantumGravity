import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralGram
import QG.Scalar.BlackHoles.Records.Memory.FullSupport

/-! Support on a measured cut from the final occupied labels and the central
occupation bound, using the installed cut coordinates. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private def restrictFinalLabel {P : Tape} (S : P.Part)
    (a : CutString (P := P) Finset.univ) : CutString S :=
  fun j => a ⟨j.val, Finset.mem_univ j.val⟩

/-- The actual part of the common label set is the restriction of the
full-tape occupied strings. The central part consists of capped occupations
on this cut. -/
def centralFinalCutLabels (V : Run Q r) (S : Q.tape.Part) : Finset (CutString S) :=
  occupied S (V.oldReceipt.cap + Q.start)
    ((V.occupiedLabels Finset.univ).image (restrictFinalLabel S))

theorem cut_occupiedEffect_ket {P : Tape} {marginal : Marginals P}
    (K : CutRead P marginal) (S : P.Part) (labels : Finset (CutString S)) (a : P.String) :
    occupiedEffect K S labels (ket a) = if cut S a ∈ labels then ket a else 0 := by
  apply (EuclideanSpace.basisFun P.String ℂ).repr.injective
  ext b
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  change ⟪ket b, occupiedEffect K S labels (ket a)⟫_ℂ =
    ⟪ket b, if cut S a ∈ labels then ket a else 0⟫_ℂ
  rw [occupiedEffect, K.action, occupiedProjection_ket]
  by_cases ha : cut S a ∈ labels
  · rw [ite_eq_left ha, ite_eq_left ha, ket_inner, ket_inner]
    have he : identical P Sᶜ b a ∧ cut S b = cut S a ↔ b = a := by
      constructor
      · rintro ⟨hs, hc⟩
        funext j
        by_cases hj : j ∈ S
        · exact congrFun hc ⟨j, hj⟩
        · exact hs j (Finset.mem_compl.mpr hj)
      · rintro rfl
        exact ⟨fun _ _ => rfl, rfl⟩
    rw [← he]
    split_ifs <;> simp_all
  · rw [ite_eq_right ha, ite_eq_right ha, inner_zero_right, inner_zero_right, ite_self]

/-- Actual support descends from the final occupied labels through literal
restriction. This uses both installed cut actions on the same tape basis. -/
theorem centralFinalCutLabels_of_full_occupied (V : Run Q r) (S : Q.tape.Part) {α : State Q.tape.H}
    (hα : α.read (V.occupiedEffect Finset.univ) = 1) :
    α.read (occupiedEffect V.occupiedRead.coords S (centralFinalCutLabels V S)) = 1 := by
  let f₀ := V.occupiedLabels Finset.univ
  let U := fullOccupiedIso f₀
  let E := occupiedEffect V.occupiedRead.coords S (centralFinalCutLabels V S)
  have hprod : E * projector U = projector U := by
    rw [fullOccupiedIso_projector V.occupiedRead.coords f₀]
    apply onTotal (ket_total Q.tape.String)
    intro a
    change (E * occupiedEffect V.occupiedRead.coords Finset.univ f₀) (ket a) =
      occupiedEffect V.occupiedRead.coords Finset.univ f₀ (ket a)
    rw [mul_apply_eq_comp, cut_occupiedEffect_ket]
    by_cases ha : cut Finset.univ a ∈ f₀
    · have hs : cut S a ∈ centralFinalCutLabels V S :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨cut Finset.univ a, ha, rfl⟩)
      rw [ite_eq_left ha]
      exact (cut_occupiedEffect_ket V.occupiedRead.coords S _ a).trans (ite_eq_left hs)
    · rw [ite_eq_right ha, map_zero]
  obtain ⟨σ, hσ⟩ := compressedState_of_read_projector U α (by
    rw [fullOccupiedIso_projector V.occupiedRead.coords f₀]
    exact hα)
  change α.read E = 1
  rw [hσ, show isometry U E = 1 from ?_, readOne]
  apply ContinuousLinearMap.ext
  intro v
  change U.toContinuousLinearMap.adjoint (E (U v)) = v
  have hU : projector U (U v) = U v := by
    change U (U.toContinuousLinearMap.adjoint (U v)) = U v
    rw [adjointIso]
  have hfix := congrArg (fun T : Op Q.tape.H => T (U v)) hprod
  rw [mul_apply_eq_comp, hU] at hfix
  rw [hfix, adjointIso]

theorem centralFinalCutLabels_blank (V : Run Q r) (S : Q.tape.Part) :
    V.read.blank.read (occupiedEffect V.occupiedRead.coords S (centralFinalCutLabels V S)) = 1 :=
  centralFinalCutLabels_of_full_occupied V S (V.blankOccupied Finset.univ)

/-- Support of the actual record descends from its full-tape charge. -/
theorem centralFinalCutLabels_actual (V : Run Q r) (S : Q.tape.Part) {ρ : State Letters}
    {α : State Q.tape.H} (hα : Reduced V.read.record.pull ρ α) :
    α.read (occupiedEffect V.occupiedRead.coords S (centralFinalCutLabels V S)) = 1 :=
  centralFinalCutLabels_of_full_occupied V S (run_occupied V hα Finset.univ)

/-- The ideal comparison is in the local occupations whenever the ideal
old columns are capped. The final labels may include any installed flags. -/
theorem centralFinalCutLabels_ideal (V : Run Q r) (hR : 0 < R) (hold : CentralOldSupport V)
    (S : Q.tape.Part) {ρ : State Letters} {β : State Q.tape.H}
    (hβ : Reduced (V.inverse.read 0) ρ β) :
    β.read (occupiedEffect V.occupiedRead.coords S (centralFinalCutLabels V S)) = 1 := by
  let E := occupiedEffect V.occupiedRead.coords S (centralFinalCutLabels V S)
  have hfix (v : Letters.E) :
      V.inverse.divide.left.pull E (V.inverse.transfer 0 v) = V.inverse.transfer 0 v := by
    rw [V.inverse.coherent]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun l _ => ?_
    by_cases hπ : probability Q.timing π = 0
    · rw [loaded_amplitude_eq_zero Q.timing Q.load hR r π hπ v 0 j (Finset.mem_range.mp hj) l,
        zero_smul, zero_smul]
    · congr 1
      rw [V.inverse.divide.first]
      congr 1
      rw [central_zero_guide_expand, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul]
      by_cases ha : oldNumber Q.radiation a ≤ V.oldReceipt.cap
      · let z := guideString Q.radiation π a
        have hcut : cutNumber S (cut S z) ≤ ∑ j : Fin Q.tape.n, (z j).val := by
          change (∑ j : ↥S, (z j.val).val) ≤ _
          rw [Finset.sum_coe_sort S (fun j => (z j).val)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
        have hc : cut S z ∈ centralFinalCutLabels V S := by
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut.trans ?_⟩)
          dsimp only [z]
          rw [central_guideString_occupation]
          exact Nat.add_le_add ha (central_path_occupation_budget Q.timing π hπ)
        have hz : E (ket z) = ket z :=
          (cut_occupiedEffect_ket V.occupiedRead.coords S _ z).trans (ite_eq_left hc)
        rw [hz]
      · rw [hold l a (lt_of_not_ge ha), zero_smul, zero_smul]
  change β.read E = 1
  rw [hβ, show V.inverse.read 0 E = 1 from ?_, readOne]
  apply ContinuousLinearMap.ext
  intro v
  change (V.inverse.transfer 0).toContinuousLinearMap.adjoint
    (V.inverse.divide.left.pull E (V.inverse.transfer 0 v)) = v
  rw [hfix, adjointIso]

/-- Restricting the final occupied labels can only shrink their count. -/
theorem centralFinalCutLabels_rank (V : Run Q r) (S : Q.tape.Part) :
    (centralFinalCutLabels V S).card ≤
      (S.card + (V.oldReceipt.cap + Q.start)).choose (V.oldReceipt.cap + Q.start) +
        (V.occupiedLabels Finset.univ).card :=
  (occupied_card S _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

/-- The finite measured-retained entropy comparison using the restrictions
of the final occupied labels and capped central occupations on every cut. -/
theorem run_centralFinalCutEntropy_retained (V : Run Q r) (ρ : State Letters)
    (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    (hρ : Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ)
    {Y : Set ℝ} {last : ℕ} {η : ℝ} (hR : 0 < R) (hη : η ≤ 1)
    (herror : ErrorLE V.read.record.pull (V.inverse.read 0) η)
    (hdates : ∀ y ∈ Y, 120 ≤ y ∧ y ≤ V.read.last ∧ measuredPrefixLength Q.route y ≤ last)
    (hold : CentralOldSupport V) (τ : Path Q.timing)
    (hret : ∀ m ≤ last,
      0 < ((selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
        (centralInputMatrix Q v))ᴴ *
        selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
          (centralInputMatrix Q v)).trace.re) :
    ∃ a : State Q.tape.H, Reduced V.read.record.pull ρ a ∧ ∀ y, ∀ hy : y ∈ Y,
      let m := measuredPrefixLength Q.route y
      let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
        (centralInputMatrix Q v)
      ∃ H, V.read.d.size a (Q.tape.through y) H ∧
        |H - thermalPeakRetainedEntropy Q.timing m τ r (centralInputMatrix Q v)
          (hret m (hdates y hy).2.2)| ≤
          η * (2 + Real.log (centralFinalCutLabels V (Q.tape.through y)).card - Real.log η) +
            Real.log 3 + Real.log 2 +
            (1 - (Wᴴ * W).trace.re) *
              Real.log (Fintype.card (Σ e : Fin (Q.start + 1), Fin (D d R e.val))) := by
  obtain ⟨α, hα⟩ := channelState V.read.record ρ
  have hα' : Reduced V.read.record.pull ρ α := fun T => (hα T).symm
  have hcmp := herror
  obtain ⟨_, Z, hp, _⟩ := hcmp
  obtain ⟨β, hβ⟩ := channelState Z ρ
  have hβ' : Reduced (V.inverse.read 0) ρ β := fun T => by
    rw [(hp T).2]
    exact (hβ T).symm
  have hd := predual_of_error herror (Set.mem_univ ρ) hα' hβ'
  let X := centralInputMatrix Q v
  have hX : (Xᴴ * X).trace = 1 := centralInputMatrix_trace Q v hv
  have hbare := run_centralMeasuredBareGram_of_purification V ρ hR v hv hρ Y
    (fun y hy => (hdates y hy).1) τ
  refine ⟨α, hα', fun y hy => ?_⟩
  let S := Q.tape.through y
  let labels := centralFinalCutLabels V S
  let K := V.occupiedRead.coords
  have ha := centralFinalCutLabels_actual V S hα'
  have hb := centralFinalCutLabels_ideal V hR hold S hβ'
  obtain ⟨H, hH, _⟩ := occupied_size K labels ha
  obtain ⟨G, hG, _⟩ := occupied_size K labels hb
  have hclock := occupied_continuity K labels ha hb hH hG hd hη
  obtain ⟨w₀, I, L, J₀, q, u, hI, hw, hq, hu, hS, hg⟩ := hbare β hβ' y hy
  let : FiniteDimensional ℂ I.E := hI
  obtain ⟨G', hG', hidle⟩ := measuredEntropy_remove_idle K hw J₀ hq hu hS hg
  have he := measuredSize_unique V.read.d hG hG'
  have hdiscard := measuredEntropy_discard Q.timing hR r (measuredPrefixLength_le_total Q.route y)
    τ X hX (hret _ (hdates y hy).2.2)
  subst G'
  exact ⟨H, hH, ((abs_sub_le _ G _).trans
    (add_le_add hclock ((abs_sub_le _ _ _).trans (add_le_add hidle hdiscard)))).trans_eq (by ring)⟩

end QG.Scalar.Records
