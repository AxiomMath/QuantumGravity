import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralGram
import QG.Scalar.BlackHoles.Records.Memory.FullSupport

/-! Common support in the dated cut coordinates. The ideal old input stays
coherent because every old site is in a selected cut. -/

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

private def prefixFreshString (Q : Plan M A i h d ε C δ) (y : ℝ) (π : Path Q.timing) :
    CutString (Q.tape.through y) :=
  cut (Q.tape.through y) (guideString Q.radiation π (fun j => ⟨0, Q.tape.positive j.val⟩))

private def activeFreshStrings (Q : Plan M A i h d ε C δ) (y : ℝ) :
    Finset (CutString (Q.tape.through y)) :=
  (Finset.univ.filter (fun π : Path Q.timing => probability Q.timing π ≠ 0)).image
    (prefixFreshString Q y)

private theorem activeFreshStrings_subset (Q : Plan M A i h d ε C δ) (y : ℝ) :
    activeFreshStrings Q y ⊆ occupations (Q.tape.through y) Q.start := by
  intro a ha
  obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp ha
  let b := guideString Q.radiation π (fun j => ⟨0, Q.tape.positive j.val⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change (∑ j : ↥(Q.tape.through y), (b j.val).val) ≤ _
  rw [Finset.sum_coe_sort (Q.tape.through y) (fun j => (b j).val)]
  calc
    _ ≤ ∑ j : Fin Q.tape.n, (b j).val := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ u : Q.timing.Port, (π u).val := by
      dsimp only [b]
      rw [central_guideString_occupation]
      simp [oldNumber]
    _ ≤ _ := central_path_occupation_budget Q.timing π (Finset.mem_filter.mp hπ).2

private def prefixRepresentative (Q : Plan M A i h d ε C δ) (y : ℝ)
    (a : ↥(activeFreshStrings Q y)) : Path Q.timing :=
  (Finset.mem_image.mp a.property).choose

private theorem prefixRepresentative_string (Q : Plan M A i h d ε C δ) (y : ℝ)
    (a : ↥(activeFreshStrings Q y)) :
    prefixFreshString Q y (prefixRepresentative Q y a) = a.val :=
  (Finset.mem_image.mp a.property).choose_spec.2

private theorem prefixGuide_mem_span_of_active (V : Run Q r) (hR : 0 < R) {y : ℝ}
    (hy : 120 ≤ y) (π : Path Q.timing) (hπ : probability Q.timing π ≠ 0) (l : Fin Q.load.old) :
    ∃ a : ↥(activeFreshStrings Q y),
      centralPrefixGuide V y (prefixRepresentative Q y a) l = centralPrefixGuide V y π l := by
  let a : ↥(activeFreshStrings Q y) :=
    ⟨prefixFreshString Q y π, Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩, rfl⟩⟩
  refine ⟨a, centralPrefixGuide_congr V hR hy (fun u hu => ?_) l⟩
  let k : Canonical.GuideOffset.Mode R := 0
  have hk : Q.radiation.fresh u k ∈ Q.tape.through y :=
    (measuredCut_mem_iff Q.radiation hR hy _).mpr (.inr ⟨u, hu, k, rfl⟩)
  have he := congrArg Fin.val (congrFun (prefixRepresentative_string Q y a)
    ⟨Q.radiation.fresh u k, hk⟩)
  change (guideString Q.radiation (prefixRepresentative Q y a)
    (fun j => ⟨0, Q.tape.positive j.val⟩) (Q.radiation.fresh u k)).val =
    (guideString Q.radiation π (fun j => ⟨0, Q.tape.positive j.val⟩) (Q.radiation.fresh u k)).val at he
  rw [guideString_letter Q.radiation (prefixRepresentative Q y a) _ u k,
    guideString_letter Q.radiation π _ u k] at he
  exact Fin.ext (by simpa [k] using he)

private abbrev CoherentCutIndex (V : Run Q r) (y : ℝ) :=
  ↥(V.occupiedLabels Finset.univ) ⊕ (↥(activeFreshStrings Q y) × Fin Q.load.old)

private def coherentCutGenerator (V : Run Q r) (y : ℝ) :
    CoherentCutIndex V y → (Register (CutString (Q.tape.through y))).E
  | .inl a => ket (fun j => a.val ⟨j.val, Finset.mem_univ j.val⟩)
  | .inr (a, l) => centralPrefixGuide V y (prefixRepresentative Q y a) l

private def centralCoherentSpan (V : Run Q r) (y : ℝ) :
    Submodule ℂ (Register (CutString (Q.tape.through y))).E :=
  Submodule.span ℂ (Set.range (coherentCutGenerator V y))

/-- The closed finite span of the final physical strings restricted to
the cut and the admitted coherent old columns at its active fresh strings. -/
def centralCoherentCut (V : Run Q r) (y : ℝ) : Hilbert where
  E := centralCoherentSpan V y

instance centralCoherentCut_finite (V : Run Q r) (y : ℝ) :
    FiniteDimensional ℂ (centralCoherentCut V y).E :=
  inferInstanceAs (FiniteDimensional ℂ (centralCoherentSpan V y))

private def coherentCutCoordIso (V : Run Q r) (y : ℝ) :
    Iso (centralCoherentCut V y) (Register (CutString (Q.tape.through y))) :=
  (centralCoherentSpan V y).subtypeₗᵢ

/-- Put the common coordinate span in the actual dated marginal. -/
def centralCoherentCutIso (V : Run Q r) (y : ℝ) :
    Iso (centralCoherentCut V y) (V.read.d.H (Q.tape.through y)) :=
  (V.occupiedRead.coords.layout (Q.tape.through y)).toLinearIsometry.comp (coherentCutCoordIso V y)

/-- There is one coherent generator per admitted old index and active
fresh string. The final actual support contributes its full charged rank. -/
theorem centralCoherentCut_rank (V : Run Q r) (y : ℝ) :
    Module.finrank ℂ (centralCoherentCut V y).E ≤
      (V.occupiedLabels Finset.univ).card +
        ((Q.tape.through y).card + Q.start).choose Q.start * Q.load.old := by
  let g := coherentCutGenerator V y
  let := Fintype.ofFinite (Set.range g)
  change Module.finrank ℂ (Submodule.span ℂ (Set.range g)) ≤ _
  calc
    _ ≤ (Set.range g).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (CoherentCutIndex V y) := (Set.toFinset_card _).trans_le (Fintype.card_range_le g)
    _ = (V.occupiedLabels Finset.univ).card + (activeFreshStrings Q y).card * Q.load.old := by
      simp only [CoherentCutIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Finset.card_le_card (activeFreshStrings_subset Q y)).trans (occupations_card _ _))) _

private theorem coherentProjection_fixed (V : Run Q r) (y : ℝ)
    {z : (Register (CutString (Q.tape.through y))).E} (hz : z ∈ centralCoherentSpan V y) :
    projector (coherentCutCoordIso V y) z = z := by
  let U := coherentCutCoordIso V y
  let q : (centralCoherentCut V y).E := ⟨z, hz⟩
  change U (U.toContinuousLinearMap.adjoint (U q)) = U q
  rw [adjointIso]

private theorem cut_pull_fixed {P : Tape} {marginal : Marginals P} (K : CutRead P marginal)
    (S : P.Part) (T : Op (Register (CutString S))) (a : P.String)
    (ha : T (ket (cut S a)) = ket (cut S a)) :
    marginal.read S (isometry (K.layout S).symm.toLinearIsometry T) (ket a) = ket a := by
  apply (EuclideanSpace.basisFun P.String ℂ).repr.injective
  ext b
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  change ⟪ket b, _⟫_ℂ = ⟪ket b, ket a⟫_ℂ
  rw [K.action, ha, ket_inner, ket_inner]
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

private theorem final_effect_ket (V : Run Q r) (a : Q.tape.String) :
    V.occupiedEffect Finset.univ (ket a) =
      if cut Finset.univ a ∈ V.occupiedLabels Finset.univ then ket a else 0 := by
  unfold Run.occupiedEffect
  by_cases ha : cut Finset.univ a ∈ V.occupiedLabels Finset.univ
  · rw [ite_eq_left ha]
    exact cut_pull_fixed V.occupiedRead.coords _ _ a
      ((occupiedProjection_ket _ _).trans (ite_eq_left ha))
  · rw [ite_eq_right ha]
    apply (EuclideanSpace.basisFun Q.tape.String ℂ).repr.injective
    ext b
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
    change ⟪ket b, _⟫_ℂ = ⟪ket b, (0 : Q.tape.H.E)⟫_ℂ
    rw [occupiedEffect, V.occupiedRead.coords.action, occupiedProjection_ket,
      ite_eq_right ha, inner_zero_right, inner_zero_right, ite_self]

/-- The actual cut reduction is supported in the common coherent span. -/
theorem centralCoherentCut_actual (V : Run Q r) (y : ℝ) {ρ : State Letters}
    {α : State Q.tape.H} (hα : Reduced V.read.record.pull ρ α) :
    α.read (V.read.d.past y (projector (centralCoherentCutIso V y))) = 1 := by
  let f₀ := V.occupiedLabels Finset.univ
  let U := fullOccupiedIso f₀
  let E := V.read.d.past y (projector (centralCoherentCutIso V y))
  have hprod : E * projector U = projector U := by
    rw [fullOccupiedIso_projector V.occupiedRead.coords f₀]
    apply onTotal (ket_total Q.tape.String)
    intro b
    change (E * V.occupiedEffect Finset.univ) (ket b) = V.occupiedEffect Finset.univ (ket b)
    rw [mul_apply_eq_comp, final_effect_ket]
    by_cases hb : cut Finset.univ b ∈ f₀
    · rw [ite_eq_left hb]
      dsimp only [E, centralCoherentCutIso]
      rw [projector_transport]
      exact cut_pull_fixed V.occupiedRead.coords _ _ b (coherentProjection_fixed V y
        (Submodule.subset_span ⟨Sum.inl ⟨cut Finset.univ b, hb⟩, rfl⟩))
    · rw [ite_eq_right hb, map_zero]
  obtain ⟨σ, hσ⟩ := compressedState_of_read_projector U α (by
    rw [fullOccupiedIso_projector V.occupiedRead.coords f₀]
    exact run_occupied V hα Finset.univ)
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

private theorem coherent_body_pair_zero (_V : Run Q r) (hR : 0 < R) (u v : Letters.E)
    (π σ : Path Q.timing) (l k : Fin Q.load.old) (hσ : probability Q.timing σ = 0) :
    centralLevelPair d R (endLevel Q.timing σ) (endLevel Q.timing π)
      (pathVector Q.timing r σ (Q.timing.slots * Q.timing.rounds) (centralInputColumn Q v k))
      (pathVector Q.timing r π (Q.timing.slots * Q.timing.rounds) (centralInputColumn Q u l)) = 0 := by
  by_cases he : endLevel Q.timing σ = endLevel Q.timing π
  · rw [centralLevelPair, ite_eq_left he, levelPair]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [centralInputColumn, ← amplitudes_eq_pathVector Q.timing Q.load]
    rw [loaded_amplitude_eq_zero Q.timing Q.load hR r σ hσ v 0 j (Finset.mem_range.mp hj) k]
    simp
  · rw [centralLevelPair, ite_eq_right he]

/-- The central comparison needs only the coherent old input span, with no
number projection premise on its individual columns. -/
theorem centralCoherentCut_ideal (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    {ρ : State Letters} {β : State Q.tape.H} (hβ : Reduced (V.inverse.read 0) ρ β) :
    β.read (V.read.d.past y (projector (centralCoherentCutIso V y))) = 1 := by
  rw [hβ, centralCoherentCutIso, projector_transport, ← centralCutChannel_pull]
  suffices he : (centralCutChannel V y).pull (projector (coherentCutCoordIso V y)) = 1 by
    rw [he, readOne]
  rw [← (centralCutChannel V y).total]
  apply operatorDiag
  intro v
  rw [centralCutChannel_full_pairing V hR hy, centralCutChannel_full_pairing V hR hy]
  dsimp only
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hσ : probability Q.timing σ = 0
  · rw [coherent_body_pair_zero V hR v v π σ l k hσ, zero_mul, zero_mul]
  · obtain ⟨a, ha⟩ := prefixGuide_mem_span_of_active V hR hy σ hσ k
    have hz : centralPrefixGuide V y σ k ∈ centralCoherentSpan V y :=
      Submodule.subset_span ⟨Sum.inr (a, k), ha⟩
    rw [coherentProjection_fixed V y hz, one_apply_eq_self]

end QG.Scalar.Records
