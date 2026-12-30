import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletion
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyBanks
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowOccupations

/-! Assembly of the canonical binding from the specified physical copy ranges. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open scoped Classical

namespace QG.Scalar.Binding.BindingChainAssembly

open private project_row coordinatesData from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression
open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
open private sourceSum coordinate_eq from QG.Scalar.BlackHoles.Binding.Vacancies.Shift
open private zero_wave from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowOccupations

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {j : ℕ}

/-- The whole compressed strip of one fixed row, before the head is embedded. -/
def stripProjection (G : FixedCompression.Inputs p x j) (m i : ℕ) : Op x.H :=
  (FixedCompression.spectrum G).P (stripWindow i) * G.fixedRow m

/-- Physical inputs describe the ranges of the initial copies and their
patchwise norm sums. The ambient unitary is constructed from these inputs. -/
structure Inputs (G : FixedCompression.Inputs p x j) where
  head : Op x.H
  headNorm : ∀ v, ‖head v‖ = ‖G.fixed v‖
  first : ShiftLevels x.H ℕ
  assigned : ShiftLevels x.H (ℕ × ℕ)
  firstIntertwining : first.PhysicalIntertwining
  assignedIntertwining : assigned.PhysicalIntertwining
  firstHeadRange : ∀ m, Set.range (first.level 0 m) = Set.range (G.fixedRow m)
  assignedHeadRange : ∀ m i, Set.range (assigned.level 0 (m, i)) =
    Set.range (head * stripProjection G m i)
  firstCopies : ∀ m d, ∀ v ∈ Set.range (first.level (d + 1) m),
    ∃ a : ℕ → x.H.E, HasSum a v ∧ ∀ k,
      (vacancyFramePatch x (stripWindow (BindingHeadSupport.firstStrip m))
        (BindingVacancyBanks.firstLabel ((m, d), k))).reads (a k)
  assignedCopies : ∀ m i d, ∀ v ∈ Set.range (assigned.level d (m, i)),
    ∃ a : Fin (BindingMesh.count i) × ℕ → x.H.E, HasSum a v ∧ ∀ k,
      (vacancyFramePatch x (stripWindow i)
        (BindingVacancyBanks.assignedLabel ((i, m, d), BindingVacancyBanks.assignedSlot i k))).reads (a k)

variable {G : FixedCompression.Inputs p x j} (A : Inputs G)

private theorem range_projection_eq {P Q : Op x.H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hR : Set.range P = Set.range Q) : P = Q := by
  have hleft : Q * P = P := by
    apply ContinuousLinearMap.ext
    intro v
    have h : P v ∈ Set.range Q := hR ▸ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h
    change Q (P v) = P v
    rw [← hw]
    exact congrArg (fun T : Op x.H => T w) hQ.isIdempotentElem
  have hright : P * Q = Q := by
    apply ContinuousLinearMap.ext
    intro v
    have h : Q v ∈ Set.range P := hR.symm ▸ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h
    change P (Q v) = Q v
    rw [← hw]
    exact congrArg (fun T : Op x.H => T w) hP.isIdempotentElem
  have h : P * Q = P := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using
      congrArg star hleft
  exact h.symm.trans hright

theorem first_head (m : ℕ) : A.first.level 0 m = G.fixedRow m :=
  range_projection_eq ⟨(A.first.projection 0 m).2, (A.first.projection 0 m).1⟩
    ⟨(project_row G m).2, (project_row G m).1⟩ (A.firstHeadRange m)

private theorem strip_project (m i : ℕ) : IsStarProjection (stripProjection G m i) := by
  let S := FixedCompression.spectrum G
  have hI : MeasurableSet (stripWindow i) := measurableSet_Ico
  have hcut : IsStarProjection (S.P (stripWindow i)) := by
    refine ⟨?_, S.symm _ hI⟩
    show S.P (stripWindow i) * S.P (stripWindow i) = S.P (stripWindow i)
    rw [← S.inter _ _ hI hI, inter_self]
  exact hcut.mul ⟨(project_row G m).2, (project_row G m).1⟩
    (FixedCompression.blockSpectral G m hI).symm

private theorem strip_below_fixed (m i : ℕ) : stripProjection G m i * G.fixed = stripProjection G m i := by
  rw [stripProjection, mul_assoc, (coordinatesData G).rowFixed]

private theorem head_source : A.head.adjoint * A.head = G.fixed :=
  (BindingCompletion.head_laws G.fixed A.head (fixedProjection G) A.headNorm).2

/-- The projection onto the specified target image of a whole assigned strip. -/
theorem assigned_head (m i : ℕ) : A.assigned.level 0 (m, i) =
    A.head * stripProjection G m i * A.head.adjoint := by
  let E := stripProjection G m i
  let V := A.head
  have hE := strip_project (G := G) m i
  have hEstar : star E = E := hE.isSelfAdjoint.star_eq
  have hV : V.adjoint * V = G.fixed := head_source A
  have hEP : E * G.fixed = E := strip_below_fixed (G := G) m i
  have hE₂ : E * E = E := hE.isIdempotentElem
  have hproj : IsStarProjection (V * E * V.adjoint) := by
    refine ⟨?_, ?_⟩
    · change (V * E * V.adjoint) * (V * E * V.adjoint) = V * E * V.adjoint
      calc
        _ = V * (E * (V.adjoint * V) * E) * V.adjoint := by simp only [mul_assoc]
        _ = _ := by rw [hV, hEP, hE₂]
    · change star (V * E * V.adjoint) = V * E * V.adjoint
      simp only [← star_eq_adjoint, star_mul, star_star, hEstar, mul_assoc]
  have hR : Set.range (V * E * V.adjoint) = Set.range (V * E) := by
    have he : V * E * V.adjoint * V = V * E := by
      calc
        _ = V * (E * (V.adjoint * V)) := by simp only [mul_assoc]
        _ = _ := by rw [hV, hEP]
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨V.adjoint w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨V w, congrArg (fun T : Op x.H => T w) he⟩
  exact range_projection_eq ⟨(A.assigned.projection 0 (m, i)).2, (A.assigned.projection 0 (m, i)).1⟩
    hproj ((A.assignedHeadRange m i).trans hR.symm)

theorem first_head_sum (v : x.H.E) : HasSum (fun m => A.first.level 0 m v) (G.fixed v) := by
  simpa only [first_head A] using (coordinatesData G).rowSum v

/-- Resolve every target head simultaneously in the unordered norm sum. -/
theorem assigned_head_sum (v : x.H.E) :
    HasSum (fun z => A.assigned.level 0 z v) ((A.head * A.head.adjoint) v) := by
  let V := A.head
  let u := V.adjoint v
  have hS : Summable (fun z => A.assigned.level 0 z v) := by
    have h := (sourceSum A.assigned v).summable.comp_injective (i := fun z : ℕ × ℕ => some (0, z))
      (fun a b he => (Prod.mk.inj (Option.some.inj he)).2)
    convert h using 1
    funext z
    exact (coordinate_eq A.assigned v (0, z)).symm
  have hstrip (m : ℕ) : HasSum (fun i => A.assigned.level 0 (m, i) v) (V (G.fixedRow m u)) := by
    simpa only [assigned_head A, stripProjection, mul_apply_eq_comp] using
      (BindingHeadBins.sum_strips G m u).mapL V
  have houter : HasSum (fun m => V (G.fixedRow m u)) ((V * V.adjoint) v) := by
    have hFixed : V * G.fixed = V :=
      (BindingCompletion.head_laws G.fixed V (fixedProjection G) A.headNorm).1
    have h := ((coordinatesData G).rowSum u).mapL V
    change HasSum _ ((V * G.fixed * V.adjoint) v) at h
    rwa [hFixed] at h
  convert hS.hasSum using 1
  exact houter.unique (hS.hasSum.prod_fiberwise hstrip)

/-- The unitary completion uses the two specified physical shifts. -/
def completionData : BindingCompletion.Data x.H :=
  BindingCompletion.ofShifts G.fixed A.head (fixedProjection G) A.headNorm
    A.first A.assigned (first_head_sum A) (assigned_head_sum A)

def unitary : Unitary x.H x.H := BindingCompletion.unitary (completionData A)

private theorem unitaryOp_mul_fixed : unitaryOp (unitary A) * G.fixed = A.head := by
  exact (congrArg (fun T : Op x.H => T * G.fixed) (BindingCompletion.unitaryOp_eq (completionData A))).trans
    (BindingCompletion.operator_fixed (completionData A))

private theorem strip_target_eq_pull (m i : ℕ) :
    pullOp (unitary A).symm (stripProjection G m i) =
      A.head * stripProjection G m i * A.head.adjoint := by
  let E := stripProjection G m i
  let U := unitaryOp (unitary A)
  let P := G.fixed
  have hPE : P * E = E := by
    simpa only [star_mul, (fixedProjection G).isSelfAdjoint.star_eq,
      (strip_project (G := G) m i).isSelfAdjoint.star_eq] using
      congrArg star (strip_below_fixed (G := G) m i)
  have hEP : E * P = E := strip_below_fixed (G := G) m i
  have hU : U * P = A.head := unitaryOp_mul_fixed A
  have hPstar : star P = P := (fixedProjection G).isSelfAdjoint.star_eq
  have hAdj : P * U.adjoint = A.head.adjoint := by
    simpa only [← star_eq_adjoint, star_mul, hPstar] using congrArg star hU
  have hSymm : unitaryOp (unitary A).symm = U.adjoint := (unitary A).adjoint_eq_symm.symm
  rw [pullOp, LinearIsometryEquiv.symm_symm, hSymm]
  change U * E * U.adjoint = _
  calc
    _ = U * (P * E * P) * U.adjoint := by rw [hPE, hEP]
    _ = (U * P) * E * (P * U.adjoint) := by simp only [mul_assoc]
    _ = _ := by rw [hU, hAdj]

/-- When the other three factors fix the source, the stopped and final maps
agree there in the order used by the frozen factors. -/
theorem unmoved_of_factors (hOccupied : ∀ v, f.occupied (G.fixed v) = G.fixed v)
    (hClock : ∀ v, f.clockRotation (G.fixed v) = G.fixed v)
    (hEmission : ∀ v, f.emission (G.fixed v) = G.fixed v) (v : x.H.E) :
    f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v) := by
  refine ⟨hOccupied v, ?_⟩
  simp only [Factors.finalMap, Factors.stopped, LinearIsometryEquiv.trans_apply, hEmission v,
    hOccupied v, f.clockRotation.symm_apply_eq.mpr (hClock v).symm]

/-- The remaining body conditions concern the other factors and true-energy
comparison. The fixed-space completion equations are derived from the head sums. -/
def completion (hf : f.binding = unitary A)
    (hUnmoved : ∀ v, f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v))
    (rapid : RapidFixedPriceGraph x G.fixed (FixedCompression.spectrum G)) :
    FixedCompression.Completion G f where
  I₁ := A.first.shift
  I₂ := A.assigned.shift
  firstProjector := (BindingCompletion.completion (completionData A)).1
  secondProjector := hf ▸ (BindingCompletion.completion (completionData A)).2.1
  binding := hf ▸ (BindingCompletion.completion (completionData A)).2.2
  unmoved := hUnmoved
  narrow := FixedCompression.narrow_of_rapid G rapid

/-- Install the frozen binding fields using the canonical strip cover, weights
and vacancy banks. Exact wave reads follow from the patchwise norm sums. -/
def assemble (hf : f.binding = unitary A)
    (hUnmoved : ∀ v, f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v))
    (rapid : RapidFixedPriceGraph x G.fixed (FixedCompression.spectrum G)) :
    Binding (FixedCompression.assignment G (completion A hf hUnmoved rapid)) where
  compression := FixedCompression.compression G _
  firstChain := A.first.chain A.firstIntertwining
  assignedChain := A.assigned.chain A.assignedIntertwining
  firstHead := funext (first_head A)
  assignedHead m i := by
    change A.assigned.level 0 (m, i) = pullOp f.binding.symm (stripProjection G m i)
    rw [hf, strip_target_eq_pull, assigned_head A]
  assignedCover := BindingHeadBins.sum_strips G
  firstStrip := BindingHeadSupport.firstStrip
  firstWeight := by
    obtain ⟨lo, hi, hlo, hhi, h⟩ := BindingHeadSupport.firstWeight
    refine ⟨lo, hi, hlo, hhi, fun m hm => h m ?_⟩
    exact (by decide : 1 ≤ 1024).trans ((le_max_left 1024 j).trans hm)
  firstVacancy := BindingVacancyBanks.firstVacancy x
  assignedVacancy := BindingVacancyBanks.assignedVacancy x
  firstWave m d v := by
    obtain ⟨a, ha, hreads⟩ := A.firstCopies m d _ ⟨v, rfl⟩
    exact BindingVacancyBanks.first_reads_hasSum x m d ha hreads
  assignedWave m i d v := by
    obtain ⟨a, ha, hreads⟩ := A.assignedCopies m i d _ ⟨v, rfl⟩
    exact BindingVacancyBanks.assigned_reads_hasSum x i m d ha hreads
  firstApart := BindingVacancyBanks.firstApart x
  assignedApart := BindingVacancyBanks.assignedApart x
  across := BindingVacancyBanks.across x

/-- The ordinary Fock projection onto particle numbers zero, one and two. -/
def lowNumber (x : Realized c) : Op x.H := x.F.number.P (Iic (2 : ℝ))

private theorem lowNumber_eq_zero_of_waves {v : x.H.E}
    (h : ∀ n ≤ 2, x.F.wave n v =ᵐ[volume] 0) : lowNumber x v = 0 := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  change x.F.wave n (lowNumber x v) =ᵐ[volume] x.F.wave n 0
  have hc := x.F.count (Iic (2 : ℝ)) measurableSet_Iic n v
  by_cases hn : n ≤ 2
  · have hn' : (n : ℝ) ∈ Iic (2 : ℝ) := by
      change (n : ℝ) ≤ 2
      exact_mod_cast hn
    filter_upwards [hc, h n hn, zero_wave x n] with k hk hv h0
    simpa only [lowNumber, ite_eq_left hn', hv, h0] using hk
  · have hn' : (n : ℝ) ∉ Iic (2 : ℝ) := by
      change ¬ (n : ℝ) ≤ 2
      exact_mod_cast hn
    filter_upwards [hc, zero_wave x n] with k hk h0
    simpa only [lowNumber, ite_eq_right hn', h0, Pi.zero_apply] using hk

/-- Every closed source row is above the two-particle cut because each
generating section carries its three marker particles. -/
theorem rowSpan_lowNumber_zero {m : ℕ} {copy : Bool} {U : Set ℝ} {v : x.H.E}
    (hv : v ∈ rowSpan x p m copy U) : lowNumber x v = 0 := by
  let L := RowTableSpectrum.rowSubmodule p x m copy U
  have hL : L ≤ (lowNumber x).toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ (lowNumber x).isClosed_ker
    apply Submodule.span_le.mpr
    rintro w ⟨n, g, hard, hz, hw⟩
    exact lowNumber_eq_zero_of_waves (fun k hk => hz k (by omega))
  apply hL
  change v ∈ (RowTableSpectrum.rowSubmodule p x m copy U : Set x.H.E)
  rwa [RowTableSpectrum.rowSubmodule_coe p x m copy U]

theorem vacancy_lowNumber_zero {I : Set ℝ} (V : Vacancy x I) {v : x.H.E}
    (hv : V.reads v) : lowNumber x v = 0 :=
  lowNumber_eq_zero_of_waves (fun n hn => hv.1 n (by omega) (by omega))

private theorem fixed_lowNumber_zero {M : Body.Assignment f p} (C : Compression M)
    (m : ℕ) (v : x.H.E) : lowNumber x (C.fixed m v) = 0 := by
  by_cases hm : M.first ≤ m
  · have hr (copy : Bool) (w : x.H.E) : lowNumber x (C.row m copy w) = 0 := by
      apply rowSpan_lowNumber_zero (p := p) (m := m) (copy := copy) (U := univ)
      rw [← C.rowRange m hm copy]
      exact ⟨w, rfl⟩
    simp only [C.fixed_eq, add_apply, sub_apply, mul_apply_eq_comp, map_add, map_sub, hr, sub_zero, add_zero]
  · simp only [C.fixed_eq, C.rowBeforeStart m (lt_of_not_ge hm), zero_mul, sub_zero,
      add_zero, zero_apply, map_zero]

private theorem level_annihilates_lowNumber {P : Op x.H} (hP : Body.project P)
    (h : ∀ v, lowNumber x (P v) = 0) (v : x.H.E) : P (lowNumber x v) = 0 := by
  have he : lowNumber x * P = 0 := ContinuousLinearMap.ext h
  have hs : IsSelfAdjoint (lowNumber x) := x.F.number.symm _ measurableSet_Iic
  have hz : P * lowNumber x = 0 := by
    simpa only [star_mul, hP.1.star_eq, hs.star_eq, star_zero] using congrArg star he
  exact congrArg (fun T : Op x.H => T v) hz

/-- Both the binding and its inverse are the identity on the whole
zero-, one- and two-particle subspace. -/
theorem binding_fixes_lowNumber {M : Body.Assignment f p} (D : Binding M) (v : x.H.E) :
    f.binding (lowNumber x v) = lowNumber x v ∧ f.binding.symm (lowNumber x v) = lowNumber x v := by
  have h₁ : ∀ d m, D.firstChain.level d m (lowNumber x v) = 0 := by
    intro d m
    apply level_annihilates_lowNumber (D.firstChain.projection d m) _ v
    intro w
    cases d with
    | zero =>
      rw [D.firstHead]
      exact fixed_lowNumber_zero D.compression m w
    | succ d => exact vacancy_lowNumber_zero (D.firstVacancy m d) (D.firstWave m d w)
  have h₂ : ∀ d a, D.assignedChain.level d a (lowNumber x v) = 0 := by
    rintro d ⟨m, i⟩
    apply level_annihilates_lowNumber (D.assignedChain.projection d (m, i)) _ v
    intro w
    exact vacancy_lowNumber_zero (D.assignedVacancy i m d) (D.assignedWave m i d w)
  have h := D.identityOutside h₁ h₂
  exact ⟨h, by nth_rewrite 1 [← h]; exact f.binding.symm_apply_apply _⟩

theorem binding_fixes_number_sector {M : Body.Assignment f p} (D : Binding M)
    {n : ℕ} (hn : n ≤ 2) (v : x.H.E) :
    let w := x.F.number.P ({(n : ℝ)} : Set ℝ) v
    f.binding w = w ∧ f.binding.symm w = w := by
  let U : Set ℝ := {(n : ℝ)}
  have hU : U ⊆ Iic (2 : ℝ) := singleton_subset_iff.mpr (by
    change (n : ℝ) ≤ 2
    exact_mod_cast hn)
  have he : lowNumber x * x.F.number.P U = x.F.number.P U := by
    rw [lowNumber, ← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _),
      inter_eq_right.mpr hU]
  have hx : lowNumber x (x.F.number.P U v) = x.F.number.P U v :=
    congrArg (fun T : Op x.H => T v) he
  simpa only [hx] using binding_fixes_lowNumber D (x.F.number.P U v)

end QG.Scalar.Binding.BindingChainAssembly
