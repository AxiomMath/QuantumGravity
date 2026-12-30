import QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCopySupport
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

/-! All assigned vacancy copies and their common physical source actions. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.BindingAssignedCopies

open BindingPhysicalSource (MovingSymmetries commute_apply range_mapsTo)
open BindingPhysicalLevels (assignedSource assignedHead withHead SourceActions)
open GlobalTableSpectrum (floor)
open private bindingReal_scale_cancel from QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c} {j : ℕ}
  (G : FixedCompression.Inputs p x j) (S : MovingSymmetries G)

private def Active (a : BindingHeadBins.Index) : Prop :=
  floor j ≤ a.1 ∧ (stripWindow a.2.1 ∩ RowTableBlocks.window a.1).Nonempty

private theorem row_admitted {a : BindingHeadBins.Index} (h : Active (j := j) a) : 1024 ≤ a.1 :=
  (le_max_left 1024 j).trans h.1

private theorem inactive_projection (a : BindingHeadBins.Index) (h : ¬ Active (j := j) a) :
    BindingHeadBins.projection G a = 0 := by
  by_cases hm : floor j ≤ a.1
  · apply BindingCopySupport.bin_eq_zero_of_strip_disjoint
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp (fun hI => h ⟨hm, hI⟩))
  · exact BindingCopySupport.bin_beforeFloor G a (lt_of_not_ge hm)

private theorem inactive_eq_zero (a : BindingHeadBins.Index) (h : ¬ Active (j := j) a)
    (u : BindingHeadBins.component G a) : u = 0 := by
  apply Subtype.ext
  obtain ⟨v, hv⟩ := u.property
  change u.val = 0
  exact hv.symm.trans (congrArg (fun P : Op x.H => P v) (inactive_projection G a h))

/-- The actual refined copy uses its physical bank at the specified depth. An
inactive index has zero source, so the zero map there is an isometry. -/
def refined (d : ℕ) (a : BindingHeadBins.Index) : BindingHeadBins.component G a →ₗᵢ[ℂ] x.H.E :=
  if h : Active (j := j) a then BindingVacancyCopies.assigned G S a d (row_admitted h) h.2
  else
    { toLinearMap := 0
      norm_map' u := by rw [inactive_eq_zero G a h u]; simp }

private theorem refined_active (d : ℕ) (a : BindingHeadBins.Index) (h : Active (j := j) a) :
    refined G S d a = BindingVacancyCopies.assigned G S a d (row_admitted h) h.2 :=
  dite_eq_left h

private theorem refined_inactive (d : ℕ) (a : BindingHeadBins.Index) (h : ¬ Active (j := j) a)
    (u : BindingHeadBins.component G a) : refined G S d a u = 0 := by
  rw [inactive_eq_zero G a h u, map_zero]

/-- All distinct prescribed banks have orthogonal refined copies. -/
theorem refinedOrthogonal : OrthogonalFamily ℂ
    (fun z : ℕ × BindingHeadBins.Index => ↥(BindingHeadBins.component G z.2))
    (fun z => refined G S z.1 z.2) := by
  rintro ⟨d, a⟩ ⟨e, b⟩ h u v
  change ⟪refined G S d a u, refined G S e b v⟫_ℂ = 0
  by_cases ha : Active (j := j) a
  · by_cases hb : Active (j := j) b
    · rw [refined_active G S d a ha, refined_active G S e b hb]
      exact BindingVacancyCopies.assigned_orthogonal G S a b d e h
        (row_admitted ha) (row_admitted hb) ha.2 hb.2 u v
    · rw [refined_inactive G S e b hb v, inner_zero_right]
  · rw [refined_inactive G S d a ha u, inner_zero_left]

private theorem depthOrthogonal (d : ℕ) : OrthogonalFamily ℂ
    (fun a : BindingHeadBins.Index => ↥(BindingHeadBins.component G a)) (refined G S d) := by
  intro a b h u v
  have h' : (d, a) ≠ (d, b) := fun he => h (congrArg Prod.snd he)
  exact refinedOrthogonal G S h' u v

/-- At each depth the whole-strip copy is the finite assembly of the refined banks. -/
def stripCopy (d : ℕ) (a : ℕ × ℕ) : (assignedSource G a).E →ₗᵢ[ℂ] x.H.E :=
  BindingStripCopies.assemble G a.1 a.2 (BindingHeadCopies.stripOrthogonal G (depthOrthogonal G S d) a.1 a.2)

/-- The fixed head uses precisely the assigned banks at depth zero. -/
abbrev head : Op x.H := BindingHeadCopies.head G (depthOrthogonal G S 0)

theorem headNorm (v : x.H.E) : ‖head G S v‖ = ‖G.fixed v‖ :=
  BindingHeadBins.norm_assemble G (depthOrthogonal G S 0) v

/-- `next d` is the copy at physical depth `d + 1`. -/
abbrev next (d : ℕ) := stripCopy G S (d + 1)

/-- The complete family in the form used by the physical shift construction. -/
abbrev embed := withHead (assignedHead G (head G S) (headNorm G S)) (next G S)

/-- The head and all successors agree with the binwise assembly at their own depth. -/
theorem embed_apply (d : ℕ) (a : ℕ × ℕ) (u : (assignedSource G a).E) :
    embed G S d a u = stripCopy G S d a u := by
  cases d with
  | zero => exact BindingHeadCopies.head_apply_strip G (depthOrthogonal G S 0) a.1 a.2 u
  | succ d => rfl

/-- Orthogonality holds across every pair of distinct whole-strip levels. -/
theorem orthogonal : OrthogonalFamily ℂ
    (fun z : ℕ × (ℕ × ℕ) => (assignedSource G z.2).E) (fun z => embed G S z.1 z.2) := by
  rintro ⟨d, m, i⟩ ⟨e, n, l⟩ h u v
  rw [embed_apply, embed_apply]
  simp only [stripCopy, BindingStripCopies.assemble_apply]
  rw [sum_inner]
  simp only [inner_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro q _
  have he : ((d, m, ⟨i, k⟩) : ℕ × BindingHeadBins.Index) ≠ (e, n, ⟨l, q⟩) :=
    fun he => h (congrArg (fun z : ℕ × BindingHeadBins.Index => (z.1, z.2.1, z.2.2.1)) he)
  exact refinedOrthogonal G S he _ _

private theorem refined_patchSum (m i d : ℕ) (k : Fin (BindingMesh.count i))
    (u : BindingHeadBins.component G (m, ⟨i, k⟩)) :
    ∃ f : ℕ → x.H.E, HasSum f (refined G S d (m, ⟨i, k⟩) u) ∧ ∀ n,
      (vacancyFramePatch x (stripWindow i)
        (BindingVacancyBanks.assignedLabel ((i, m, d), BindingVacancyBanks.assignedSlot i (k, n)))).reads (f n) := by
  by_cases h : Active (j := j) (m, ⟨i, k⟩)
  · rw [refined_active G S d _ h]
    exact BindingVacancyCopies.assigned_patchSum G S (m, ⟨i, k⟩) d (row_admitted h) h.2 u
  · rw [refined_inactive G S d _ h u]
    refine ⟨0, hasSum_zero, fun n => ?_⟩
    let W := vacancyFramePatch x (stripWindow i)
      (BindingVacancyBanks.assignedLabel ((i, m, d), BindingVacancyBanks.assignedSlot i (k, n)))
    exact (VacancyPatchBanks.mem_readSubspace x W measurableSet_Ico 0).mp
      (VacancyPatchBanks.readSubspace x W measurableSet_Ico).zero_mem

private theorem hasSum_fin_prod {ι : Type*} [Fintype ι] {f : ι → ℕ → x.H.E} {v : ι → x.H.E}
    (h : ∀ k, HasSum (f k) (v k)) : HasSum (fun z : ι × ℕ => f z.1 z.2) (∑ k, v k) := by
  let slot (k : ι) (n : ℕ) : ι × ℕ := (k, n)
  have injective (k : ι) : Function.Injective (slot k) := fun _ _ h => congrArg Prod.snd h
  have hs := hasSum_sum (s := Finset.univ) fun k _ =>
    (hasSum_extend_zero (injective k)).mpr (h k)
  refine hs.congr_fun fun z => ?_
  rw [Finset.sum_eq_single z.1]
  · exact ((injective z.1).extend_apply _ _ z.2).symm
  · intro l _ hl
    have hnot : z ∉ Set.range (slot l) := by
      rintro ⟨n, hn⟩
      exact hl (congrArg Prod.fst hn)
    exact Function.extend_apply' (f := slot l) (f l) 0 z hnot
  · exact fun hz => (hz (Finset.mem_univ _)).elim

/-- The whole-strip copy has the required norm sum with each summand in its
own canonical physical patch, including depth zero and inactive bins. -/
theorem patchSum (m i d : ℕ) (u : (assignedSource G (m, i)).E) :
    ∃ f : Fin (BindingMesh.count i) × ℕ → x.H.E, HasSum f (embed G S d (m, i) u) ∧ ∀ k,
      (vacancyFramePatch x (stripWindow i)
        (BindingVacancyBanks.assignedLabel ((i, m, d), BindingVacancyBanks.assignedSlot i k))).reads (f k) := by
  choose f hs hr using fun k : Fin (BindingMesh.count i) =>
    refined_patchSum G S m i d k (BindingStripCopies.binVector G m i k u.val)
  refine ⟨fun z => f z.1 z.2, ?_, fun z => hr z.1 z.2⟩
  rw [embed_apply, stripCopy, BindingStripCopies.assemble_apply]
  exact hasSum_fin_prod hs

/-- Every installed strip copy lies in its canonical assigned vacancy bank. -/
theorem reads (m i d : ℕ) (u : (assignedSource G (m, i)).E) :
    (BindingVacancyBanks.assignedVacancy x i m d).reads (embed G S d (m, i) u) := by
  obtain ⟨f, hs, hr⟩ := patchSum G S m i d u
  exact BindingVacancyBanks.assigned_reads_hasSum x i m d hs hr

private def restrictBin (T : x.H.E →+ x.H.E)
    (commutes : ∀ a, Function.Commute (BindingHeadBins.projection G a) T)
    (a : BindingHeadBins.Index) (u : BindingHeadBins.component G a) : BindingHeadBins.component G a :=
  ⟨T u.val, range_mapsTo (commutes a) u.property⟩

private theorem commonAction (T : x.H.E →+ x.H.E)
    (commutes : ∀ a, Function.Commute (BindingHeadBins.projection G a) T)
    (active : ∀ d a (h : Active (j := j) a) (u : BindingHeadBins.component G a),
      T (BindingVacancyCopies.assigned G S a d (row_admitted h) h.2 u) =
        BindingVacancyCopies.assigned G S a d (row_admitted h) h.2 (restrictBin G T commutes a u)) :
    ∃ R : ∀ a, (assignedSource G a).E → (assignedSource G a).E,
      ∀ d a u, T (embed G S d a u) = embed G S d a (R a u) := by
  refine ⟨fun a => BindingStripCopies.restrictAction G a.1 a.2 T (fun k => commutes (a.1, ⟨a.2, k⟩)), ?_⟩
  rintro d ⟨m, i⟩ u
  rw [embed_apply, embed_apply]
  refine BindingStripCopies.assemble_intertwines G m i
    (BindingHeadCopies.stripOrthogonal G (depthOrthogonal G S d) m i)
    _ (fun k => restrictBin G T commutes (m, ⟨i, k⟩)) T ?_ ?_ u
  · intro k v
    exact Subtype.ext (commutes (m, ⟨i, k⟩) v.val)
  · intro k v
    by_cases h : Active (j := j) (m, ⟨i, k⟩)
    · rw [refined_active G S d _ h]
      exact active d _ h v
    · rw [refined_inactive G S d _ h, refined_inactive G S d _ h, map_zero]

/-- The same restricted momentum, sign, mate and rest rotation act at every depth. -/
theorem actions : SourceActions (embed G S) where
  momentum U hU := by
    let W := (fun z : Space3 => (c.hbar / c.length) • z) ⁻¹' U
    have hscale : Continuous ((c.hbar / c.length) • (id : Space3 → Space3)) :=
      continuous_id.const_smul (c.hbar / c.length)
    have hW : MeasurableSet W := hscale.measurable hU
    have hcut : RowMomentum.cut x W = x.F.charge.P (Prod.snd ⁻¹' U) := by
      unfold RowMomentum.cut
      congr 1
      ext z
      change (c.hbar / c.length) • ((c.length / c.hbar) • z.2) ∈ U ↔ z.2 ∈ U
      rw [smul_smul, mul_comm (c.hbar / c.length), bindingReal_scale_cancel, one_smul]
    rw [← hcut]
    exact commonAction G S (RowMomentum.cut x W).toLinearMap.toAddMonoidHom
      (fun a => commute_apply (BindingPhysicalSource.bin_momentum G S a hW))
      (fun d a h u => BindingPhysicalInsert.momentum (BindingVacancyCopies.assignedPlans a d (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) hW u)
  sign :=
    commonAction G S x.θ.boundary.symmetry.sign.toLinearEquiv.toLinearMap.toAddMonoidHom
      (fun a => commute_apply (BindingPhysicalSource.bin_sign G S a))
      (fun d a h u => BindingPhysicalInsert.sign (BindingVacancyCopies.assignedPlans a d (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) u)
  mate :=
    commonAction G S (RowMate.mateOp x.θ.boundary.symmetry).toLinearMap.toAddMonoidHom
      (BindingPhysicalSource.bin_mate G S)
      (fun d a h u => BindingPhysicalInsert.mate (BindingVacancyCopies.assignedPlans a d (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) u)
  rotation A hA :=
    commonAction G S (x.F.boost A).toLinearEquiv.toLinearMap.toAddMonoidHom
      (fun a => commute_apply (BindingPhysicalSource.bin_rotation G S a A hA))
      (fun d a h u => BindingPhysicalInsert.rotation (BindingVacancyCopies.assignedPlans a d (row_admitted h) h.2)
        (BindingPhysicalSource.assigned G S a (row_admitted h)) A hA u)

/-- The fixed head has the exact physical energy event for every refined source bin. -/
theorem exactBinSupport : BindingCompletionGraph.ExactBinSupport G (head G S) := by
  apply BindingHeadCopies.exactBinSupport_of_insertion G (depthOrthogonal G S 0)
  intro a u
  by_cases h : Active (j := j) a
  · rw [refined_active G S 0 a h]
    exact BindingVacancyCopies.assigned_energy G S a 0 (row_admitted h) h.2 u
  · rw [refined_inactive G S 0 a h u, map_zero]

end QG.Scalar.Binding.BindingAssignedCopies
