import QG.Scalar.Integration.Splitting.RegisteredGroupSections

/-! A single conull set supports all spatial cut identities in the spectator fibres. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields
open ScalarConversion (spectatorFibres)
open private groupLeg_sections_ae from QG.Scalar.Integration.Splitting.RegisteredGroupSections

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem contraction_tendsto_of_dense {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : ℕ → E} (hd : DenseRange d)
    {P : ℕ → E →L[ℂ] E} {Q : E →L[ℂ] E} (hP : ∀ j, ‖P j‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (h : ∀ m, Tendsto (fun j => P j (d m)) atTop (𝓝 (Q (d m)))) (u : E) :
    Tendsto (fun j => P j u) atTop (𝓝 (Q u)) := by
  have hDist (R : E →L[ℂ] E) (hR : ‖R‖ ≤ 1) (x y : E) :
      dist (R x) (R y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (R.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (one_mul _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hThird : 0 < ε / 3 := by positivity
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hd u) _ hThird
  filter_upwards [Metric.tendsto_nhds.mp (h m) _ hThird] with j hj
  have hin := (hDist (P j) (hP j) u (d m)).trans_lt hm
  have hout := (hDist Q hQ u (d m)).trans_lt hm
  rw [dist_comm (Q u)] at hout
  exact (dist_triangle4 (P j u) (P j (d m)) (Q (d m)) (Q u)).trans_lt
    (by linarith only [hin, hj, hout])

/-- A row preserving joint active momentum and spectator cuts disintegrates
into rows preserving every active spatial cut on one conull set. -/
theorem groupLeg_sections (c : Constants) {a b n : ℕ}
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n))) (hT : GroupLegCuts c T) :
    ∃ A : Modes n → Lp ℂ 2 (dm a) →L[ℂ] Lp ℂ 2 (dm b),
      (∀ u, ∀ᵐ z ∂dm n, spectatorFibres b n (T u) z = A z (spectatorFibres a n u z)) ∧
      ∀ᵐ z ∂dm n, ∀ (B : Set Space3) (hB : MeasurableSet B) u,
        A z (groupSpatialCut c a hB u) = groupSpatialCut c b hB (A z u) := by
  let : IsSeparable (dm a) := isSeparable_of_sigmaFinite _
  let : IsSeparable (dm b) := isSeparable_of_sigmaFinite _
  obtain ⟨A, hA, hLocal⟩ := groupLeg_sections_ae c T hT
  let E := Lp ℂ 2 (dm a)
  let F := Lp ℂ 2 (dm b)
  let Cut := {B : Set Space3 // MeasurableSet B}
  let P (B : Cut) : E →L[ℂ] E := groupSpatialCut c a B.property
  let Q (B : Cut) : F →L[ℂ] F := groupSpatialCut c b B.property
  let code (B : Cut) : (ℕ → E) × (ℕ → F) :=
    (fun m => P B (denseSeq E m), fun m => Q B (denseSeq F m))
  let : Nonempty (range code) := ⟨⟨code ⟨univ, MeasurableSet.univ⟩, mem_range_self _⟩⟩
  let d := denseSeq (range code)
  choose cut hCut using fun j => (d j).property
  have hNorm (k : ℕ) (B : Cut) : ‖groupSpatialCut c k B.property‖ ≤ 1 :=
    hardModeCut_norm (groupSpatialEvent_measurable c k B.property)
  refine ⟨A, hA, ?_⟩
  filter_upwards [ae_all_iff.mpr fun j => hLocal (cut j).val (cut j).property] with z hz
  intro B hB u
  let target : Cut := ⟨B, hB⟩
  let p : range code := ⟨code target, mem_range_self target⟩
  obtain ⟨s, hMem, hLim⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq (range code) p)
  choose idx hIdx using hMem
  have hCode : Tendsto (fun j => code (cut (idx j))) atTop (𝓝 (code target)) := by
    refine (continuous_subtype_val.continuousAt.tendsto.comp hLim).congr fun j => ?_
    change (s j).val = code (cut (idx j))
    rw [hCut]
    exact congrArg Subtype.val (hIdx j).symm
  have hIn (v : E) : Tendsto (fun j => P (cut (idx j)) v) atTop (𝓝 (P target v)) := by
    apply contraction_tendsto_of_dense (denseRange_denseSeq E)
      (fun j => hNorm a (cut (idx j))) (hNorm a target)
    intro m
    exact (((continuous_apply m).comp continuous_fst).tendsto (code target)).comp hCode
  have hOut (v : F) : Tendsto (fun j => Q (cut (idx j)) v) atTop (𝓝 (Q target v)) := by
    apply contraction_tendsto_of_dense (denseRange_denseSeq F)
      (fun j => hNorm b (cut (idx j))) (hNorm b target)
    intro m
    exact (((continuous_apply m).comp continuous_snd).tendsto (code target)).comp hCode
  change A z (P target u) = Q target (A z u)
  apply tendsto_nhds_unique (((A z).continuous.tendsto (P target u)).comp (hIn u))
  exact (hOut (A z u)).congr fun j => (hz (idx j) u).symm

end QG.Scalar.Integration.RegisteredSplitting
