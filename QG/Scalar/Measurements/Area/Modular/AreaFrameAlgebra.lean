import QG.Scalar.Measurements.Area.Modular.AreaFrameExhaustion
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! Strong generation by nested finite symplectic spans of the original interval reads. -/

noncomputable section

open MeasureTheory Set Filter TopologicalSpace QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Canonical.Null
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open private mem_generated_of_mem generated_mono generated_strong_limit amplitude_limit
  from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

private theorem interval_generated_idem {K : Hilbert} (A : Algebra K) :
    generated (generated A) = generated A := by
  apply le_antisymm
  · intro T hT U hU
    have hUstar : U.adjoint ∈ commutant (A ∪ (fun C : Op K => C.adjoint) '' A) := by
      intro C hC
      have h : Commute U C.adjoint := by
        rcases hC with hC | ⟨C, hC, rfl⟩
        · exact hU _ (Or.inr ⟨C, hC, rfl⟩)
        · rw [ContinuousLinearMap.adjoint_adjoint]
          exact hU _ (Or.inl hC)
      exact h.star_left
    apply hT U
    rintro C (hC | ⟨C, hC, rfl⟩)
    · exact (hC _ hU).symm
    · have h : Commute U.adjoint C := (hC _ hUstar).symm
      exact h.star_right
  · exact fun _ h => mem_generated_of_mem h

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics} {S : Set Species} {L : ℝ}

/-- A finite span's literal interval reads, before taking its bicommutant. -/
def intervalSpanReads (w : Field x) (B : FlatInverse e H I) (L : ℝ)
    (V : Submodule ℝ Profile) : Algebra x.H :=
  {A | ∃ Y ∈ V, A = intervalRead w B L Y}

private theorem intervalDenseList (B : FlatInverse e H I) (L : ℝ) :
    ∃ d : ℕ → intervalProfiles I S, ∀ Y : intervalProfiles I S,
      ∃ k : ℕ → ℕ, Tendsto (fun n => ampLp (dilate L (B.test (d (k n))))) atTop
        (𝓝 (ampLp (dilate L (B.test Y)))) := by
  classical
  let f (Y : intervalProfiles I S) := ampLp (dilate L (B.test Y))
  let R := Set.range f
  let : Nonempty R := ⟨⟨f 0, ⟨0, rfl⟩⟩⟩
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let : SeparableSpace R := Topology.IsEmbedding.subtypeVal.separableSpace
  let D := denseSeq R
  choose d hd using fun n => (D n).property
  refine ⟨d, fun Y => ?_⟩
  have hC : (⟨f Y, Set.mem_range_self Y⟩ : R) ∈ closure (Set.range D) :=
    denseRange_denseSeq R _
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hC
  choose k hk using ha
  refine ⟨k, ?_⟩
  have ht := (continuous_subtype_val.tendsto (⟨f Y, Set.mem_range_self Y⟩ : R)).comp hlim
  change Tendsto (fun n => f (d (k n))) atTop (𝓝 (f Y))
  exact ht.congr fun n => (congrArg Subtype.val (hk n)).symm.trans (hd (k n)).symm

/-- The physical interval algebra is normally exhausted by literal reads of finite
nondegenerate profile spans at every fixed positive dilation. -/
theorem intervalSpan_normalExhaustion (w : Field x) (B : FlatInverse e H I)
    (S : Set Species) {L : ℝ} (hL : 0 < L) :
    ∃ V : ℕ → Submodule ℝ Profile, Monotone V ∧
      (∀ n, Module.Finite ℝ (V n) ∧
        ∀ Y ∈ V n, smoothList Y I.range ∧ chosen S Y ∧
          ((∀ Z ∈ V n, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0)) ∧
      normalExhaustion (intervalAlgebra w B S L) (fun n => generated (intervalSpanReads w B L (V n))) := by
  obtain ⟨d, hd⟩ := intervalDenseList (S := S) B L
  obtain ⟨U, hU, hfin, hdU⟩ := intervalProfiles_finite_exhaustion B d
  let V (n : ℕ) : Submodule ℝ Profile := (U n).map (intervalProfiles I S).subtype
  have hV : Monotone V := fun _ _ h => Submodule.map_mono (hU h)
  have hSub (n : ℕ) : V n ≤ intervalProfiles I S := by
    rintro _ ⟨Y, _, rfl⟩
    exact Y.property
  refine ⟨V, hV, fun n => ?_, ?_⟩
  · let := (hfin n).1
    refine ⟨inferInstanceAs (Module.Finite ℝ ((U n).map (intervalProfiles I S).subtype)), ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    refine ⟨Y.property.1, Y.property.2, fun h => ?_⟩
    have hzero : (⟨Y, hY⟩ : U n) = 0 := (hfin n).2.1 _ fun Z =>
      (intervalForm_apply B Y Z).trans (h Z.val.val ⟨Z, Z.property, rfl⟩)
    exact congrArg (fun y : U n => y.val.val) hzero
  · let G (n : ℕ) := generated (intervalSpanReads w B L (V n))
    let J : Algebra x.H := {A | ∃ Y, chosen S Y ∧ smoothList Y I.range ∧ A = intervalRead w B L Y}
    have hG (n : ℕ) : G n ⊆ generated J := generated_mono (by
      rintro _ ⟨Y, hY, rfl⟩
      exact ⟨Y, (hSub n hY).2, (hSub n hY).1, rfl⟩)
    refine ⟨fun n m h => generated_mono (by rintro _ ⟨Y, hY, rfl⟩; exact ⟨Y, hV h hY, rfl⟩),
      fun n => interval_generated_idem _, ?_⟩
    change generated (⋃ n, G n) = generated J
    apply le_antisymm
    · exact (generated_mono (iUnion_subset hG)).trans (interval_generated_idem J).le
    · refine (generated_mono ?_).trans (interval_generated_idem (⋃ n, G n)).le
      rintro _ ⟨Y, hYS, hY, rfl⟩
      let y : intervalProfiles I S := ⟨Y, hY, hYS⟩
      obtain ⟨k, hk⟩ := hd y
      have hLim : L2Limit atTop (fun n => dilate L (B.test (d (k n)))) (dilate L (B.test Y)) :=
        amplitude_limit (dilate_valid hL (B.finite _ hY).1)
          (fun n => dilate_valid hL (B.finite _ (d (k n)).property.1).1) hk
      apply generated_strong_limit (A := ⋃ n, G n) (T := intervalRead w B L Y)
        (Tn := fun n => intervalRead w B L (d (k n))) (fun n => mem_generated_of_mem ?_)
        (w.strong _ _ hLim)
      refine Set.mem_iUnion.mpr ⟨k n + 1, mem_generated_of_mem ?_⟩
      exact ⟨_, ⟨d (k n), hdU (k n), rfl⟩, rfl⟩

/-- The remaining geometric input for physical frames is a split whose left pull range
is the bicommutant of the literal reads of each finite nondegenerate profile span. -/
theorem physicalFrames_of_intervalSpanSplits (w : Field x) (B : FlatInverse e H I)
    (S : Set Species) {L : ℝ} (hL : 0 < L)
    (hs : ∀ V : Submodule ℝ Profile, Module.Finite ℝ V →
      (∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
        ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0)) →
      ∃ K R : Hilbert, ∃ J : Split K R x.H,
        Set.range J.left.pull = generated (intervalSpanReads w B L V)) :
    ∃ F : Corners x.H (intervalAlgebra w B S L), physicalFrames w B S L F := by
  classical
  obtain ⟨V, _, hV, hN⟩ := intervalSpan_normalExhaustion w B S hL
  choose K R J hJ using fun n => hs (V n) (hV n).1 (hV n).2
  have hEq : (fun n => Set.range (J n).left.pull) =
      fun n => generated (intervalSpanReads w B L (V n)) := funext hJ
  exact ⟨⟨K, R, J, hEq ▸ hN⟩, fun n => ⟨V n, (hV n).1, (hV n).2, hJ n⟩⟩

end QG.Scalar.Laboratory
