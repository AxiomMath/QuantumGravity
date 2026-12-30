import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPathSelection
import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBypass
import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBodyEffect

/-! A single source insertion on strict contact paths and on their coherent column. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Microscopic.StrictMixerPath

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*}
  {dim : Level → ℕ}

/-- Follow one strict path by a strict path from its endpoint. -/
def append {start middle finish : Level} (p : StrictMixerPath Edge start middle)
    (q : StrictMixerPath Edge middle finish) : StrictMixerPath Edge start finish :=
  match q with
  | .nil => p
  | .snoc prior h edge => .snoc (p.append prior) h edge

private theorem finish_le_start {start finish : Level} (p : StrictMixerPath Edge start finish) :
    finish ≤ start := by
  induction p with
  | nil => exact le_rfl
  | snoc _ h _ ih => exact h.le.trans ih

private theorem source_le_start {start finish r : Level} (p : StrictMixerPath Edge start finish)
    (hr : r ∈ p.sources) : r ≤ start := by
  induction p with
  | nil => simp [sources] at hr
  | snoc prior _ _ ih =>
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact finish_le_start prior
    · exact ih hr

variable (A : ∀ s t, Edge s t → Matrix (Fin (dim t)) (Fin (dim s)) ℂ)

theorem amplitude_append {start middle finish : Level} (p : StrictMixerPath Edge start middle)
    (q : StrictMixerPath Edge middle finish) (z : MixerTuple dim) :
    amplitude A (p.append q) z = amplitude A q z * amplitude A p z := by
  induction q with
  | nil => simp [append, amplitude]
  | snoc prior h edge ih => simp only [append, amplitude, ih, Matrix.mul_assoc]

private theorem mem_sources_snoc {start s t r : Level} (prior : StrictMixerPath Edge start s)
    (h : t < s) (edge : Edge s t) : r ∈ (prior.snoc h edge).sources ↔ r = s ∨ r ∈ prior.sources :=
  Finset.mem_insert

/-- Replacing an unused source mixer leaves the entire path amplitude fixed. -/
theorem amplitude_update_of_not_mem_sources [DecidableEq Level] {start finish r : Level}
    (p : StrictMixerPath Edge start finish) (hr : r ∉ p.sources)
    (z : MixerTuple dim) (u : LevelMixer (dim r)) :
    amplitude A p (Function.update z r u) = amplitude A p z := by
  induction p with
  | nil => rfl
  | @snoc s t prior h edge ih =>
    have hne : s ≠ r := fun hsr => hr ((mem_sources_snoc prior h edge).mpr (Or.inl hsr.symm))
    have hprior : r ∉ prior.sources := fun hmem => hr ((mem_sources_snoc prior h edge).mpr (Or.inr hmem))
    simp only [amplitude, Function.update_of_ne hne, ih hprior]

/-- The actual edge departing `r` and the two paths on its sides. -/
structure SourceSplit {start finish : Level} (p : StrictMixerPath Edge start finish)
    (r : Level) where
  next : Level
  strict : next < r
  prefixPath : StrictMixerPath Edge start r
  edge : Edge r next
  suffix : StrictMixerPath Edge next finish
  reassemble : (prefixPath.snoc strict edge).append suffix = p

/-- Isolate the unique departing edge by tracing the original path backwards. -/
def splitSource {start finish r : Level} (p : StrictMixerPath Edge start finish)
    (hr : r ∈ p.sources) : SourceSplit p r := by
  induction p with
  | nil => simp [sources] at hr
  | @snoc s t prior h edge ih =>
    by_cases hrs : r = s
    · subst r
      exact ⟨t, h, prior, edge, .nil, rfl⟩
    · have c := ih ((Finset.mem_insert.mp hr).resolve_left hrs)
      exact ⟨c.next, c.strict, c.prefixPath, c.edge, c.suffix.snoc h edge,
        congrArg (fun q => q.snoc h edge) c.reassemble⟩

theorem SourceSplit.prefix_update [DecidableEq Level] {start finish r : Level} {p : StrictMixerPath Edge start finish}
    (c : SourceSplit p r) (z : MixerTuple dim) (u : LevelMixer (dim r)) :
    amplitude A c.prefixPath (Function.update z r u) = amplitude A c.prefixPath z :=
  amplitude_update_of_not_mem_sources A c.prefixPath
    (fun hr => (lt_irrefl r) (endpoint_lt_of_mem_sources c.prefixPath hr)) z u

theorem SourceSplit.suffix_update [DecidableEq Level] {start finish r : Level} {p : StrictMixerPath Edge start finish}
    (c : SourceSplit p r) (z : MixerTuple dim) (u : LevelMixer (dim r)) :
    amplitude A c.suffix (Function.update z r u) = amplitude A c.suffix z :=
  amplitude_update_of_not_mem_sources A c.suffix
    (fun hr => (not_le_of_gt c.strict) (source_le_start c.suffix hr)) z u

/-- The updated source matrix occurs once, between the original prefix and
the original suffix (including the edge that departs the source). -/
theorem SourceSplit.amplitude_update [DecidableEq Level] {start finish r : Level}
    {p : StrictMixerPath Edge start finish} (c : SourceSplit p r)
    (z : MixerTuple dim) (u : LevelMixer (dim r)) :
    amplitude A p (Function.update z r u) =
      (amplitude A c.suffix z * A r c.next c.edge) * u.val * amplitude A c.prefixPath z := by
  conv_lhs => rw [← c.reassemble, amplitude_append]
  simp only [amplitude, c.prefix_update A, c.suffix_update A, Function.update_self, Matrix.mul_assoc]

end QG.Scalar.Microscopic.StrictMixerPath

namespace QG.Scalar.Microscopic.PhysicalClockPathSelection.RetainedPaths

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open StrictMixerPath QG.Scalar.Evaporation.ClockPathMean QG.Scalar.Evaporation.ScalarBypass

variable {s : IdleLaw.Setting} {d : Mesh s} {J : Finset ℕ}
  (D : Allocation d) (F : Barrier) (P : RetainedPaths d J) (r : J)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "Dim" => (fun u : J => dimension d (Subtype.val u))

/-- Labels for the summands whose original path uses this source. -/
abbrev SourceUsers := { i : Fin P.count // r ∈ (P.path i).sources }

/-- A Hilbert spectator carrying one scalar coordinate per active path. -/
abbrev SourceSpectator := PiLp 2 (fun _ : P.SourceUsers r => ℂ)

local notation "Output" => PiLp 2 (fun _ : Fin (Dim P.finish) => E)

/-- The original incident body column after each active path's exact prefix. -/
def sourceInput (z : MixerTuple Dim) : Body (Dim r) (P.SourceSpectator r) :=
  WithLp.toLp 2 fun k => WithLp.toLp 2 fun i =>
    (amplitude (contact D F) (splitSource (P.path i.val) i.property).prefixPath z *ᵥ P.incident) k

private def sourceTailMatrix (z : MixerTuple Dim) (i : P.SourceUsers r) :
    Matrix (Fin (Dim P.finish)) (Fin (Dim r)) ℂ :=
  let c := splitSource (P.path i.val) i.property
  amplitude (contact D F) c.suffix z * contact D F r c.next c.edge

/-- Apply the active paths' original suffixes, including their departing
contact matrices, and add the fixed clock sections at the terminal level. -/
def sourceSuffix (e : Fin P.count → E) (z : MixerTuple Dim) :
    Body (Dim r) (P.SourceSpectator r) →L[ℂ] Output :=
  ∑ i : P.SourceUsers r, ∑ k : Fin (Dim r),
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : P.SourceUsers r => ℂ) i).comp
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin (Dim r) => P.SourceSpectator r) k)).smulRight
      (WithLp.toLp 2 fun j => sourceTailMatrix D F P r z i j k • e i.val)

/-- The coherent sum over the original paths using the source. -/
def sourceActive (e : Fin P.count → E) (z : MixerTuple Dim) : Output :=
  ∑ i : P.SourceUsers r, column (contact D F) P.path P.incident e i.val z

/-- The coherent sum over the original paths bypassing the source. -/
def sourceBypass (e : Fin P.count → E) (z : MixerTuple Dim) : Output :=
  ∑ i : {i : Fin P.count // r ∉ (P.path i).sources},
    column (contact D F) P.path P.incident e i.val z

theorem sourceBypass_update (e : Fin P.count → E) (z : MixerTuple Dim)
    (u : LevelMixer (Dim r)) :
    P.sourceBypass D F r e (Function.update z r u) = P.sourceBypass D F r e z := by
  unfold sourceBypass
  apply Finset.sum_congr rfl
  intro i _
  rw [column, column, amplitude_update_of_not_mem_sources _ _ i.property]

theorem sourceInput_update (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.sourceInput D F r (Function.update z r u) = P.sourceInput D F r z := by
  simp only [sourceInput, SourceSplit.prefix_update]

theorem sourceSuffix_update (e : Fin P.count → E) (z : MixerTuple Dim)
    (u : LevelMixer (Dim r)) :
    P.sourceSuffix D F r e (Function.update z r u) = P.sourceSuffix D F r e z := by
  simp only [sourceSuffix, sourceTailMatrix, SourceSplit.suffix_update]

/-- All active paths use the same source mixer acting once on the stacked
incident prefixes. -/
theorem sourceActive_update (e : Fin P.count → E) (z : MixerTuple Dim)
    (u : LevelMixer (Dim r)) :
    P.sourceActive D F r e (Function.update z r u) =
      P.sourceSuffix D F r e z (mix u (P.sourceInput D F r z)) := by
  unfold sourceActive sourceSuffix
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let c := splitSource (P.path i.val) i.property
  have hc := c.amplitude_update (contact D F) z u
  rw [column, hc]
  ext j : 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [sourceTailMatrix, sourceInput, c, mix, PiLp.proj_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    WithLp.ofLp_toLp, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_smul, smul_smul, mul_comm]

/-- With every other source fixed, the original coherent column is affine
in the one updated source mixer. -/
theorem coherent_update (e : Fin P.count → E) (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.coherent D F e (Function.update z r u) =
      P.sourceSuffix D F r e z (mix u (P.sourceInput D F r z)) + P.sourceBypass D F r e z := by
  rw [← sourceActive_update, ← sourceBypass_update _ _ _ _ _ _ u]
  unfold coherent sourceActive sourceBypass
  exact (Fintype.sum_subtype_add_sum_subtype
    (fun i : Fin P.count => r ∈ (P.path i).sources) _).symm

/-- The original bypass versus active interference for the terminal effect. -/
def sourceInterference (e : Fin P.count → E) (B : Output →L[ℂ] Output)
    (z : MixerTuple Dim) : ℂ :=
  ⟪P.sourceBypass D F r e z, B (P.sourceActive D F r e z)⟫_ℂ

private theorem sourceInterference_continuous (e : Fin P.count → E) (B : Output →L[ℂ] Output) :
    Continuous (P.sourceInterference D F r e B) := by
  unfold sourceInterference sourceBypass sourceActive
  exact (continuous_finsetSum _ fun i _ => column_continuous _ _ _ _ i.val).inner
    (B.continuous.comp (continuous_finsetSum _ fun i _ => column_continuous _ _ _ _ i.val))

theorem sourceInterference_update (e : Fin P.count → E) (B : Output →L[ℂ] Output)
    (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.sourceInterference D F r e B (Function.update z r u) =
      ⟪P.sourceBypass D F r e z, B (P.sourceSuffix D F r e z (mix u (P.sourceInput D F r z)))⟫_ℂ := by
  rw [sourceInterference, sourceBypass_update, sourceActive_update]

variable [CompleteSpace E]

private theorem conditional_interference_congr {n : ℕ} {S H : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (test : LevelMixer n → ℂ) (T : Body n S →L[ℂ] H) (B : H →L[ℂ] H)
    (v : Body n S) (b : H) (ht : ∀ u, test u = ⟪b, B (T (mix u v))⟫_ℂ) :
    (∫ u, test u ∂levelMixerHaar n) = 0 ∧
    (∫ u, ‖test u‖ ^ 2 ∂levelMixerHaar n) ≤
      (‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2) / (n : ℝ) := by
  rw [funext ht]
  exact interference T B v b

/-- The conditional Haar estimate with the actual suffix operator, incident prefixes and
bypass column on the retained contact paths. -/
theorem sourceInterference_conditional (e : Fin P.count → E) (B : Output →L[ℂ] Output)
    (z : MixerTuple Dim) :
    (∫ u, P.sourceInterference D F r e B (Function.update z r u) ∂levelMixerHaar (Dim r)) = 0 ∧
    (∫ u, ‖P.sourceInterference D F r e B (Function.update z r u)‖ ^ 2
      ∂levelMixerHaar (Dim r)) ≤
      (‖B‖ ^ 2 * ‖P.sourceSuffix D F r e z‖ ^ 2 * ‖P.sourceBypass D F r e z‖ ^ 2 *
        ‖P.sourceInput D F r z‖ ^ 2) / (Dim r : ℝ) :=
  conditional_interference_congr (n := Dim r) (S := P.SourceSpectator r) (H := Output)
    (fun u => P.sourceInterference D F r e B (Function.update z r u))
    (P.sourceSuffix D F r e z) B (P.sourceInput D F r z) (P.sourceBypass D F r e z)
    (P.sourceInterference_update D F r e B z)

/-- Average the conditional bound on the same product Haar measure. The
physical operator and column norm budget is an explicit uniform input. -/
theorem sourceInterference_integral (e : Fin P.count → E) (B : Output →L[ℂ] Output) {K : ℝ}
    (hK : ∀ z, ‖B‖ ^ 2 * ‖P.sourceSuffix D F r e z‖ ^ 2 * ‖P.sourceBypass D F r e z‖ ^ 2 *
      ‖P.sourceInput D F r z‖ ^ 2 ≤ K) :
    (∫ z, P.sourceInterference D F r e B z ∂mixerTupleHaar Dim) = 0 ∧
    (∫ z, ‖P.sourceInterference D F r e B z‖ ^ 2 ∂mixerTupleHaar Dim) ≤ K / (Dim r : ℝ) := by
  refine interference_update r B (P.sourceInterference D F r e B)
    (sourceInterference_continuous D F P r e B) (P.sourceSuffix D F r e) (P.sourceInput D F r)
    (P.sourceBypass D F r e) ?_ hK
  intro z u
  rw [show (fun a b : J => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq J)
    from Subsingleton.elim _ _]
  exact P.sourceInterference_update D F r e B z u


/-- The complete retained scalar effect on the original coherent column,
conditioned on the remaining mixers. The right side keeps the actual
pulled-back effect norm and both interference costs. -/
theorem coherent_conditional_variance (hn : 2 ≤ Dim r) (e : Fin P.count → E)
    (B : Output →L[ℂ] Output) (z : MixerTuple Dim) :
    let T := P.sourceSuffix D F r e z
    let v := P.sourceInput D F r z
    let b := P.sourceBypass D F r e z
    let f (u : LevelMixer (Dim r)) :=
      let x := P.coherent D F e (Function.update z r u)
      ⟪x, B x⟫_ℂ
    (∫ u, ‖f u - ∫ y, f y ∂levelMixerHaar (Dim r)‖ ^ 2 ∂levelMixerHaar (Dim r)) ≤
      3 * ((Dim r : ℝ) * ‖T.adjoint.comp (B.comp T)‖ ^ 2 * ‖v‖ ^ 4 / ((Dim r : ℝ) ^ 2 - 1) +
        2 * (‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2) / (Dim r : ℝ)) := by
  intro T v b f
  let g (u : LevelMixer (Dim r)) := ⟪b + T (mix u v), B (b + T (mix u v))⟫_ℂ
  have hfg : f = g := by
    funext u
    change ⟪P.coherent D F e (Function.update z r u),
      B (P.coherent D F e (Function.update z r u))⟫_ℂ = _
    rw [P.coherent_update D F r e z u, add_comm]
  rw [hfg]
  exact QG.Scalar.Evaporation.ScalarBodyEffect.affine_variance (n := Dim r) (E := P.SourceSpectator r)
    (H := Output) hn T B v b

end QG.Scalar.Microscopic.PhysicalClockPathSelection.RetainedPaths
