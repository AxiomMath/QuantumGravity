import QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
import QG.Scalar.Measurements.Stations.Pulses.StationOccupationFinite

/-! The actual writer is supported in one finite-dimensional bank
both before the pulse and during every driven and free prefix. -/

noncomputable section
open Set Module
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.Scalar.Records (ket_total)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅} {θ : P.box}

def stationWriterCard (k : Scale N) (C : ℝ) : ℕ :=
  Nat.card (StationOccupationLabels (stationWriterGroups k) (stationWriterCaps k C)
    (fun j : Fin k.s => (j, (none : Option (Fin 5 × Fin k.rows)))))

private theorem writerLetterOccupation (n : k.Ports → ℕ) (hn : ∀ j, n j ≤ 2*k.level) :
    StationOccupation (stationWriterGroups k) (stationWriterCaps k C) n := by
  intro g
  calc
    (∑ j ∈ stationWriterGroups k g, n j) ≤ ∑ _ ∈ stationWriterGroups k g, 2*k.level :=
      Finset.sum_le_sum fun j _ => hn j
    _ = 2*k.level*(stationWriterGroups k g).card := by simp [Nat.mul_comm]
    _ ≤ _ := le_max_right _ _

private theorem orthogonal_closed_columns {H : Hilbert} {s : Set H.E} {v : H.E}
    (h : ∀ u ∈ s, ⟪u, v⟫_ℂ = 0) :
    v ∈ (Submodule.span ℂ s).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure]
  have hs : Submodule.span ℂ s ≤ (ℂ ∙ v)ᗮ :=
    Submodule.span_le.mpr fun u hu => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h u hu)
  exact ((Submodule.span ℂ s).mem_orthogonal v).mpr fun u hu =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hu)

private theorem stationWriterPorts_support (W : Writer w S P A E θ L C) :
    W.ports (stationWritingBank W).starProjection = 1 := by
  obtain ⟨_, q, _, V, hV, hCoeff⟩ := W.fresh
  let labels := fun n => StationOccupation (stationWriterGroups k) (stationWriterCaps k C) n
  let incoming := {u : W.lab.equipment.E | ∃ n z, u = W.flagIncoming.column n z}
  let restricted := {u : W.lab.equipment.E | ∃ n z, labels n ∧ u = W.flagIncoming.column n z}
  let J := (Submodule.span ℂ incoming).topologicalClosure
  let K := (Submodule.span ℂ restricted).topologicalClosure
  have : CompleteSpace J := (Submodule.span ℂ incoming).isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace K := (Submodule.span ℂ restricted).isClosed_topologicalClosure.completeSpace_coe
  have hJ : isometry V J.starProjection = 1 := by
    rw [← hV]
    exact W.flagStockStart
  have hVin (v : k.Message.E) : V v ∈ J := by
    have he := DFunLike.congr_fun hJ v
    change V.toContinuousLinearMap.adjoint (J.starProjection (V v)) = v at he
    have hi : ⟪V v, J.starProjection (V v)⟫_ℂ = ⟪V v, V v⟫_ℂ := by
      calc
        _ = ⟪v, V.toContinuousLinearMap.adjoint (J.starProjection (V v))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = _ := by rw [he, V.inner_map_map]
    have heq := congrArg (RCLike.re (K := ℂ)) hi
    rw [← J.inner_starProjection_left_eq_right, J.re_inner_starProjection_eq_normSq, inner_self_eq_norm_sq] at heq
    change ‖J.starProjection (V v)‖ ^ 2 = ‖V v‖ ^ 2 at heq
    exact (J.mem_iff_norm_starProjection _).mpr (by nlinarith [norm_nonneg (V v), norm_nonneg (J.starProjection (V v))])
  have hKJ : K ≤ J := by
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨n, z, _, rfl⟩
    exact ⟨n, z, rfl⟩
  have hKB : K ≤ stationWritingBank W := by
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨n, z, hn, rfl⟩
    exact ⟨n, fun _ => true, z, hn, fun _ _ => rfl, (W.flagStock.incoming_column n z).symm⟩
  have hLetter (i : _) {n} (z : W.flagIncoming.idle.E) (hn : ¬labels n) :
      ⟪W.flagIncoming.column n z, V (ket i)⟫_ℂ = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, 2*k.level < n j := by
      by_contra! hall
      exact hn (writerLetterOccupation n hall)
    have hz (r : k.Codewords) : (∏ l, letterCoeff k.level (r l) (n l)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have h₁ : n j ≠ k.level := by omega
      have h₂ : n j ≠ 0 := by omega
      exact by
        by_cases h : r j = 0 <;> simp [letterCoeff, h, h₁, h₂, hj.ne']
    rw [FlagStock.Incoming.column, hCoeff]
    simp [hz]
  have hKet (i : _) : V (ket i) ∈ K := by
    let v := V (ket i)
    have hmem : v - K.starProjection v ∈ J := J.sub_mem (hVin _) (hKJ (K.starProjection_apply_mem _))
    have horth : v - K.starProjection v ∈ Jᗮ := by
      apply orthogonal_closed_columns
      rintro _ ⟨n, z, rfl⟩
      by_cases hn : labels n
      · exact K.inner_right_of_mem_orthogonal
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, z, hn, rfl⟩))
          (K.sub_starProjection_mem_orthogonal _)
      · have hz : W.flagIncoming.column n z ∈ Kᗮ := by
          apply orthogonal_closed_columns
          rintro _ ⟨m, u, hm, rfl⟩
          apply W.R.orthogonal
          intro he
          have hmn : m = n := congrArg Prod.fst he
          exact hn (hmn ▸ hm)
        rw [inner_sub_right, hLetter i z hn, K.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) hz, sub_zero]
    have hz := J.inner_right_of_mem_orthogonal hmem horth
    have he := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hz)
    change v ∈ K
    rw [he]
    exact K.starProjection_apply_mem v
  have hKV : (stationWritingBank W).starProjection.comp V.toContinuousLinearMap = V.toContinuousLinearMap := by
    apply onTotal (ket_total _)
    intro i
    exact (stationWritingBank W).starProjection_eq_self_iff.mpr (hKB (hKet i))
  rw [hV]
  apply ContinuousLinearMap.ext
  intro v
  change V.toContinuousLinearMap.adjoint (((stationWritingBank W).starProjection.comp V.toContinuousLinearMap) v) = v
  rw [hKV]
  exact adjointIso V v

theorem stationWritingSpace (W : Writer w S P A E θ L C)
    (hIdle : finrank ℂ W.flagIncoming.idle.E = 1) {bits : ℝ}
    (hBits : log2 (stationWriterCard k C) ≤ bits) : writingSpace W bits := by
  have : Finite {n : k.Ports → ℕ // StationOccupation (stationWriterGroups k) (stationWriterCaps k C) n} :=
    stationOccupation_finite _ _ (stationWriterGroups_cover k)
  let : FiniteDimensional ℂ W.flagIncoming.idle.E := FiniteDimensional.of_finrank_eq_succ hIdle
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank ℂ W.flagIncoming.idle.E by omega)
  obtain ⟨n, hn, hcard, V, hV⟩ := stationSpan_isometry
    (stationOccupationGenerator W.flagStock z) (stationWritingBank W)
    (stationOccupation_span W.flagStock _ _ hIdle hz) (stationOccupationGenerator_nonzero W.flagStock hz)
  refine ⟨n, (stationSpace_log_mono hn hcard).trans hBits, hn, V, ?_⟩
  rw [hV]
  have hPorts := stationWriterPorts_support W
  let Q := W.lab.split.right.pull (stationWritingBank W).starProjection
  have hStart : W.start Q = 1 := by
    simpa only [W.lab.split.left.total, one_mul, readOne, hPorts, one_smul] using
      W.initial.2.2 (1 : Op x.H) (stationWritingBank W).starProjection
  refine ⟨hPorts, fun t ht => ?_, fun t _ => ?_⟩
  · change W.start (pullOp (W.U t) Q) = 1
    rw [stationWritingBank_prefix W ht, hStart]
  · change W.start (pullOp (W.U (3*L*W.σ)) (pullOp (W.lab.free (L*(t-3*W.σ))) Q)) = 1
    rw [stationWritingBank_free W, stationWritingBank_prefix W ⟨W.actual.1, le_rfl⟩, hStart]

end QG.Scalar.Measurements.Stations
