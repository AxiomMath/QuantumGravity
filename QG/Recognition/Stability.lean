import QG.Recognition.StateStability

/-! Changing the inclusion by isometries converging strongly to identity
preserves every comparison, also uniformly on compact time sets. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {ι : Type} {l : Filter ι} {V : ι → Iso H H}

theorem isoMoving (hv : ∀ x, Tendsto (fun i => V i x) l (𝓝 x)) {u : ι → H.E} {x : H.E}
    (hu : Tendsto u l (𝓝 x)) : Tendsto (fun i => V i (u i)) l (𝓝 x) :=
  movingInput (B := (1 : Op H)) (fun i => (V i).norm_toContinuousLinearMap_le) hv hu

theorem isoAdjointLimit (hv : ∀ x, Tendsto (fun i => V i x) l (𝓝 x)) (x : H.E) :
    Tendsto (fun i => (V i).toContinuousLinearMap.adjoint x) l (𝓝 x) := by
  have hb (i : ι) : ‖(V i).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (V i).norm_toContinuousLinearMap_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun i => ‖x - V i x‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x)).sub (hv x)).norm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hl
  have he := (ContinuousLinearMap.opNorm_le_iff zero_le_one).mp (hb i) (x - V i x)
  rwa [map_sub, adjointIso, one_mul] at he

variable {n : ℕ} {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar} {J : Identifications A C}
    {U : A.grid.Index → Iso C.H C.H}
    (hu : ∀ x, Tendsto (fun i => U i x) A.grid.tail (𝓝 x))

include hu

theorem postWord (h : Products A C J) (w : List (BoundedLetter n))
    {T : Set (Fin n → ℝ)} (ht : IsCompact T) (x : C.H.E) :
    TendstoUniformlyOn (fun i t => wordError A C (postIso U J) w i t x)
      (fun _ => 0) A.grid.tail T := by
  apply compactUniform ht continuousOn_const
  intro t hm
  let I := A.grid.Index × (Fin n → ℝ)
  let l := A.grid.tail ×ˢ 𝓝[T] t
  let F := fun a : I => includeOp (J a.1) (boundedWord (A.osc a.1).dyn w a.2)
  obtain ⟨M, _, hb⟩ := wordBound hbar w
  have hf (a : I) : ‖F a‖ ≤ M := (includeBound _ _).trans (hb _ _ _)
  have hs (v : C.H.E) : Tendsto (fun a : I => boundedWord C.D w a.2 v) l (𝓝 (boundedWord C.D w t v)) :=
    ((wordContinuous C w v).continuousWithinAt (s := T) (x := t)).tendsto.comp tendsto_snd
  have hl (v : C.H.E) : Tendsto (fun a => F a v) l (𝓝 (boundedWord C.D w t v)) := by
    have he := moving ((h n w T ht).1 v) continuousOn_const hm
    simpa only [F, wordError, sub_apply, sub_add_cancel, zero_add] using he.add (hs v)
  have hv (v : C.H.E) : Tendsto (fun a : I => U a.1 v) l (𝓝 v) := (hu v).comp tendsto_fst
  have hw := isoMoving hv (movingInput hf hl (isoAdjointLimit hv x))
  have he := hw.sub (hs x)
  rw [sub_self] at he
  apply he.congr
  intro a
  rw [wordError, postIso, sub_apply, includeTwice]
  rfl

theorem stableProducts (h : Products A C J) : Products A C (postIso U J) := by
  intro n w T ht
  have hl := postWord hu h w ht
  refine ⟨hl, ?_⟩
  intro R _ v ε hε
  obtain ⟨M, _, hb⟩ := wordBound hbar w
  apply idleStrong ht (M := M + M) _ hl v hε
  exact fun i t => norm_sub_le_of_le ((includeBound _ _).trans (hb _ (A.osc i).dyn t)) (hb _ C.D t)

theorem stableLimit (h : IsLimit A C J) : IsLimit A C (postIso U J) :=
  ⟨isoMoving hu h.grounds, stableProducts hu h.products, h.forms,
    stableStates hu (stableProducts hu h.products) h.states⟩

end QG.Recognition
