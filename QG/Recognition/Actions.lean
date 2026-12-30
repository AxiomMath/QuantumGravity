import QG.Recognition.Columns
import QG.Recognition.Total

/-! Strong comparison of the actual operators, with all time parameters free. -/

noncomputable section
open Filter Finsupp TopologicalSpace
open scoped InnerProductSpace Topology
namespace QG.Recognition
open ScalarModel

theorem strongOnTotal {ι X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {l : Filter ι} {v : X → V} (hv : Total v)
    (A : ι → (V ≃ₗᵢ[ℂ] V)) (B : V ≃ₗᵢ[ℂ] V)
    (hc : ∀ w, Tendsto (fun i => A i (v w)) l (𝓝 (B (v w)))) (x : V) :
    Tendsto (fun i => A i x) l (𝓝 (B x)) := by
  have hs (f : X →₀ ℂ) :
      Tendsto (fun i => A i (linearCombination ℂ v f)) l (𝓝 (B (linearCombination ℂ v f))) := by
    simp only [linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ => (hc j).const_smul (f j)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hv x (ε / 3) (by positivity)
  let y := linearCombination ℂ v f
  filter_upwards [Metric.tendsto_nhds.mp (hs f) (ε / 3) (by positivity)] with i hi
  apply lt_of_le_of_lt (dist_triangle4 _ (A i y) (B y) _)
  rw [(A i).isometry.dist_eq, B.isometry.dist_eq, dist_comm y]
  unfold y
  linarith

variable {Z : Type} [AddCommGroup Z] [TopologicalSpace Z] {hbar : ℝ}
    {A : WordNet Z hbar} {H K : Hilbert} {S : System Z H.E hbar}
    {J : ∀ i, Unitary (A.H i) H}

def conjugate (J : Unitary K H) (V : Unitary K K) : Unitary H H := (J.symm.trans V).trans J

theorem conjugate_apply (J : Unitary K H) (V : Unitary K K) (v : K.E) :
    conjugate J V (J v) = J (V v) := by
  simp only [conjugate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

def slotValue {d n : ℕ} (z : Fin d → Z) (t : Fin n → ℝ) : Slot Z d n → Letter Z
  | .fixed b => b
  | .disp j => .disp (z j)
  | .wait j => .wait (t j)

omit [TopologicalSpace Z] in
theorem strongLetter (hc : ColumnLimits A S J) (hs : Total S.column)
    (htime : ∀ v, Continuous fun t => S.act (.wait t) v)
    {d n : ℕ} (b : Slot Z d n) (z : Fin d → Z)
    {T : Set (Fin n → ℝ)} (hT : IsCompact T) (x : H.E) :
    TendstoUniformlyOn
      (fun i t => conjugate (J i) ((A.S i).act (slotValue z t b)) x)
      (fun t => S.act (slotValue z t b) x) A.grid.tail T := by
  have cont (y : H.E) : Continuous fun t => S.act (slotValue z t b) y := by
    cases b with
    | fixed a | disp a => simp only [slotValue]; exact continuous_const
    | wait j => exact (htime y).comp (show Continuous (fun t : Fin n → ℝ => t j) by fun_prop)
  apply compactUniform hT (cont x).continuousOn
  intro t ht
  let V := fun a : A.grid.Index × (Fin n → ℝ) =>
    conjugate (J a.1) ((A.S a.1).act (slotValue z a.2 b))
  apply strongOnTotal hs V (S.act (slotValue z t b)) _ x
  intro w
  have pref (i : A.grid.Index) (s : Fin n → ℝ) :
      J i ((A.S i).column (fill (b :: w.map Slot.fixed) z s)) =
        V (i, s) (J i ((A.S i).column w)) := by
    unfold V
    rw [conjugate_apply]
    cases b <;> simp [fill, slotValue, System.column, Function.comp_def]
  have lim (s : Fin n → ℝ) : S.column (fill (b :: w.map Slot.fixed) z s) =
      S.act (slotValue z s b) (S.column w) := by
    cases b <;> simp [fill, slotValue, System.column, Function.comp_def]
  have hh := hc (b :: w.map Slot.fixed) z T hT
  simp_rw [pref, lim] at hh
  apply (moving hh (cont _).continuousOn ht).congr_dist
  have hd := tendsto_iff_dist_tendsto_zero.mp
    ((columnAt hc w).comp (tendsto_fst (g := 𝓝[T] t)))
  simpa only [show ∀ a, dist (V a (J a.1 ((A.S a.1).column w))) (V a (S.column w)) =
      dist (J a.1 ((A.S a.1).column w)) (S.column w) from fun a => (V a).isometry.dist_eq _ _,
    Function.comp_apply] using hd

omit [TopologicalSpace Z] in
theorem strongFixed (hc : ColumnLimits A S J) (hs : Total S.column)
    (htime : ∀ v, Continuous fun t => S.act (.wait t) v) (b : Letter Z) (x : H.E) :
    Tendsto (fun i => conjugate (J i) ((A.S i).act b) x) A.grid.tail (𝓝 (S.act b x)) :=
  (strongLetter hc hs htime (Slot.fixed b) (0 : Fin 0 → Z) isCompact_singleton x).tendsto_at
    (Set.mem_singleton (0 : Fin 0 → ℝ))

omit [TopologicalSpace Z] in
/-- The adjoint of each unitary letter acts by the opposite letter. -/
theorem inverseLetter (S : System Z H.E hbar) (b : Letter Z) :
    (S.act b).symm = S.act (-b) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (S.act b).injective
  rw [LinearIsometryEquiv.apply_symm_apply, S.cancel]

end QG.Recognition
