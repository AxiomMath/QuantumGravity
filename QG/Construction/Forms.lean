import QG.ScalarModel.WordFit

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Construction
open QG.ScalarModel

private theorem displacementColumnValue {H : Hilbert} {hbar : ℝ} {n : ℕ}
    {D : Dynamics H hbar} {p : Params n} {j : Fin n} {v : H.E}
    (h : ColumnAt D [(j, .displacement)] p [] 0 v) :
    v = D.displaced (p j).1 := by
  simp only [ColumnAt, List.map_cons, List.map_nil, insertOp, Pi.zero_apply, zero_smul,
    add_zero, QG.Targets.Evaluates] at h
  obtain ⟨x, hx, hv⟩ := h
  change D.S.act (.disp (p j).1) (x : H.E) = v at hv
  rw [← hx] at hv
  exact hv.symm

private def formValue {H : Hilbert} {hbar : ℝ} (D : Dynamics H hbar) {z w : Label}
    (hz : D.displaced z ∈ D.energy.root.domain)
    (hw : D.displaced w ∈ D.energy.root.domain) : ℂ :=
  ⟪D.energy.root ⟨D.displaced z, hz⟩, D.energy.root ⟨D.displaced w, hw⟩⟫_ℂ

private theorem formValue_iff {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {z w : Label}
    (hz : D.displaced z ∈ D.energy.root.domain)
    (hw : D.displaced w ∈ D.energy.root.domain) {b : ℂ} :
    D.energy.form (D.displaced z) (D.displaced w) b ↔ formValue D hz hw = b := by
  constructor
  · rintro ⟨u, v, ⟨hu, rfl⟩, ⟨hv, rfl⟩, hb⟩
    exact hb
  · intro hb
    exact ⟨_, _, ⟨hz, rfl⟩, ⟨hw, rfl⟩, hb⟩

theorem formLimitsOfUniformColumns {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {U : ∀ i, Unitary (A.H i) C.H}
    (h : UniformColumns A.grid.tail (fun i => (A.osc i).dyn) C.D U) : FormLimits A C := by
  intro z w
  let f (i : A.grid.Index) :=
    formValue (A.osc i).dyn ((A.osc i).formVectors z) ((A.osc i).formVectors w)
  let b := formValue C.D (C.core.1 z) (C.core.1 w)
  refine ⟨f, b, fun i => (formValue_iff ((A.osc i).formVectors z)
    ((A.osc i).formVectors w)).mpr rfl, (formValue_iff (C.core.1 z) (C.core.1 w)).mpr rfl, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let p : Params 2 := fun j => (if j = 0 then z else w, 0, ⟨0, by simp⟩)
  let k : Params 2 × (Fin 2 → ℝ) := (p, 0)
  filter_upwards [h 2 [(0, .displacement)] [(1, .displacement)] [] [] {k}
    isCompact_singleton ε hε] with i hi
  obtain ⟨u, v, x, y, bi, bc, hu, hv, hx, hy, _, _, hArray, hContinuum, hClose⟩ :=
    hi k (Set.mem_singleton k)
  have huValue : u = (A.osc i).dyn.displaced z := by
    simpa [k, p] using displacementColumnValue hu
  have hvValue : v = (A.osc i).dyn.displaced w := by
    simpa [k, p] using displacementColumnValue hv
  have hxValue : x = C.D.displaced z := by
    simpa [k, p] using displacementColumnValue hx
  have hyValue : y = C.D.displaced w := by
    simpa [k, p] using displacementColumnValue hy
  rw [huValue, hvValue] at hArray
  rw [hxValue, hyValue] at hContinuum
  have hbi : f i = bi := (formValue_iff ((A.osc i).formVectors z)
    ((A.osc i).formVectors w)).mp hArray
  have hbc : b = bc := (formValue_iff (C.core.1 z) (C.core.1 w)).mp hContinuum
  rwa [dist_eq_norm, hbi, hbc]

end QG.Construction
