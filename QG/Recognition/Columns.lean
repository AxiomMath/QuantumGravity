import QG.Recognition.Selection
import QG.Recognition.Uniform

/-! Extension from one chosen word list to arbitrary compact sets of wait times. -/

noncomputable section
open Filter TopologicalSpace
open scoped InnerProductSpace Topology
namespace QG.Recognition
open ScalarModel

variable {Z : Type} [AddCommGroup Z] [TopologicalSpace Z] {hbar : ℝ}
    {A : WordNet Z hbar} {H : Hilbert} {S : System Z H.E hbar}
    {d n : ℕ} {T : Set (Fin n → ℝ)} {t : Fin n → ℝ}

theorem movingDistance (h : K1 A (Matrix.gram ℂ S.column))
    (p : List (Slot Z d n)) (z : Fin d → Z) (v : Word Z)
    (hT : IsCompact T) (ht : t ∈ T) :
    Tendsto (fun a : A.grid.Index × (Fin n → ℝ) =>
        dist ((A.S a.1).column (fill p z a.2)) ((A.S a.1).column v))
      (A.grid.tail ×ˢ 𝓝[T] t) (𝓝 (dist (S.column (fill p z t)) (S.column v))) := by
  let q : List (Slot Z d n) := v.map Slot.fixed
  have hc := (h.joint p q).comp
    (show Continuous (fun t : Fin n → ℝ => (z, t)) by fun_prop)
  have hg := moving (h.uniform p q z T hT) hc.continuousOn ht
  simp only [q, fill_fixed, Matrix.gram_apply] at hg
  simp only [columnDistance]
  exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul
    ((Complex.continuous_re.tendsto _).comp hg))).sqrt

variable {J : ∀ i, Unitary (A.H i) H} {u : ℕ → Word Z}

/-- Only one approximating word is needed in a neighbourhood of each time. -/
theorem movingColumn (h : K1 A (Matrix.gram ℂ S.column)) (hu : MatchesList A S J u)
    (p : List (Slot Z d n)) (z : Fin d → Z) (hT : IsCompact T) (ht : t ∈ T) :
    Tendsto (fun a : A.grid.Index × (Fin n → ℝ) => J a.1 ((A.S a.1).column (fill p z a.2)))
      (A.grid.tail ×ˢ 𝓝[T] t) (𝓝 (S.column (fill p z t))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
    Metric.mem_closure_iff.mp (hu.1 (fill p z t)) (ε / 3) (by positivity)
  change dist (S.column (fill p z t)) (S.column (u j)) < ε / 3 at hj
  have hd := movingDistance h p z (u j) hT ht
  have hv := (hu.2 j).comp (tendsto_fst (g := 𝓝[T] t))
  filter_upwards [hd.eventually_lt_const hj, Metric.tendsto_nhds.mp hv (ε / 3) (by positivity)]
    with a ha ha'
  apply lt_of_le_of_lt (dist_triangle4 _ (J a.1 ((A.S a.1).column (u j))) (S.column (u j)) _)
  rw [(J a.1).isometry.dist_eq, dist_comm (S.column (u j))]
  simp only [Function.comp_apply] at ha'
  linarith

def ColumnLimits (A : WordNet Z hbar) (S : System Z H.E hbar) (J : ∀ i, Unitary (A.H i) H) :
    Prop :=
  ∀ {d n : ℕ} (p : List (Slot Z d n)) (z : Fin d → Z) (T : Set (Fin n → ℝ)),
    IsCompact T → TendstoUniformlyOn (fun i t => J i ((A.S i).column (fill p z t)))
      (fun t => S.column (fill p z t)) A.grid.tail T

theorem columnLimits (hd : ∀ v, Continuous fun z => S.act (.disp z) v)
    (htime : ∀ v, Continuous fun t => S.act (.wait t) v)
    (h : K1 A (Matrix.gram ℂ S.column)) (hu : MatchesList A S J u) :
    ColumnLimits A S J := by
  intro d n p z T hT
  have hc := (patternContinuous S hd htime p).comp
    (show Continuous (fun t : Fin n → ℝ => (z, t)) by fun_prop)
  exact compactUniform hT hc.continuousOn fun _ ht => movingColumn h hu p z hT ht

omit [TopologicalSpace Z] in
theorem columnAt (hc : ColumnLimits A S J) (w : Word Z) :
    Tendsto (fun i => J i ((A.S i).column w)) A.grid.tail (𝓝 (S.column w)) := by
  have ht := hc (w.map Slot.fixed) (0 : Fin 0 → Z) {(0 : Fin 0 → ℝ)} isCompact_singleton
  simpa using ht.tendsto_at (Set.mem_singleton (0 : Fin 0 → ℝ))

/-- The existential quantifier precedes every pattern, compact set and error. -/
theorem registeredColumns [SeparableSpace Z] (S : System Z H.E hbar)
    (hd : ∀ v, Continuous fun z => S.act (.disp z) v)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v)
    (h : K1 A (Matrix.gram ℂ S.column)) (hE : ∀ i, ¬FiniteDimensional ℂ (A.H i).E)
    (hH : ¬FiniteDimensional ℂ H.E) :
    ∃ J : ∀ i, Unitary (A.H i) H, ColumnLimits A S J := by
  obtain ⟨J, _, _, hl⟩ := selectWords S hd hu h hE hH
  exact ⟨J, columnLimits hd hu h hl⟩

/-- The physical arrays require no extra label or rank assumptions. -/
def physicalHilbert {B : Arrays hbar} {k : Gram Label} (h : K1 B.net k) : Hilbert :=
  let _ := arraySeparable B
  wordHilbert h

theorem identifiedColumns {B : Arrays hbar} {k : Gram Label} (h : K1 B.net k) :
    ∃ J : ∀ i, Unitary (B.H i) (physicalHilbert h),
      ColumnLimits (H := physicalHilbert h) B.net (reconstruct h) J := by
  have hs := arraySeparable B
  have he : Matrix.gram ℂ (reconstruct h).column = k := Matrix.ext (reconstructedGram h)
  exact registeredColumns (A := B.net) (H := physicalHilbert h) (reconstruct h)
    (fun v => (orbitTest h v).1) (fun v => (orbitTest h v).2) (he.symm ▸ h)
    (fun i => oscillatorInfinite (B.osc i) (B.grid.g_pos i)) (limitInfinite h)

end QG.Recognition
