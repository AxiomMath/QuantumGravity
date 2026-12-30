import QG.ScalarModel.Fock

/-! One admissible selection for countably many label tests and compact vector sets. -/

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Choose the centre before the label index and compact vector test. -/
theorem flight_select {H : Hilbert} {α : Type} (K : ℕ → Set Amp)
    (P : ℝ → α → Amp → Prop) (E : ℝ → α → Amp → Amp → H.E → ℝ)
    (h₀ : ∀ l s, P l s 0)
    (hLip : ∀ l > (0:ℝ), ∀ s a, P l s a → ∀ m f, f ∈ K m →
      ∀ v u, E l s a f v ≤ E l s a f u + 2 * ‖v-u‖)
    (h : ∀ (l : ℕ → ℝ) (s : ℕ → α), Tendsto l atTop atTop → (∀ n, 0 < l n) →
      ∃ (σ : ℕ → ℕ) (a : ℕ → Amp), StrictMono σ ∧ (∀ n, P (l (σ n)) (s (σ n)) (a n)) ∧
        ∀ m (v : H.E), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
          ∀ f ∈ K m, E (l (σ n)) (s (σ n)) (a n) f v ≤ ε) :
    ∃ a : ℝ → α → Amp, (∀ l s, P l s (a l s)) ∧
      ∀ m (V : Set H.E), IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
        ∀ s f, f ∈ K m → ∀ v ∈ V, E l s (a l s) f v ≤ ε := by
  classical
  let d := denseSeq H.E
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  let passes (n : ℕ) (l : ℝ) (s : α) (a : Amp) :=
    P l s a ∧ ∀ m i : Fin n, ∀ f ∈ K m, E l s a f (d i) ≤ δ n
  let ready (n : ℕ) (l : ℝ) := ∀ s, ∃ a, passes n l s a
  have hReady (n : ℕ) : ∀ᶠ l in atTop, ready n l := by
    by_contra hBad
    have hChoose (j : ℕ) : ∃ (l : ℝ) (s : α),
        max 1 (j : ℝ) ≤ l ∧ ¬ ∃ a, passes n l s a := by
      obtain ⟨l, hl, hBad⟩ := frequently_atTop.mp (not_eventually.mp hBad) (max 1 (j : ℝ))
      obtain ⟨s, hs⟩ := not_forall.mp hBad
      exact ⟨l, s, hl, hs⟩
    choose l s hl hFail using hChoose
    have hlTop : Tendsto l atTop atTop :=
      tendsto_atTop_mono (fun j => (le_max_right _ _).trans (hl j)) tendsto_natCast_atTop_atTop
    have hlPos (j : ℕ) : 0 < l j :=
      zero_lt_one.trans_le ((le_max_left _ _).trans (hl j))
    obtain ⟨σ, a, _, hP, hTests⟩ := h l s hlTop hlPos
    have hFinite : ∀ᶠ j in atTop,
        ∀ m i : Fin n, ∀ f ∈ K m, E (l (σ j)) (s (σ j)) (a j) f (d i) ≤ δ n :=
      eventually_all.mpr fun m => eventually_all.mpr fun i =>
        hTests m (d i) (δ n) (hδ n)
    obtain ⟨j, hj⟩ := hFinite.exists
    exact hFail (σ j) ⟨a j, hP j, hj⟩
  have hZero (l : ℝ) : ready 0 l := by
    intro s
    refine ⟨0, h₀ l s, fun m => Fin.elim0 m⟩
  let stage (l : ℝ) := Nat.findGreatest (fun n => ready n l) ⌊l⌋₊
  have hStage (l : ℝ) : ready (stage l) l :=
    Nat.findGreatest_spec (P := fun n => ready n l) (Nat.zero_le ⌊l⌋₊) (hZero l)
  have hStageTop (n : ℕ) : ∀ᶠ l in atTop, n ≤ stage l := by
    filter_upwards [hReady n, eventually_ge_atTop (n : ℝ)] with l hReady hl
    have hl₀ : 0 ≤ l := (Nat.cast_nonneg n).trans hl
    exact Nat.le_findGreatest ((Nat.le_floor_iff hl₀).mpr hl) hReady
  choose a ha using hStage
  have hDenseTest (m i : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ l in atTop,
      ∀ s f, f ∈ K m → E l s (a l s) f (d i) ≤ ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [hStageTop (max n (max (m + 1) (i + 1)))] with l hl
    have hmn : m < stage l :=
      ((le_max_left (m + 1) (i + 1)).trans ((le_max_right _ _).trans hl))
    have hin : i < stage l :=
      ((le_max_right (m + 1) (i + 1)).trans ((le_max_right _ _).trans hl))
    have hrate : δ (stage l) ≤ δ n := by
      have hle := (le_max_left _ _).trans hl
      dsimp [δ]
      gcongr
    intro s f hf
    exact ((ha l s).2 ⟨m, hmn⟩ ⟨i, hin⟩ f hf).trans (hrate.trans hn.le)
  refine ⟨a, fun l s => (ha l s).1, ?_⟩
  intro m V hV ε hε
  have hRadius : 0 < ε / 4 := by positivity
  let U (i : ℕ) := Metric.ball (d i) (ε / 4)
  have hCover : V ⊆ ⋃ i, U i := by
    intro v _
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
      Metric.mem_closure_iff.mp (denseRange_denseSeq H.E v) _ hRadius
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨F, hF⟩ := hV.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hCover
  have hTest := (eventually_all_finset F).mpr fun i _ => hDenseTest m i (ε / 2) (half_pos hε)
  filter_upwards [hTest, eventually_gt_atTop (0 : ℝ)] with l hTest hl
  intro s f hf v hv
  obtain ⟨i, hi, hvClose⟩ := mem_iUnion₂.mp (hF hv)
  have hNorm : ‖v - d i‖ < ε / 4 := by
    simpa only [U, Metric.mem_ball, dist_eq_norm] using hvClose
  have hBound := hLip l hl s (a l s) (ha l s).1 m f hf v (d i)
  have hError := hTest i hi s f hf
  linarith

end QG.Scalar.Fields
