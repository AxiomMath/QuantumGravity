import QG.Scalar.Measurements.Survey.Apparatus.NativeNetworkAssembly

/-! Uniform bounded readings of the complete retained pilot. -/

noncomputable section

open Filter
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotWholeLimit
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition QG.Canonical QG.Canonical.Stations QG.Cutoffs
open QG.Scalar.Laboratory.NativePilotBranches (outcome)

private theorem diagonal_difference {H : Hilbert} (B : Op H) (u v : H.E)
    (hB : ‖B‖ ≤ 1) :
    ‖⟪u, B u⟫_ℂ - ⟪v, B v⟫_ℂ‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hb (w : H.E) : ‖B w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using B.le_of_opNorm_le hB w
  calc
    _ = ‖⟪u - v, B u⟫_ℂ + ⟪v, B (u - v)⟫_ℂ‖ := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring_nf
    _ ≤ ‖u - v‖ * ‖B u‖ + ‖v‖ * ‖B (u - v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖u - v‖ * ‖u‖ + ‖v‖ * ‖u - v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hb (u - v)) (norm_nonneg _))
    _ = _ := by ring

private theorem mul_diff_bound {H : Hilbert} {A A₀ : Op H}
    (hA : ‖A‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1) (v : H.E) :
    (‖A v‖ + ‖A₀ v‖) * ‖A v - A₀ v‖ ≤ 4 * ‖v‖ ^ 2 := by
  have h := add_le_add (A.le_of_opNorm_le hA v) (A₀.le_of_opNorm_le hA₀ v)
  refine ((mul_le_mul h ((norm_sub_le _ _).trans h) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

private def branchError {H : Hilbert} (ρ : State H) (A A₀ : Op H) : ℝ :=
  ∑' n, (‖A (ρ.vec n)‖ + ‖A₀ (ρ.vec n)‖) * ‖A (ρ.vec n) - A₀ (ρ.vec n)‖

private theorem branch_read_error {H : Hilbert} (ρ : State H) {A A₀ B : Op H}
    (hA : ‖A‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖ρ.read (oneKraus A B) - ρ.read (oneKraus A₀ B)‖ ≤ branchError ρ A A₀ := by
  have hs : Summable fun n =>
      (‖A (ρ.vec n)‖ + ‖A₀ (ρ.vec n)‖) * ‖A (ρ.vec n) - A₀ (ρ.vec n)‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => mul_diff_bound hA hA₀ (ρ.vec n))
      (ρ.trace_one.summable.mul_left 4)
  exact ((sandwichSum ρ A B).sub (sandwichSum ρ A₀ B)).norm_le_of_bounded hs.hasSum
    fun n => diagonal_difference B (A (ρ.vec n)) (A₀ (ρ.vec n)) hB

private theorem branch_error_tendsto {H : Hilbert} {ι : Type} {l : Filter ι}
    (ρ : State H) {A : ι → Op H} {A₀ : Op H}
    (hA : ∀ j, ‖A j‖ ≤ 1) (hA₀ : ‖A₀‖ ≤ 1)
    (strong : ∀ v, Tendsto (fun j => A j v) l (𝓝 (A₀ v))) :
    Tendsto (fun j => branchError ρ (A j) A₀) l (𝓝 0) := by
  let f (j : ι) (n : ℕ) :=
    (‖A j (ρ.vec n)‖ + ‖A₀ (ρ.vec n)‖) * ‖A j (ρ.vec n) - A₀ (ρ.vec n)‖
  have hpoint (n : ℕ) : Tendsto (fun j => f j n) l (𝓝 0) := by
    have h := ((strong (ρ.vec n)).norm.add (tendsto_const_nhds (x := ‖A₀ (ρ.vec n)‖))).mul
      (((strong (ρ.vec n)).sub (tendsto_const_nhds (x := A₀ (ρ.vec n)))).norm)
    simpa only [f, sub_self, norm_zero, mul_zero] using h
  have hdom : ∀ᶠ j in l, ∀ n, ‖f j n‖ ≤ 4 * ‖ρ.vec n‖ ^ 2 :=
    Eventually.of_forall fun j n => by
      rw [Real.norm_of_nonneg (show 0 ≤ f j n by dsimp [f]; positivity)]
      exact mul_diff_bound (hA j) hA₀ (ρ.vec n)
  simpa only [branchError, f, tsum_zero] using tendsto_tsum_of_dominated_convergence
    (ρ.trace_one.summable.mul_left 4) hpoint hdom

private theorem contract_of_mass {H : Hilbert} {α : Type} [Fintype α] {A : α → Op H}
    (mass : ∀ v, ∑ j, ‖A j v‖ ^ 2 = ‖v‖ ^ 2) (j : α) : ‖A j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← mass v]
  apply Finset.single_le_sum (f := fun a => ‖A a v‖ ^ 2) (fun a _ => sq_nonneg _)
  exact Finset.mem_univ j

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

private theorem actual_mass (hT : T.total) (v : x.H.E) :
    ∑ r : ↥T.records, ‖T.outcome r.val v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hh := congrArg (fun Q : Op x.H => ⟪v, Q v⟫_ℂ) hT
  simp only [sum_apply, inner_sum, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at hh
  exact (Finset.sum_attach T.records (fun r => ‖T.outcome r v‖ ^ 2)).trans (by
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hh)

/-- Strong convergence of the exact normalized retained branches gives
one rectangle for all bounded record-dependent observations of the
whole pilot, with the probability of every record still attached. -/
theorem wholeLimit_of_outcomes (fit : FullFit x.Q.cutoff x.C x.Q.embed) (hT : T.total)
    {I : Fin 6 → PilotAdmission.StageInstrument x} {F : NativePilot.Flights T}
    {J : NativePilot.Instruments x} (hI : PilotAdmission.InstrumentLaw T I)
    (hJ : NativePilot.InstrumentLaw T F J)
    {entrance : State x.H} {base : ℝ} (hPrice : PilotPrice T entrance base) :
    NativePilot.WholeLimit T J I := by
  intro ρ ε hε bg bs
  let Λ := LevelSetting bg bs x.Q.cutoff.series.threshold
  let ℓ : Filter Λ := (levelGrid bg bs x.Q.cutoff.series.threshold).tail
  have hc (κ : Native.Index x) (r : ↥T.records) : ‖outcome F κ r‖ ≤ 1 :=
    contract_of_mass (QG.Scalar.Laboratory.NativePilotTree.outcome_normalized hJ κ) r
  have hc₀ (r : ↥T.records) : ‖T.outcome r.val‖ ≤ 1 := contract_of_mass (actual_mass hT) r
  have hv (r : ↥T.records) (v : x.H.E) : Tendsto
      (fun i : Λ => outcome F ⟨bg, bs, i⟩ r v) ℓ (𝓝 (T.outcome r.val v)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨g, s, hs⟩ := QG.Scalar.Laboratory.NativePilotStrong.outcome_strong fit hPrice hJ r v hδ bg bs
    refine (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mpr ⟨max g s, ?_⟩
    intro i hg hi
    rw [dist_eq_norm]
    exact hs i ((le_max_left _ _).trans hg) ((le_max_right _ _).trans hi)
  have hSum : Tendsto (fun i : Λ => ∑ r : ↥T.records,
      branchError ρ (outcome F ⟨bg, bs, i⟩ r) (T.outcome r.val)) ℓ (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (s := Finset.univ)
      (fun r _ => branch_error_tendsto ρ (fun i : Λ => hc ⟨bg, bs, i⟩ r) (hc₀ r) (hv r))
  obtain ⟨k, hk⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp
    (hSum.eventually (gt_mem_nhds hε))
  refine ⟨k, k, fun i hg hs B hB => ?_⟩
  rw [NativePilot.actualRead T hI, NativePilot.read, NativePilot.read, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  refine (Finset.sum_le_sum fun r _ => ?_).trans_lt (hk i hg hs)
  rw [QG.Scalar.Laboratory.NativePilotBranches.completePull_eq_oneKraus hJ ⟨bg, bs, i⟩ r]
  exact branch_read_error ρ (hc ⟨bg, bs, i⟩ r) (hc₀ r) (hB r)

end QG.Scalar.Laboratory.NativePilotWholeLimit
