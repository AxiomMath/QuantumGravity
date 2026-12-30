import QG.Canonical.BlackHoles.ClockRun

/-! Admission and nominal-width witnesses for a supplied collapse system. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.BH (Barrier CompactShapes)

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x}
variable {f : Factors x} {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

theorem onceAdmitted_of_system : QG.Canonical.onceAdmitted B :=
  B.allFits

/-- A single normalized smooth profile satisfies the uniform support and derivative bounds. -/
theorem compactShapes_singleton (P : QG.ScalarModel.BH.Shape) : CompactShapes {P} := by
  have hcompact : HasCompactSupport P.P :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (P.support.trans Ioo_subset_Icc_self)
  have hinset : ∃ a > (0 : ℝ), tsupport P.P ⊆ Icc a (1 - a) := by
    by_cases hs : (tsupport P.P).Nonempty
    · obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn hs continuous_id.continuousOn
      obtain ⟨v, hv, hmax⟩ := hcompact.exists_isMaxOn hs continuous_id.continuousOn
      let a := min u (1 - v)
      have ha : 0 < a := lt_min (P.support hu).1 (sub_pos.mpr (P.support hv).2)
      refine ⟨a, ha, fun t ht => ⟨(min_le_left _ _).trans (hmin ht), ?_⟩⟩
      have htv : t ≤ v := hmax ht
      linarith [min_le_right u (1 - v)]
    · exact ⟨1 / 4, by norm_num, fun t ht => (hs ⟨t, ht⟩).elim⟩
  obtain ⟨a, ha, hs⟩ := hinset
  have hderiv (j : ℕ) : HasCompactSupport (iteratedDeriv j P.P) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hcompact
    | succ j hj =>
      rw [iteratedDeriv_succ]
      exact hj.deriv
  refine ⟨a, ha, ?_, ?_⟩
  · intro T hT
    exact (mem_singleton_iff.mp hT) ▸ hs
  · intro j
    obtain ⟨L, hL⟩ := (hderiv j).exists_bound_of_continuous (P.smooth j).continuous_iteratedDeriv'
    refine ⟨L, ?_⟩
    intro T hT t
    rw [mem_singleton_iff.mp hT, ← Real.norm_eq_abs]
    exact hL t

theorem bare_norm_one (w : Field x) {P : QG.ScalarModel.BH.Shape} {δ C : ℝ}
    (a : QG.Canonical.BH.Reference P δ J C) (R A : ℝ) :
    ‖QG.Canonical.BH.bare a w R A‖ = 1 := by
  have h := congrArg Complex.re x.D.S.normalized
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
  change ‖x.o‖ ^ 2 = 1 at h
  unfold QG.Canonical.BH.bare QG.Canonical.BH.load
  rw [LinearIsometryEquiv.norm_map]
  nlinarith [norm_nonneg x.o]

/-- For each width in a common interval, the singleton atlas supplies a reference
whose loads are conserved and have unit norm at every strictly positive scale. -/
theorem load_family_of_system (B : QG.Canonical.BH.System w f J F) (P : QG.ScalarModel.BH.Shape) :
    ∃ C > (0 : ℝ), ∃ d > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) d,
      ∃ a : QG.Canonical.BH.Reference P δ J C, ∀ A > (4 : ℝ), ∀ R > (0 : ℝ),
        QG.Canonical.BH.conserved a w R A ∧ ‖QG.Canonical.BH.bare a w R A‖ = 1 := by
  obtain ⟨atlas, hfit⟩ := B.allFits {P} (compactShapes_singleton P)
  refine ⟨atlas.C, atlas.small.1, atlas.d, atlas.small.2.1, ?_⟩
  intro δ hδ
  let a := atlas.ref δ hδ P (mem_singleton P)
  refine ⟨a, ?_⟩
  intro A hA R hR
  have hK : ({A} : Set ℝ) ⊆ Ioi 4 := by
    intro T hT
    rw [mem_singleton_iff.mp hT]
    exact hA
  have htrap := (hfit.2 δ hδ).1
  exact ⟨(htrap {A} isCompact_singleton hK).1 ⟨P, mem_singleton P⟩ A (mem_singleton A) R hR,
    bare_norm_one w a R A⟩

theorem widths_of_system : QG.Canonical.widths B := by
  refine ⟨fun q => (q.val : ℝ) * c.length, fun _ => rfl, ?_⟩
  intro q i
  have hq : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.1
  have hlength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  obtain ⟨C, hC, d, hd, hfit⟩ := load_family_of_system B (B.pair.P i)
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) ((q.val : ℝ) / d))] with R hR
  have hR₀ := (le_max_left _ _).trans_lt hR
  have hR₁ := (le_max_right _ _).trans_lt hR
  let δ := (q.val : ℝ) * c.length / (c.length * R)
  have hδ_eq : δ = (q.val : ℝ) / R := by
    unfold δ
    field_simp [hlength.ne', hR₀.ne']
  have hδ : δ ∈ Ioo 0 d := by
    rw [hδ_eq]
    exact ⟨div_pos hq hR₀, (div_lt_iff₀ hR₀).2 (by
      simpa only [mul_comm] using (div_lt_iff₀ hd).1 hR₁)⟩
  obtain ⟨a, ha⟩ := hfit δ hδ
  exact ⟨5, by norm_num, C, hC, a, ha 5 (by norm_num) R hR₀⟩

end QG.Scalar.Barriers
