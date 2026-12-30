import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Canonical.BlackHoles.ClockChart

/-! Exclusion of the entire emitted clock enclosure, including its copied
levels, on a soft fixed-annulus appended sector. -/
noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

private theorem occupied_high {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order}
    {A : QG.Canonical.PolygonView.Chart s μ shape} {n : ℕ} {k : Shell n} {σ : Spins n}
    (h : QG.Canonical.PolygonView.Occupied A c k σ) : ∃ j, 1 < frequency c (k j) := by
  obtain ⟨ttIndex,signIndex,a,ha,hlegs,_,_⟩ := h
  refine ⟨ttIndex 0,?_⟩
  have hr : 1 ≤ r s.1 := one_le_pow₀ (by norm_num)
  have hscale : 1 ≤ (r s.1)^(4/5 : ℝ) := Real.one_le_rpow hr (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh⟩ := A.regular signIndex.isSome a ha
  refine hscale.trans_lt ?_
  have hlength : 0 ≤ c.length := Real.sqrt_nonneg _
  rw [frequency, ← Real.norm_of_nonneg hlength, ← norm_smul,
    (hlegs 0).2]
  exact hh 0

private theorem emission_source_clock_zero (E : QG.Canonical.BH.IdleLaw.Link D L)
    {v : x.H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n v k σ ≠ 0 → ∀ j, frequency c (k j) ≤ 1) (k j : ℕ) :
    D.shifts.source.level k (j,true) v = 0 := by
  let P := D.shifts.source.level k (j,true)
  let A := {u : x.H.E | ∃ s : QG.Canonical.BH.IdleLaw.Live B,
    s.val.1 = j ∧ u ∈ (E.copies s).generators k}
  let I := innerSL ℂ v
  have hA : A ⊆ I.ker := by
    rintro u ⟨s,_,hu⟩
    obtain ⟨g,_,z,g',_,hg⟩ := hu
    change ⟪v,u⟫_ℂ = 0
    apply inner_eq_zero_of_wave_disjoint
    intro n
    filter_upwards [hv n, hg.1 n] with q hq hqu
    intro σ hσ
    by_contra hne
    obtain ⟨i,hi⟩ := occupied_high (hqu σ hne)
    exact hi.not_ge (hq σ hσ i)
  have hspan : closure (Submodule.span ℂ A : Set x.H.E) ⊆ I.ker :=
    closure_minimal (Submodule.span_le.mpr hA) I.isClosed_ker
  have hP : Body.project P := D.shifts.source.projection k (j,true)
  apply projection_annihilates_of_inner hP
  apply hspan
  apply (E.enclosure k j (P v)).mp
  exact DFunLike.congr_fun hP.2 v

/-- The emission map fixes a soft vector orthogonal to the vacancy ranges. -/
theorem emission_fixed_of_vacancy (E : QG.Canonical.BH.IdleLaw.Link D L) {v : x.H.E}
    (hv : ∀ {I : Set ℝ} {V : Vacancy x I} {u}, V.reads u → ⟪v,u⟫_ℂ = 0)
    (hsmall : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1) : f.emission v = v ∧ f.emission.symm v = v := by
  have hfix : f.emission v = v := by
    apply D.shifts.identityOutside
    · rintro k ⟨j,side⟩
      cases side with
      | false =>
        exact projection_annihilates_of_inner (D.shifts.source.projection k (j,false))
          (hv (D.shifts.defectCopy j k v))
      | true => exact emission_source_clock_zero E hsmall k j
    · intro k j
      exact projection_annihilates_of_inner (D.shifts.target.projection k j)
        (hv (D.shifts.targetCopy j k v))
  exact ⟨hfix, f.emission.symm_apply_eq.mpr hfix.symm⟩

/-- The whole emission map fixes the soft tensor enclosure, including
every source and target copy. -/
theorem sharpSpectator_emission_fixed
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ)
    (hsmall : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1) : f.emission v = v ∧ f.emission.symm v = v :=
  emission_fixed_of_vacancy E (inner_eq_zero_of_vacancy (tensor_of_sharpSpectator hv)) hsmall

/-- A hard leg throughout the placed late ranges gives the required
annihilation on a vector with only soft legs in the same coordinates. -/
theorem sharp_late_zero_of_placed_support {v : x.H.E}
    (hv : QG.Canonical.BodyPlacement.Supported x (f.placement (f.binding v))
      (fun _ k _ => ∀ i, frequency c (k i) ≤ 1))
    (hLateSupport : ∀ j ≥ B.clock.s.floor, ∀ u : (B.clock.H j).E,
      QG.Canonical.BodyPlacement.Supported x
        (B.clock.put j ((B.clock.join j).right.pull
          (B.clock.line.X.P {z | 3 * Δ B.clock.s j < |z|}) u))
        (fun _ k _ => ∃ i, 1 < frequency c (k i))) : ∀ j, D.Q j v = 0 := by
  intro j
  have hfull := D.fullLate j v
  by_cases hj : B.clock.s.floor ≤ j
  · apply projection_annihilates_of_inner (D.late j)
    rw [hfull, QG.Canonical.LateRanges.lateBlock, ite_eq_left hj]
    let u := (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v))
    let w := B.clock.put j ((B.clock.join j).right.pull
      (B.clock.line.X.P {z | 3 * Δ B.clock.s j < |z|}) u)
    change ⟪v, f.binding.symm (f.placement.symm w)⟫_ℂ = 0
    have hzero : ⟪f.placement (f.binding v), w⟫_ℂ = 0 := by
      apply inner_eq_zero_of_wave_disjoint
      intro n
      filter_upwards [hv n, hLateSupport j hj u n] with k hk hkw
      intro σ hσ
      by_contra hn
      obtain ⟨i, hi⟩ := hkw σ hn
      exact hi.not_ge (hk σ hσ i)
    calc
      _ = ⟪f.binding v, f.placement.symm w⟫_ℂ := by
        rw [← f.binding.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      _ = ⟪f.placement (f.binding v), w⟫_ℂ := by
        rw [← f.placement.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      _ = 0 := hzero
  · simpa only [QG.Canonical.LateRanges.lateBlock, ite_eq_right hj] using hfull

/-- The four added factors fix a soft vector after the table, vacancies,
and old late heads are excluded. -/
theorem final_factors_fixed_of_table_vacancy (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {v : x.H.E}
    (hP : ∀ side, M.P side v = 0)
    (hv : ∀ {I : Set ℝ} {V : Vacancy x I} {u}, V.reads u → ⟪v,u⟫_ℂ = 0)
    (hsmall : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1)
    (hLate : ∀ j, D.Q j v = 0) :
    f.binding v = v ∧ f.occupied v = v ∧ f.emission v = v ∧ f.clockRotation.symm v = v := by
  have ho := (occupied_fixed_of_table_vacancy D.oldChains (hP true) hv D.late D.apart hLate).1
  refine ⟨(binding_fixed_of_table_vacancy A hP hv).1, ho,
    (emission_fixed_of_vacancy E hv hsmall).1, ?_⟩
  apply f.clockRotation.symm_apply_eq.mpr
  symm
  apply D.rest
  intro j
  refine ⟨hLate j,?_⟩
  let y := (D.I j).adjoint v
  change y = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪(D.I j).adjoint v,y⟫_ℂ = 0
  rw [ContinuousLinearMap.adjoint_inner_left, D.image]
  calc
    _ = ⟪f.occupied v,f.occupied (f.emission (D.second j y))⟫_ℂ := by rw [ho]
    _ = ⟪v,f.emission (D.second j y)⟫_ℂ := f.occupied.inner_map_map _ _
    _ = 0 := hv (D.laterVacancies.output j y)

/-- All four added factors fix the enclosure when the full old late-clock
heads annihilate the vector. -/
theorem sharpSpectator_final_factors_fixed (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ)
    (hsmall : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1)
    (hLate : ∀ j, D.Q j v = 0) :
    f.binding v = v ∧ f.occupied v = v ∧ f.emission v = v ∧ f.clockRotation.symm v = v :=
  final_factors_fixed_of_table_vacancy A E (sharpSpectator_row_annihilation M hδ hv)
    (inner_eq_zero_of_vacancy (tensor_of_sharpSpectator hv)) hsmall hLate

/-- On the soft spectator enclosure, the stopped and final identifications
reduce to the same three original factors once the late heads vanish. -/
theorem sharpSpectator_finalMap_eq_stopped (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ)
    (hsmall : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1)
    (hLate : ∀ j, D.Q j v = 0) :
    f.finalMap v = f.stopped v ∧ f.stopped v = f.particle (f.regular (f.placement v)) := by
  obtain ⟨hb, ho, he, hr⟩ := sharpSpectator_final_factors_fixed A E hδ hv hsmall hLate
  simp only [Factors.finalMap, Factors.stopped, LinearIsometryEquiv.trans_apply,
    he, ho, hr, hb, and_self]

end QG.Scalar.Fields
