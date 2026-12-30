import QG.Spectral.Continuous

/-! Strong limits of spectral projections on events whose boundary is null for the
limiting vector law. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type*} {l : Filter ι} {A : ι → Spectrum H} {B : Spectrum H}

private def finiteLaw (S : Spectrum H) (v : H.E) : FiniteMeasure ℝ := ⟨S.law v, S.finite v⟩

private theorem finiteLawLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v))) (v : H.E) :
    Tendsto (fun i => finiteLaw (A i) v) l (𝓝 (finiteLaw B v)) := by
  apply (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have hb : IsBoundedBorel (f : ℝ → ℂ) :=
    ⟨f.continuous.measurable, ‖f‖, fun x => BoundedContinuousFunction.norm_coe_le_norm f x⟩
  have ht := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ)
    (boundedContinuousLimits h f.continuous hb v)
  simpa only [boundedDiag _ hb, finiteLaw, FiniteMeasure.toMeasure_mk] using ht

private theorem massUniv (S : Spectrum H) (v : H.E) :
    S.law v Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  let := S.finite v
  rw [← lawMass S v, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem le_liminf_law_open (v : H.E)
    (h : Tendsto (fun i => finiteLaw (A i) v) l (𝓝 (finiteLaw B v)))
    {s : Set ℝ} (hs : IsOpen s) : B.law v s ≤ l.liminf (fun i => (A i).law v s) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  let c := ENNReal.ofReal (‖v‖ ^ 2)
  have hm (S : Spectrum H) : S.law v s = c - S.law v sᶜ := by
    let := S.finite v
    simpa only [compl_compl, massUniv, c] using
      (measure_compl (μ := S.law v) hs.measurableSet.compl (measure_ne_top _ _))
  have hcl : l.limsup (fun i => (A i).law v sᶜ) ≤ B.law v sᶜ :=
    FiniteMeasure.limsup_measure_closed_le_of_tendsto h hs.isClosed_compl
  simp_rw [hm]
  have he := antitone_const_tsub.map_limsup_of_continuousAt (F := l)
    (fun i => (A i).law v sᶜ) (ENNReal.continuous_sub_left (a := c) ENNReal.ofReal_ne_top).continuousAt
  change c - l.limsup (fun i => (A i).law v sᶜ) = l.liminf (fun i => c - (A i).law v sᶜ) at he
  rw [← he]
  exact antitone_const_tsub hcl

private theorem eventLawLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v))) {s : Set ℝ} (v : H.E)
    (hb : B.law v (frontier s) = 0) :
    Tendsto (fun i => (A i).law v s) l (𝓝 (B.law v s)) := by
  have hw := finiteLawLimits h v
  exact tendsto_measure_of_le_liminf_measure_of_limsup_measure_le interior_subset subset_closure hb
    (le_liminf_law_open v hw isOpen_interior)
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hw isClosed_closure)

private theorem eventNormLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v))) {s : Set ℝ} (hs : MeasurableSet s) (v : H.E)
    (hb : B.law v (frontier s) = 0) :
    Tendsto (fun i => ‖(A i).P s v‖ ^ 2) l (𝓝 (‖B.P s v‖ ^ 2)) := by
  let := B.finite v
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (B.law v) s)).comp (eventLawLimits h v hb)
  simpa only [Function.comp_def, ← measureReal_def, Spectral.mass _ _ _ hs] using ht

private theorem projectionRealInner (S : Spectrum H) {s : Set ℝ} (hs : MeasurableSet s)
    (v w : H.E) : (⟪w, S.P s v⟫_ℂ).re =
      (‖S.P s (w + v)‖ ^ 2 - ‖S.P s (w - v)‖ ^ 2) / 4 := by
  have hid : S.P s (S.P s v) = S.P s v := by
    have hh := DFunLike.congr_fun (S.inter s s hs hs) v
    simpa only [Set.inter_self, mul_apply_eq_comp] using hh.symm
  have he : ⟪S.P s w, S.P s v⟫_ℂ = ⟪w, S.P s v⟫_ℂ := by
    nth_rw 1 [← (S.symm s hs).adjoint_eq]
    rw [ContinuousLinearMap.adjoint_inner_left, hid]
  rw [map_add, map_sub, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, he]
  ring

/-- Spectral projections converge strongly on every vector whose limiting law gives
zero mass to the frontier of the event. -/
theorem spectralProjectionLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v))) {s : Set ℝ} (hs : MeasurableSet s) (v : H.E)
    (hb : B.law v (frontier s) = 0) :
    Tendsto (fun i => (A i).P s v) l (𝓝 (B.P s v)) := by
  let w := B.P s v
  have hf : MeasurableSet (frontier s) := isClosed_frontier.measurableSet
  have hz := (lawZero B hf v).mp hb
  have hw : B.P (frontier s) w = 0 := by
    change (B.P (frontier s) * B.P s) v = 0
    rw [projectionsCommute B hf hs |>.eq]
    change B.P s (B.P (frontier s) v) = 0
    rw [hz, map_zero]
  have hplus := (lawZero B hf (w + v)).mpr (by rw [map_add, hw, hz, add_zero])
  have hminus := (lawZero B hf (w - v)).mpr (by rw [map_sub, hw, hz, sub_zero])
  have hi : Tendsto (fun i => (⟪w, (A i).P s v⟫_ℂ).re) l (𝓝 (⟪w, w⟫_ℂ).re) := by
    change Tendsto (fun i => (⟪w, (A i).P s v⟫_ℂ).re) l (𝓝 (⟪w, B.P s v⟫_ℂ).re)
    simpa only [projectionRealInner _ hs v w] using
      ((eventNormLimits h hs (w + v) hplus).sub (eventNormLimits h hs (w - v) hminus)).div_const 4
  have hn : Tendsto (fun i => ‖(A i).P s v‖ ^ 2) l (𝓝 (‖w‖ ^ 2)) :=
    eventNormLimits h hs v hb
  have hd (y : H.E) : dist y w = Real.sqrt (‖w‖ ^ 2 - 2 * (⟪w, y⟫_ℂ).re + ‖y‖ ^ 2) := by
    rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)),
      norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  change Tendsto (fun i => (A i).P s v) l (𝓝 w)
  rw [tendsto_iff_dist_tendsto_zero, ← dist_self w]
  simp only [hd]
  exact (((tendsto_const_nhds (x := ‖w‖ ^ 2)).sub (hi.const_mul 2)).add hn).sqrt

theorem spectralProjectionIicLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v))) (a : ℝ) (v : H.E)
    (hb : B.law v {a} = 0) :
    Tendsto (fun i => (A i).P (Set.Iic a) v) l (𝓝 (B.P (Set.Iic a) v)) :=
  spectralProjectionLimits h measurableSet_Iic v (by rwa [frontier_Iic])

theorem spectralProjectionIccLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v))) {a b : ℝ} (hab : a ≤ b) (v : H.E)
    (hb : B.law v {a, b} = 0) :
    Tendsto (fun i => (A i).P (Set.Icc a b) v) l (𝓝 (B.P (Set.Icc a b) v)) :=
  spectralProjectionLimits h measurableSet_Icc v (by rwa [frontier_Icc hab])

end QG.Spectral
