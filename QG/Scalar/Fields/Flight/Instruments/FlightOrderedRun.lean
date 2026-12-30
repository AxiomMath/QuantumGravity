import QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong

/-! The scaled interaction-picture evolution of an ordered run. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition
open private interaction_continuous from QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong

set_option autoImplicit false

/-- The ordered prefix integral gives the scaled interaction-picture equation
after conjugation by any unitary entrance. -/
theorem flight_ordered_run {H : Hilbert} (c : Constants) {l a b : ℝ}
    (hl : 0 < l) (hab : a ≤ b)
    (free U : ℝ → Unitary H H) (A : ℝ → Op H)
    (hf : ∀ v, Continuous fun t => free t v)
    (hinv : ∀ s, (free s).symm = free (-s))
    (hc : ContinuousOn A (Icc (l*a) (l*b)))
    (h : ∀ t ∈ Icc (l*a) (l*b), ∀ v,
      let f := fun s => free (l*a-s) (A s (U s v))
      IntervalIntegrable f volume (l*a) t ∧
      free (l*a-t) (U t v) = v + (-Complex.I/c.hbar) • (∫ s in l*a..t, f s))
    (E : Unitary H H) :
    let W := fun s => (E.trans (U (l*s))).trans (E.trans (free (l*s-l*a))).symm
    let G := fun s => (-Complex.I/c.hbar * (l:ℂ)) •
      pullOp (E.trans (free (l*s-l*a))) (A (l*s))
    (∀ v, W a v = v) ∧ (∀ v, ContinuousOn (fun s => W s v) (Icc a b)) ∧
    ∀ s ∈ Ioo a b, ∀ v, HasDerivAt (fun t => W t v) (G s (W s v)) s := by
  intro W G
  let I := Icc (l * a) (l * b)
  let P (t : ℝ) (v : H.E) := free (l * a - t) (U t v)
  let F (v : H.E) (t : ℝ) := free (l * a - t) (A t (U t v))
  let k : ℂ := -Complex.I / c.hbar
  have hOrdered : l * a ≤ l * b := mul_le_mul_of_nonneg_left hab hl.le
  have hScale : MapsTo (fun t : ℝ => l * t) (Icc a b) I :=
    fun _ ht => ⟨mul_le_mul_of_nonneg_left ht.1 hl.le, mul_le_mul_of_nonneg_left ht.2 hl.le⟩
  have hP (v : H.E) : ContinuousOn (fun t => P t v) I :=
    interaction_continuous hOrdered h v
  have hUndo (t : ℝ) (v : H.E) : free (t - l * a) (P t v) = U t v := by
    have he : (free (t - l * a)).symm = free (l * a - t) := by rw [hinv, neg_sub]
    change free (t - l * a) (free (l * a - t) (U t v)) = _
    rw [← he, LinearIsometryEquiv.apply_symm_apply]
  have hAction {p : ℝ → ℝ} (hp : Continuous p) {q : ℝ → H.E} (hq : ContinuousOn q I) :
      ContinuousOn (fun t => free (p t) (q t)) I :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuousAction (fun t : I => free (p t))
        (fun v => (hf v).comp (hp.comp continuous_subtype_val))
        (continuousOn_iff_continuous_domRestrict.mp hq))
  have hU (v : H.E) : ContinuousOn (fun t => U t v) I :=
    (hAction (continuous_id.sub continuous_const) (hP v)).congr fun t _ => (hUndo t v).symm
  have hF (v : H.E) : ContinuousOn (F v) I :=
    hAction (continuous_const.sub continuous_id) (hc.clm_apply (hU v))
  have hW (s : ℝ) (v : H.E) : W s v = E.symm (P (l * s) (E v)) := by
    change E.symm ((free (l * s - l * a)).symm (U (l * s) (E v))) = _
    rw [hinv, neg_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hStart : P (l * a) (E v) = E v := by
      simpa only [P, intervalIntegral.integral_same, smul_zero, add_zero] using
        (h (l * a) ⟨le_rfl, hOrdered⟩ (E v)).2
    rw [hW, hStart, E.symm_apply_apply]
  · intro v
    exact (E.symm.continuous.comp_continuousOn
      ((hP (E v)).comp (continuous_const.mul continuous_id).continuousOn hScale)).congr
        fun t _ => hW t v
  · intro s hs v
    have ht : l * s ∈ Ioo (l * a) (l * b) :=
      ⟨mul_lt_mul_of_pos_left hs.1 hl, mul_lt_mul_of_pos_left hs.2 hl⟩
    have hOpen : I ∈ 𝓝 (l * s) := Icc_mem_nhds ht.1 ht.2
    have hInt : HasDerivAt (fun t => ∫ q in l * a..t, F (E v) q)
        (F (E v) (l * s)) (l * s) :=
      intervalIntegral.integral_hasDerivAt_right
        (h (l * s) (Ioo_subset_Icc_self ht) (E v)).1
        (((hF (E v)).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
        (((hF (E v)) _ (Ioo_subset_Icc_self ht)).continuousAt hOpen)
    have hDeriv : HasDerivAt (fun t => P t (E v)) (k • F (E v) (l * s)) (l * s) := by
      refine ((hInt.const_smul k).const_add (E v)).congr_of_eventuallyEq ?_
      filter_upwards [hOpen] with t ht
      exact (h t ht (E v)).2
    have hLinear : HasDerivAt (fun t : ℝ => l * t) l s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul l
    have hScaled := hDeriv.scomp s hLinear
    have hEntrance := ((unitaryOp E.symm).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hScaled
    have hRate : G s (W s v) = E.symm (l • (k • F (E v) (l * s))) := by
      have hCancel : free (l * s - l * a) (E (W s v)) = U (l * s) (E v) := by
        rw [hW, E.apply_symm_apply]
        exact hUndo (l * s) (E v)
      change (k * (l : ℂ)) • E.symm
          ((free (l * s - l * a)).symm (A (l * s) (free (l * s - l * a) (E (W s v))))) = _
      rw [hCancel, hinv, neg_sub]
      change (k * (l : ℂ)) • E.symm (F (E v) (l * s)) =
        E.symm ((l : ℂ) • (k • F (E v) (l * s)))
      rw [map_smul, map_smul, smul_smul, mul_comm (l : ℂ) k]
    rw [hRate]
    exact hEntrance.congr_of_eventuallyEq (Eventually.of_forall fun t => hW t v)

end QG.Scalar.Fields
