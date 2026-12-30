import QG.Scalar.Scattering.Transport.FieldAngularPair
import QG.Scalar.Scattering.Clustering.ClusterMixedIntegral
import QG.Scalar.Scattering.Transport.FieldSlotPhase

/-! Strong decay for an active row joining different positive blocks. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockSlotBound LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute
  lowerClock_slotForm lowerClock_slotForm_apply lowerClock_slot_coords_quasi lowerClock_slotTerm
  lowerClock_slotMeasure lowerClock_slotLeft lowerClock_slotRight
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

variable {c : Constants} {x : Realized c} {a b n g : ℕ}

/-- The conserving operator acts before projection back to symmetric spin sectors. -/
def fieldSlotOperator (p : Packets x) (K : KernelRS (2+a) (2+b)) (n : ℕ)
    (i : Spins (2+a)) (j : Spins (2+b)) {C : ℝ} (hC : LowerClockSlotBound p K n i j C) :
    LowerClockCartesianL2 a n →L[ℂ] LowerClockCartesianL2 b n :=
  (InnerProductSpace.toDual ℂ _).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((compSL (LowerClockCartesianL2 b n) ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ))
      ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap)).comp (lowerClock_slotForm p K n i j hC))

theorem fieldSlotOperator_inner (p : Packets x) (K : KernelRS (2+a) (2+b)) (n : ℕ)
    (i : Spins (2+a)) (j : Spins (2+b)) {C : ℝ} (hC : LowerClockSlotBound p K n i j C)
    (u : LowerClockCartesianL2 a n) (v : LowerClockCartesianL2 b n) :
    ⟪v, fieldSlotOperator p K n i j hC u⟫_ℂ = lowerClock_slotForm p K n i j hC u v := by
  rw [← inner_conj_symm, fieldSlotOperator, comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_symm_apply]
  exact Complex.conj_conj _

local notation "X" => Shell n × (Shell (2+a) × Shell (2+b))

private theorem fieldSlotForm_mixed (p : Packets x) (K : KernelRS (2+a) (2+b))
    (i : Spins (2+a)) (j : Spins (2+b)) {C : ℝ} (hC : LowerClockSlotAbsoluteBound p K n i j C)
    {π : SignedPhasePartition (2+a+n)} (hp : FieldBlocks g π)
    (B D : Finset (Fin (2+a+n))) (r s : Fin (2+a))
    (hb : (B,false) ∈ π) (hd : (D,false) ∈ π) (hbd : B ≠ D)
    (hr : r.castAdd n ∈ B) (hs : s.castAdd n ∈ D) (hB : 2 ≤ B.card)
    (u : LowerClockCartesianL2 a n) (v : ℕ → LowerClockCartesianL2 b n)
    {M : ℝ} (hv : ∀ k, ‖v k‖ ≤ M)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (cocompact ℝ)) :
    Tendsto (fun k => lowerClock_slotForm p K n i j
      (lowerClock_slotBound_of_absolute p K n i j hC) (fieldSlotPhase c π (t k) u) (v k))
      atTop (𝓝 0) := by
  let μ := lowerClock_slotMeasure p a b n
  let T := lowerClock_slotTerm c K i j u
  let P (k : ℕ) : X → ℂ := fieldIncomingPhase c π (t k)
  let F (z : X) := K z.2.1 z.2.2 i j * ((jac c z.2.1 : ℂ) * u (lowerClock_slotLeft c z))
  let G (w : LowerClockCartesianL2 b n) (k : Shell n) (q : Shell (2+b)) :=
    conj ((jac c q : ℂ) * w (k,c.hbar⁻¹ • q))
  obtain ⟨hL,hR⟩ := lowerClock_slot_coords_quasi p a b n
  have ha (v w : LowerClockCartesianL2 b n) : T (v+w) =ᵐ[μ] T v + T w := by
    filter_upwards [hR.ae (Lp.coeFn_add v w)] with z hz
    simp only [T, lowerClock_slotTerm, hz, Pi.add_apply, mul_add, map_add, add_mul]
  have hs' (v w : LowerClockCartesianL2 b n) : T (v-w) =ᵐ[μ] T v - T w := by
    filter_upwards [hR.ae (Lp.coeFn_sub v w)] with z hz
    simp only [T, lowerClock_slotTerm, hz, Pi.sub_apply, mul_sub, map_sub, sub_mul]
  have hform (w : LowerClockCartesianL2 b n) (z : X) : T w z = G w z.1 z.2.2 * F z :=
    mul_assoc _ _ _
  obtain ⟨σ, hσ⟩ := fieldAngularPair (b := b) p hp B D r s hb hd hbd hr hs hB
  have h := clusterMixedIntegral_phase p P
    (fun k => fieldIncomingPhase_measurable c π (t k))
    (fun k z => signedPhaseFactor_norm c π (t k) _)
    ⟨σ, hσ.mono fun z hz f hf => (hz f hf).comp ht⟩
    T (fun w => (hC u w).1) ha hs' (fun w => (hC u w).2) F G hform v hv
  refine h.congr fun k => ?_
  rw [lowerClock_slotForm_apply]
  apply integral_congr_ae
  filter_upwards [hL.ae (fieldSlotPhase_ae c π (t k) u)] with z hz
  simp only [T, P, lowerClock_slotTerm, hz, fieldIncomingPhase]
  simp only [lowerClock_slotLeft]
  ring

/-- Norm decay with no compactness restriction on the outgoing shell. -/
theorem fieldSlotOperator_mixed (p : Packets x) (K : KernelRS (2+a) (2+b))
    (i : Spins (2+a)) (j : Spins (2+b)) {C : ℝ} (hC : LowerClockSlotAbsoluteBound p K n i j C)
    {π : SignedPhasePartition (2+a+n)} (hp : FieldBlocks g π)
    (B D : Finset (Fin (2+a+n))) (r s : Fin (2+a))
    (hb : (B,false) ∈ π) (hd : (D,false) ∈ π) (hbd : B ≠ D)
    (hr : r.castAdd n ∈ B) (hs : s.castAdd n ∈ D) (hB : 2 ≤ B.card)
    (u : LowerClockCartesianL2 a n) :
    Tendsto (fun t => fieldSlotOperator p K n i j (lowerClock_slotBound_of_absolute p K n i j hC)
      (fieldSlotPhase c π t u)) (cocompact ℝ) (𝓝 0) := by
  let A := fieldSlotOperator p K n i j (lowerClock_slotBound_of_absolute p K n i j hC)
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  refine tendsto_iff_seq_tendsto.mpr fun t ht => ?_
  let v (k : ℕ) := A (fieldSlotPhase c π (t k) u)
  have hv (k : ℕ) : ‖v k‖ ≤ ‖A‖ * ‖u‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (fieldSlotPhase c π (t k) u)
  have h := fieldSlotForm_mixed p K i j hC hp B D r s hb hd hbd hr hs hB u v hv ht
  have ht' : Tendsto (fun k => ⟪v k,v k⟫_ℂ) atTop (𝓝 0) :=
    h.congr fun k => (fieldSlotOperator_inner p K n i j
      (lowerClock_slotBound_of_absolute p K n i j hC) (fieldSlotPhase c π (t k) u) (v k)).symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun k => ‖v k‖) atTop (𝓝 0)
  have hlim := ((Real.continuous_sqrt.comp Complex.continuous_re).tendsto 0).comp ht'
  change Tendsto (fun k => Real.sqrt (⟪v k,v k⟫_ℂ).re) atTop (𝓝 (Real.sqrt (0 : ℂ).re)) at hlim
  have hre (k : ℕ) : (⟪v k,v k⟫_ℂ).re = ‖v k‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (v k)).symm
  simpa only [hre, Real.sqrt_sq (norm_nonneg _), Complex.zero_re, Real.sqrt_zero] using hlim

end QG.Scalar.Scattering
