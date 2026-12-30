import QG.Scalar.Scattering.Reserves.ReserveAxialColumns

/-! Countably many orthogonal, normalized spin columns in the same
fixed spatial fibre of the physical large-count reserve. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private def reserveShellCongr {a b : ℕ} (h : a = b) : Shell a ≃ᵐ Shell b := by
  subst b
  exact MeasurableEquiv.refl _

/-- The physical rest measure with the legs numbered by the reserve's occupation. -/
def reserveAxialMeasure (m : ℕ) : Measure (Shell (m+4)) :=
  (occupationRestMeasure (m+2)).map (reserveShellCongr (by omega : 2 + (m+2) = m+4))

instance (m : ℕ) : IsFiniteMeasure (reserveAxialMeasure m) := by
  unfold reserveAxialMeasure
  infer_instance

private theorem reserveAxialMeasure_apply {U : Set (Shell (m+4))} (hU : MeasurableSet U) :
    reserveAxialMeasure m U = occupationRestMeasure (m+2) (cast (by congr 2; omega) U) := by
  rw [reserveAxialMeasure, Measure.map_apply (reserveShellCongr _).measurable hU]
  have h {a b : ℕ} (e : a = b) (V : Set (Shell b)) :
      reserveShellCongr e ⁻¹' V = cast (congrArg (fun k => Set (Shell k)) e.symm) V := by
    subst b
    rfl
  rw [h]

private theorem reserveAxialMeasure_unit (m : ℕ) :
    ∀ᵐ q ∂reserveAxialMeasure m, q ∈ unitShapes (m+4) := by
  have h (n : ℕ) : ∀ᵐ q ∂occupationRestMeasure n, q ∈ unitShapes (2+n) := by
    filter_upwards [ae_occupationRestMeasure_total n, ae_occupationRestMeasure_massShell n]
      with q htotal hmass
    exact ⟨hmass.1, htotal⟩
  let e := reserveShellCongr (by omega : 2 + (m+2) = m+4)
  have he {a b : ℕ} (h : a = b) (q : Shell a) :
      reserveShellCongr h q ∈ unitShapes b ↔ q ∈ unitShapes a := by
    subst b
    exact Iff.rfl
  change ∀ᵐ q ∂Measure.map e (occupationRestMeasure (m+2)), q ∈ unitShapes (m+4)
  apply (ae_map_iff e.measurable.aemeasurable (measurable_reserveUnitShapes (m+4))).2
  exact (h (m+2)).mono fun q hq => (he _ q).2 hq

abbrev ReserveAxialHilbert (m : ℕ) :=
  Lp (ReserveSpinSpace (m+4)) 2 (reserveAxialMeasure m)

def reserveAxialBandColumn (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (P e f : Space3) (s : ℤ) (odd : Bool) (l : ℕ) :
    Shell (m+4) → ReserveSpinSpace (m+4) :=
  reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval l)) P e f s odd

private theorem reserveAxialBandColumn_memLp (C : Blocks M) (P e f : Space3)
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ) (s : ℤ) (odd : Bool) (l : ℕ) :
    MemLp (reserveAxialBandColumn (c := c) C ϑ j m P e f s odd l) 2 (reserveAxialMeasure m) := by
  have hB : IsOpen (reserveAxialInterval l) := isOpen_Ioo
  have hU := isOpen_reserveAxialBand (c := c) (ϑ := ϑ) (j := j) (m := m) C P hB
  apply MemLp.of_bound (measurable_reserveAxialColumn hU.measurableSet P e f s odd).aestronglyMeasurable 1
  refine ae_of_all _ fun q => ?_
  change ‖reserveAxialBandColumn C ϑ j m P e f s odd l q‖ ≤ 1
  unfold reserveAxialBandColumn
  rw [reserveAxialColumn_norm C P e f hplane]
  exact indicator_le_self' (fun _ _ => zero_le_one) _

private def reserveAxialBandVector (C : Blocks M) (P e f : Space3)
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ) (s : ℤ) (odd : Bool) (l : ℕ) :
    ReserveAxialHilbert m :=
  (reserveAxialBandColumn_memLp (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l).toLp _

private theorem reserveAxialBandVector_ae (C : Blocks M) (P e f : Space3)
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ) (s : ℤ) (odd : Bool) (l : ℕ) :
    reserveAxialBandVector (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l
      =ᵐ[reserveAxialMeasure m] reserveAxialBandColumn (c := c) C ϑ j m P e f s odd l :=
  MemLp.coeFn_toLp _

private theorem reserveAxialBandVector_norm_sq (C : Blocks M) (P e f : Space3)
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ) (s : ℤ) (odd : Bool) (l : ℕ) :
    ‖reserveAxialBandVector (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l‖^2 =
      (reserveAxialMeasure m).real (reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval l)) := by
  let U := reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval l)
  let v := reserveAxialBandVector (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l
  have hB : IsOpen (reserveAxialInterval l) := isOpen_Ioo
  have hU : IsOpen U := isOpen_reserveAxialBand C P hB
  have hint : ⟪v, v⟫_ℂ = ∫ q, U.indicator (fun _ => (1 : ℂ)) q ∂reserveAxialMeasure m := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [reserveAxialBandVector_ae (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l,
      reserveAxialMeasure_unit m] with q hq hunit
    change ⟪v q, v q⟫_ℂ = _
    rw [hq, inner_self_eq_norm_sq_to_K]
    change ((‖reserveAxialColumn U P e f s odd q‖ : ℝ) : ℂ)^2 = _
    rw [reserveAxialColumn_norm C P e f hplane]
    by_cases hqU : q ∈ U
    · simp [U, hunit, hqU]
    · simp [U, hqU]
  change ‖v‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hint, integral_indicator_const (1 : ℂ) hU.measurableSet]
  simp [U]

private theorem reserveAxialBandVector_inner_zero (C : Blocks M) (P e f : Space3)
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ) (s : ℤ) (odd : Bool) {l k : ℕ}
    (hlk : Disjoint (reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval l))
      (reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval k))) :
    ⟪reserveAxialBandVector (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l,
      reserveAxialBandVector (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd k⟫_ℂ = 0 := by
  rw [L2.inner_def, ← integral_zero (Shell (m+4)) ℂ]
  apply integral_congr_ae
  filter_upwards [reserveAxialBandVector_ae (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l,
    reserveAxialBandVector_ae (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd k]
    with q hqL hqR
  rw [hqL, hqR]
  by_cases hq : q ∈ unitShapes (m+4) ∩
      reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval l)
  · have hk : q ∉ unitShapes (m+4) ∩
        reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval k) :=
      fun h => Set.disjoint_left.mp hlk hq.2 h.2
    rw [reserveAxialBandColumn, reserveAxialBandColumn, reserveAxialColumn_zero hk, inner_zero_right]
  · rw [reserveAxialBandColumn, reserveAxialBandColumn, reserveAxialColumn_zero hq, inner_zero_left]

/-- Every weight and scalar parity has a countable orthonormal family
with fixed spatial momentum and with the physical reserve's rest measure.
The representatives are explicit positive rescalings of the axial columns. -/
theorem reserveAxialBand_orthonormal (C : Blocks M) {P : Space3} (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (e f : Space3)
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ) (s : ℤ) (odd : Bool) :
    ∃ v : ℕ → ReserveAxialHilbert m, Orthonormal ℂ v ∧
      ∀ l, ∃ a : ℝ, 0 < a ∧ v l =ᵐ[reserveAxialMeasure m]
        a • reserveAxialBandColumn (c := c) C ϑ j m P e f s odd l := by
  let U l := reserveAxialBand (c := c) C ϑ j m P (reserveAxialInterval l)
  let w := reserveAxialBandVector (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd
  have hseq := reserveAxialBand_sequence (c := c) (ϑ := ϑ) (m := m) C hP hfloor
  have hpos (l : ℕ) : 0 < ‖w l‖ := by
    have hU : IsOpen (U l) := (hseq.1 l).1
    have hm : 0 < reserveAxialMeasure m (U l) :=
      (reserveAxialMeasure_apply hU.measurableSet).symm ▸ (hseq.1 l).2
    have hs := reserveAxialBandVector_norm_sq (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f hplane s odd l
    have ht : 0 < (reserveAxialMeasure m).real (U l) :=
      ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
    exact norm_pos_iff.mpr (fun he => ht.ne' (hs.symm.trans (by change ‖w l‖ ^ 2 = 0; simp [he])))
  let v (l : ℕ) := ‖w l‖⁻¹ • w l
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro l
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hpos l)).le, inv_mul_cancel₀ (hpos l).ne']
  · intro l k hlk
    have h := reserveAxialBandVector_inner_zero (c := c) (ϑ := ϑ) (j := j) (m := m)
      C P e f hplane s odd (hseq.2.1 hlk)
    change ⟪‖w l‖⁻¹ • w l, ‖w k‖⁻¹ • w k⟫_ℂ = 0
    have he : ⟪w l, w k⟫_ℂ = 0 := h
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right, he, mul_zero]
  · intro l
    refine ⟨‖w l‖⁻¹, inv_pos.mpr (hpos l), (Lp.coeFn_smul _ _).trans ?_⟩
    exact (reserveAxialBandVector_ae C P e f hplane s odd l).const_smul _

end QG.Scalar.Scattering
