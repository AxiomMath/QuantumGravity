import QG.Scalar.Scattering.Reserves.ReserveAxialBandSymmetry
import QG.Scalar.Scattering.Reserves.ReserveAxialPhase

/-! Rest columns in one upper reserve band. Each column has pointwise unit
spin norm on its support, and its scalar sign is the selected parity. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

open private reserveAxialFactor reserveAxialScalar reserveAxialTT reserveAxialTensor
  from QG.Scalar.Scattering.Reserves.ReserveAxialSpin

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

abbrev ReserveSpinSpace (n : ℕ) := EuclideanSpace ℂ (Spins n)

private def reserveIsLargest {n : ℕ} (q : Shell n) (i : Fin n) : Prop :=
  ∀ k ≠ i, ‖q k‖ < ‖q i‖

private theorem isOpen_reserveIsLargest {n : ℕ} (i : Fin n) :
    IsOpen {q : Shell n | reserveIsLargest q i} := by
  have h : {q : Shell n | reserveIsLargest q i} =
      ⋂ k : Fin n, ⋂ _ : k ≠ i, {q : Shell n | ‖q k‖ < ‖q i‖} := by
    ext q
    simp [reserveIsLargest]
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_apply k).norm (continuous_apply i).norm

private theorem reserveIsLargest_unique {n : ℕ} {q : Shell n} {i k : Fin n}
    (hi : reserveIsLargest q i) (hk : reserveIsLargest q k) : i = k := by
  by_contra! h
  exact lt_asymm (hk i h) (hi k h.symm)

theorem measurable_reserveUnitShapes (n : ℕ) : MeasurableSet (unitShapes n) := by
  have htotal : Continuous (total (n := n)) := by unfold total nullVec; fun_prop
  have hlegs : IsOpen (⋂ i : Fin n, {q : Shell n | q i ≠ 0}) :=
    isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  have he : unitShapes n = (⋂ i : Fin n, {q : Shell n | q i ≠ 0}) ∩ total ⁻¹' {(1,0)} := by
    ext q
    simp [unitShapes]
  rw [he]
  exact hlegs.measurableSet.inter ((isClosed_singleton.preimage htotal).measurableSet)

private theorem measurable_reserveAxialSpin (P : Space3) {n : ℕ} (odd : Bool) (i : Fin n) :
    Measurable (fun q : Shell n => (WithLp.toLp 2 (reserveAxialSpinColumn P q odd i) : ReserveSpinSpace n)) := by
  apply (WithLp.measurable_toLp _ _).comp
  apply Measurable.of_eval
  intro a
  change Measurable (fun q : Shell n => ∏ k, reserveAxialFactor P q odd i k (a k))
  apply Finset.measurable_prod
  intro k _
  by_cases h : odd = true ∧ k = i
  · simpa only [reserveAxialFactor, ite_eq_left h] using measurable_const
  · simp only [reserveAxialFactor, ite_eq_right h]
    rcases a k with ⟨r,s⟩ | u
    · apply Complex.continuous_ofReal.measurable.comp
      simp only [reserveAxialTensor, TTproject, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Project, Matrix.of_apply,
        smul_eq_mul]
      fun_prop
    · exact measurable_const

private def reserveAxialUnitSpin {n : ℕ} (P e f : Space3) (s : ℤ) (odd : Bool)
    (q : Shell n) (i : Fin n) : ReserveSpinSpace n :=
  let v : ReserveSpinSpace n := WithLp.toLp 2 (reserveAxialSpinColumn P q odd i)
  (reserveAxialPhase e f s (q i) * (‖v‖ : ℂ)⁻¹) • v

private theorem measurable_reserveAxialUnitSpin (P e f : Space3) (s : ℤ)
    (odd : Bool) {n : ℕ} (i : Fin n) :
    Measurable (fun q : Shell n => reserveAxialUnitSpin P e f s odd q i) := by
  have h := measurable_reserveAxialSpin P odd i
  exact (((measurable_reserveAxialPhase e f s).comp (measurable_pi_apply i)).mul
    (Complex.continuous_ofReal.measurable.comp h.norm).inv).smul h

def reserveAxialColumn (U : Set (Shell n)) (P e f : Space3)
    (s : ℤ) (odd : Bool) (q : Shell n) : ReserveSpinSpace n :=
  if q ∈ unitShapes n ∩ U then
    ∑ i, if reserveIsLargest q i then reserveAxialUnitSpin P e f s odd q i else 0
  else 0

theorem measurable_reserveAxialColumn {U : Set (Shell n)} (hU : MeasurableSet U)
    (P e f : Space3) (s : ℤ) (odd : Bool) :
    Measurable (reserveAxialColumn U P e f s odd) :=
  (Finset.measurable_sum _ fun i _ => (measurable_reserveAxialUnitSpin P e f s odd i).ite
    (isOpen_reserveIsLargest i).measurableSet measurable_const).ite
    ((measurable_reserveUnitShapes n).inter hU) measurable_const

theorem reserveAxialColumn_zero {U : Set (Shell n)} {q : Shell n} (hq : q ∉ unitShapes n ∩ U)
    (P e f : Space3) (s : ℤ) (odd : Bool) :
    reserveAxialColumn U P e f s odd q = 0 := ite_eq_right hq

private theorem reserveAxialColumn_eq {U : Set (Shell n)} {q : Shell n}
    (hq : q ∈ unitShapes n ∩ U) {i : Fin n} (hi : reserveIsLargest q i)
    (P e f : Space3) (s : ℤ) (odd : Bool) :
    reserveAxialColumn U P e f s odd q = reserveAxialUnitSpin P e f s odd q i := by
  rw [reserveAxialColumn, ite_eq_left hq, Finset.sum_eq_single i]
  · exact ite_eq_left hi
  · intro k _ hk
    exact ite_eq_right (fun h => hk (reserveIsLargest_unique h hi))
  · simp

theorem reserveAxialColumn_norm (C : Blocks M) (P e f : Space3)
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ) (A : Set ℝ) (s : ℤ) (odd : Bool)
    (q : Shell (m+4)) :
    ‖reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m P A) P e f s odd q‖ =
      (unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P A).indicator (fun _ => 1) q := by
  by_cases hq : q ∈ unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P A
  · obtain ⟨i, _, hi⟩ := hq.2.2.2
    have hPhase := reserveAxialPhase_norm (s := s) (reserveAxialCoordinate_ne_zero hplane (hq.2.2.1 i))
    have hSpin := reserveAxialSpinColumn_nonzero P hq.1.1 hq.2.2.1 odd i
    have hv : (WithLp.toLp 2 (reserveAxialSpinColumn P q odd i) : ReserveSpinSpace (m+4)) ≠ 0 :=
      fun h => hSpin (congrArg WithLp.ofLp h)
    have hw := (norm_ne_zero_iff.mpr hv)
    rw [reserveAxialColumn_eq hq hi, indicator_of_mem hq]
    simp [reserveAxialUnitSpin, norm_smul, hPhase, norm_inv, Complex.norm_real, hw]
  · simp [reserveAxialColumn_zero hq, indicator_of_notMem hq]

theorem reserveAxialColumn_screen (C : Blocks M) (P e f : Space3) (A : Set ℝ)
    (s : ℤ) (odd : Bool) (q : Shell (m+4)) :
    SpinScreened q (WithLp.ofLp (reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m P A) P e f s odd q)) := by
  by_cases hq : q ∈ unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P A
  · obtain ⟨i, _, hi⟩ := hq.2.2.2
    rw [reserveAxialColumn_eq hq hi]
    exact spinScreened_const_mul _ (reserveAxialSpinColumn_screen P hq.1.1 odd i)
  · rw [reserveAxialColumn_zero hq]
    exact fun l _ => Boson.screen_zero (q l)

/-- The product of the scalar signs of the actual spin coordinates. -/
def reserveScalarSign {n : ℕ} (a : Spins n) : ℂ :=
  ∏ k, if a k = sc then -1 else 1

theorem reserveAxialColumn_parity (C : Blocks M) (P e f : Space3) (A : Set ℝ)
    (s : ℤ) (odd : Bool) (q : Shell (m+4)) (a : Spins (m+4)) :
    reserveScalarSign a *
      (reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m P A) P e f s odd q).ofLp a =
    (if odd then -1 else 1) *
      (reserveAxialColumn (reserveAxialBand (c := c) C ϑ j m P A) P e f s odd q).ofLp a := by
  by_cases hq : q ∈ unitShapes (m+4) ∩ reserveAxialBand (c := c) C ϑ j m P A
  · obtain ⟨i, _, hi⟩ := hq.2.2.2
    rw [reserveAxialColumn_eq hq hi]
    by_cases ha : reserveAxialSpinColumn P q odd i a = 0
    · simp [reserveAxialUnitSpin, ha]
    · congr 1
      unfold reserveScalarSign
      simp_rw [reserveAxialSpinColumn_scalar_iff P q odd i a ha]
      cases odd
      · simp
      · simp only [true_and, ↓reduceIte]
        rw [Finset.prod_eq_single i]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
  · simp [reserveAxialColumn_zero hq]

end QG.Scalar.Scattering
