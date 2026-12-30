import QG.Scalar.Integration.Calibration.CalibrationComovingCharge
import QG.Scalar.Integration.Calibration.CalibrationCountGraph

/-! Truncate the actual moved-state energy form while retaining the same fresh vacuum. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration
open QG.Scalar.Geometry.PriorGaussian
open QG.Spectral (symmetricOfSelfAdjoint symmetricPair)
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private densityColumns staticCalibrationMean_eq_pulledGraph_lp
  from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private calibrationCountColumns_compl calibrationCountColumns_mass
  from QG.Scalar.Integration.Calibration.CalibrationCountGraph

variable {c : Constants} {x : Realized c}

/-- The count restriction is in the original state, before the cut Weyl
and the fitted comparison. The high occupation budget uses the
square-summed graph of the original reading. -/
theorem staticCalibrationMean_countTail (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (f s : Amp) (N : ℝ) (z : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : ∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B f s (ρ.vec j))
      (calibrationReadFrame E S B f s (z j))) :
    |staticCalibrationMean E S B ρ f s - (∑' j, ⟪x.F.number.P (Iio N) (ρ.vec j), z j⟫_ℂ).re| ≤
      √((stateLaw ρ x.F.number).real (Ici N)) * ‖z‖ := by
  let v := densityColumns ρ
  let hD : MeasurableSet (Iio N) := measurableSet_Iio
  let lo := calibrationCountColumns x.F hD v
  let hi := calibrationCountColumns x.F hD.compl v
  have hSplit : lo + hi = v := calibrationCountColumns_compl x.F hD v
  have hHigh : ‖hi‖ = √((stateLaw ρ x.F.number).real (Ici N)) := by
    rw [← Real.sqrt_sq (norm_nonneg hi)]
    congr 1
    exact (calibrationCountColumns_mass x.F ρ hD.compl).trans (by rw [compl_Iio])
  rw [staticCalibrationMean_eq_pulledGraph_lp E S B ρ f s z hGraph]
  change |(⟪v, z⟫_ℂ).re - (∑' j, ⟪lo j, z j⟫_ℂ).re| ≤ _
  rw [← lp.inner_eq_tsum, ← hSplit, inner_add_left, Complex.add_re, add_sub_cancel_left, ← hHigh]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) hi z)

variable {w : Field x} {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ}
  {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}

/-- The moved-state form paired with its low-count component in the
unloaded frame, with the same fresh vacuum and subtractions as the
full comoving comparison. -/
def calibrationComovingCountError (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ)
    (ρ : State x.H) (N : ℝ) (z : lp (fun _ : ℕ => x.H.E) 2) : ℝ :=
  let L := length c R
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let Q := (∑' j, ⟪x.F.number.P (Iio N) (ρ.vec j), z j⟫_ℂ).re
  let C := c.hbar * (T.diff.contract T.mass.hessian / 2 + R ^ 2 *
    (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) (R⁻¹ ^ 2)) -
      T.mass.energy (A.y a)))
  L * Q - calibrationComovingGround (x := x) E sectors basis L f - C

/-- The actual moved energy graph pulled back to a density's own
column frame with the prescribed recentering. The inputs can be
restricted by an ordinary number projection in that frame. -/
def calibrationMovedEnergyGraph (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ) (s₀ : Amp)
    (u : ℕ → x.H.E) (z : lp (fun _ : ℕ => x.H.E) 2) : Prop :=
  let L := length c R
  let f := calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R
  let U := calibrationReadFrame E sectors basis f (dilate L s₀)
  ∀ j, Graph x.F.energy.operator (U (u j)) (U (z j))

/-- Low occupation form of the exact signed comoving comparison. Only
one graph tail is incurred because the fresh charge remains exact. -/
theorem calibrationComovingFittedError_countTail (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) {R : ℝ} (hR : 0 < R) (s₀ : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s₀) ρ)
    (N : ℝ) (z : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : calibrationMovedEnergyGraph T E sectors basis R s₀ ρ.vec z) :
    |calibrationComovingFittedError T E sectors basis R s₀ -
      calibrationComovingCountError T E sectors basis R ρ N z| ≤
      length c R * (√((stateLaw ρ x.F.number).real (Ici N)) * ‖z‖) := by
  let L := length c R
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let Q := (∑' j, ⟪x.F.number.P (Iio N) (ρ.vec j), z j⟫_ℂ).re
  let C := c.hbar * (T.diff.contract T.mass.hessian / 2 + R ^ 2 *
    (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) (R⁻¹ ^ 2)) -
      T.mass.energy (A.y a)))
  let b := calibrationMoveLabel T R
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hStatic := staticCalibrationMean_countTail E sectors basis ρ (f + b) (dilate L s₀) N z hGraph
  let T₀ := calibrationUnloaded T R s₀
  let U := calibrationReadFrame E sectors basis (f + b) (dilate L s₀)
  have hFrames : SameState (inFrame U T₀) (inFrame U ρ) := fun O => by
    rw [pushed U T₀ O, pushed U ρ O, hSame]
  have hRead : staticCalibrationMean E sectors basis T₀ (f + b) (dilate L s₀) =
      staticCalibrationMean E sectors basis ρ (f + b) (dilate L s₀) := by
    have hLaw := sameLaw x.F.energy hFrames
    unfold staticCalibrationMean
    rw [show staticCalibrationLaw E sectors basis T₀ (f + b) (dilate L s₀) =
      staticCalibrationLaw E sectors basis ρ (f + b) (dilate L s₀) from hLaw]
  let M := calibrationComovingMean E sectors basis L T₀ (f + b) (dilate L s₀)
  have hM : M = L * staticCalibrationMean E sectors basis ρ (f + b) (dilate L s₀) := by
    dsimp only [M]
    rw [← hRead, staticCalibrationMean_eq_comoving E sectors basis hL, ← mul_assoc,
      mul_inv_cancel₀ hL.ne', one_mul]
  change |M - calibrationComovingGround (x := x) E sectors basis L f - C -
    (L * Q - calibrationComovingGround (x := x) E sectors basis L f - C)| ≤ _
  rw [hM, show L * staticCalibrationMean E sectors basis ρ (f + b) (dilate L s₀) -
    calibrationComovingGround (x := x) E sectors basis L f - C -
      (L * Q - calibrationComovingGround (x := x) E sectors basis L f - C) =
    L * (staticCalibrationMean E sectors basis ρ (f + b) (dilate L s₀) - Q) by ring,
    abs_mul, abs_of_nonneg hL.le]
  exact mul_le_mul_of_nonneg_left hStatic hL.le

/-- A quadratic form on the low-count subspace suffices for the signed
comoving reading. The two omitted pairings are controlled by the
original occupation tail and the graph norms of the original and
projected columns. Symmetry is used on the same fitted operator. -/
theorem calibrationComovingFittedError_compressedCountTail (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) {R : ℝ} (hR : 0 < R) (s₀ : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s₀) ρ)
    (N : ℝ) (z zLow : lp (fun _ : ℕ => x.H.E) 2)
    (hGraph : calibrationMovedEnergyGraph T E sectors basis R s₀ ρ.vec z)
    (hLow : calibrationMovedEnergyGraph T E sectors basis R s₀
      (fun j => x.F.number.P (Iio N) (ρ.vec j)) zLow) :
    |calibrationComovingFittedError T E sectors basis R s₀ -
      calibrationComovingCountError T E sectors basis R ρ N zLow| ≤
      length c R * (√((stateLaw ρ x.F.number).real (Ici N)) * (‖z‖ + ‖zLow‖)) := by
  let v := densityColumns ρ
  let hD : MeasurableSet (Iio N) := measurableSet_Iio
  let lo := calibrationCountColumns x.F hD v
  let hi := calibrationCountColumns x.F hD.compl v
  let U := calibrationReadFrame E sectors basis
    (calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R)
    (dilate (length c R) s₀)
  have hSplit : lo + hi = v := calibrationCountColumns_compl x.F hD v
  have hHigh : ‖hi‖ = √((stateLaw ρ x.F.number).real (Ici N)) := by
    rw [← Real.sqrt_sq (norm_nonneg hi)]
    congr 1
    exact (calibrationCountColumns_mass x.F ρ hD.compl).trans (by rw [compl_Iio])
  have hs (j : ℕ) : ⟪lo j, z j⟫_ℂ = ⟪zLow j, v j⟫_ℂ := by
    have h := symmetricPair (symmetricOfSelfAdjoint (x.F.energy.real id measurable_id))
      (hLow j) (hGraph j)
    change ⟪U (zLow j), U (v j)⟫_ℂ = ⟪U (lo j), U (z j)⟫_ℂ at h
    simpa only [U.inner_map_map] using h.symm
  have hsLow (j : ℕ) : ⟪lo j, zLow j⟫_ℂ = ⟪zLow j, lo j⟫_ℂ := by
    have h := symmetricPair (symmetricOfSelfAdjoint (x.F.energy.real id measurable_id))
      (hLow j) (hLow j)
    change ⟪U (zLow j), U (lo j)⟫_ℂ = ⟪U (lo j), U (zLow j)⟫_ℂ at h
    simpa only [U.inner_map_map] using h.symm
  have hCompare : (⟪lo, z⟫_ℂ).re - (⟪lo, zLow⟫_ℂ).re = (⟪zLow, hi⟫_ℂ).re := by
    have h₁ : ⟪lo, z⟫_ℂ = ⟪zLow, v⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_congr hs]
    have h₂ : ⟪lo, zLow⟫_ℂ = ⟪zLow, lo⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_congr hsLow]
    rw [h₁, h₂, ← hSplit, inner_add_right, Complex.add_re, add_sub_cancel_left]
  let F := calibrationComovingFittedError T E sectors basis R s₀
  let C := calibrationComovingCountError T E sectors basis R ρ N z
  let C₀ := calibrationComovingCountError T E sectors basis R ρ N zLow
  let L := length c R
  have hL : 0 ≤ L := mul_nonneg hR.le (Real.sqrt_nonneg _)
  have hc : C - C₀ = L * (⟪zLow, hi⟫_ℂ).re := by
    unfold C C₀ calibrationComovingCountError
    dsimp only
    have he : (∑' j, ⟪x.F.number.P (Iio N) (ρ.vec j), z j⟫_ℂ).re -
        (∑' j, ⟪x.F.number.P (Iio N) (ρ.vec j), zLow j⟫_ℂ).re = (⟪zLow, hi⟫_ℂ).re := by
      simpa only [lp.inner_eq_tsum, lo, calibrationCountColumns, v, densityColumns, Subtype.coe_mk]
        using hCompare
    rw [← he, mul_sub]
    ring
  have hc₀ : |C - C₀| ≤ L * (√((stateLaw ρ x.F.number).real (Ici N)) * ‖zLow‖) := by
    rw [hc, abs_mul, abs_of_nonneg hL, ← hHigh, mul_comm ‖hi‖]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) zLow hi)) hL
  change |F - C₀| ≤ L * (√((stateLaw ρ x.F.number).real (Ici N)) * (‖z‖ + ‖zLow‖))
  rw [show F - C₀ = (F - C) + (C - C₀) by ring, mul_add, mul_add]
  exact (abs_add_le _ _).trans
    (add_le_add (calibrationComovingFittedError_countTail T E sectors basis hR s₀ ρ hSame N z hGraph) hc₀)

/-- A positive-power cutoff and one occupation moment suppress the
comoving tail at inverse radius if both graphs have fixed polynomial
growth. The fresh reading remains at its exact vacuum column. -/
theorem calibrationComovingFittedError_countPolynomial (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) {R : ℝ} (hR : 1 ≤ R) (s₀ : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s₀) ρ)
    {N B C : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (q e : ℕ) (hCut : R ≤ N ^ q)
    (z zLow : lp (fun _ : ℕ => x.H.E) 2) (hNorm : ‖z‖ + ‖zLow‖ ≤ C * R ^ e)
    (hMoment : (stateLaw ρ x.F.number).real (Ici N) ≤
      B / N ^ (2 * (q * (e + 2))))
    (hGraph : calibrationMovedEnergyGraph T E sectors basis R s₀ ρ.vec z)
    (hLow : calibrationMovedEnergyGraph T E sectors basis R s₀
      (fun j => x.F.number.P (Iio N) (ρ.vec j)) zLow) :
    |calibrationComovingFittedError T E sectors basis R s₀ -
      calibrationComovingCountError T E sectors basis R ρ N zLow| ≤
      c.length * (√B * C) / R := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hz : 0 ≤ ‖z‖ + ‖zLow‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (calibrationComovingFittedError_compressedCountTail T E sectors basis
    hR₀ s₀ ρ hSame N z zLow hGraph hLow).trans ?_
  calc
    _ ≤ length c R * (√(B / N ^ (2 * (q * (e + 2)))) * (‖z‖ + ‖zLow‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMoment) hz)
        (mul_nonneg hR₀.le hLength)
    _ = c.length * (R * (√(B / N ^ (2 * (q * (e + 2)))) * (‖z‖ + ‖zLow‖))) := by
      change (R * c.length) * _ = _
      ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (calibrationCountTail_polynomial hR hN hB hz q e hCut hNorm) hLength

end QG.Scalar.Integration
