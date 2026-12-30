import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionOutsideProfiles

/-! Keep the exterior annular occupation in the measured Fourier profile. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private outsideMarkedCartesian_le from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMark

variable {H : Hilbert} (S : Sectors H) (c : Constants) (r a : ℝ) (B : Set Space3)

/-- The exact reindexing factor between the raw exterior profile and its
single-removal Cartesian Fourier column. -/
theorem responseCalibration_positionOutsideProfile_mass_eq (n m : ℕ) (mark : Option Bool)
    (v : H.E) (d : Spins 1) :
    (∫ z, ‖responseCalibrationPositionOutsideProfile S c r a B n m mark v d z‖^2
      ∂((dm n).prod (dm m)).prod volume) =
    (((n+m).factorial : ℝ) / m.factorial) *
      ∫ z, ‖responseCalibrationOutsideMarkedCartesian c a r B mark
        (S.wave (1+(n+m)) v) d z‖^2 ∂(dm (n+m)).prod volume := by
  let J := (joinEquiv n m).prodCongr (MeasurableEquiv.refl Space3)
  have hEq : (joinEquiv n m : Modes n × Modes m → Modes (n+m)) = Function.uncurry (@join n m) :=
    funext joinEquiv_apply
  have hJ := (hEq.symm ▸ join_preserving n m).prod (MeasurePreserving.id (volume : Measure Space3))
  let T := responseCalibrationOutsideMarkedCartesian c a r B mark (S.wave (1+(n+m)) v) d
  have h (z : (Modes n × Modes m) × Space3) :
      responseCalibrationPositionOutsideProfile S c r a B n m mark v d z =
        (Real.sqrt (((n+m).factorial : ℝ) / m.factorial) : ℂ) * T (J z) := by
    rw [responseCalibration_positionOutsideProfile_eq]
    change _ = _ * T (joinEquiv n m z.1,z.2)
    rw [joinEquiv_apply]
  simp_rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity : 0 ≤ ((n+m).factorial : ℝ) / m.factorial)]
  rw [integral_const_mul, hJ.integral_comp' (fun z => ‖T z‖^2)]

/-- The measured outside budget is the additive squared multiplier
expectation in the original endpoint sector. This form allows superpositions
of the annular occupations and keeps the screening/taper weight. -/
theorem responseCalibration_positionOutsideProfile_weighted (hB : MeasurableSet B)
    (ha : 0 < a) (hr : 0 ≤ r) (n m : ℕ) (mark : Option Bool) (v : H.E) :
    let P := responseCalibrationPositionOutsideProfile S c r a B n m mark v
    let ν := ((dm n).prod (dm m)).prod (volume : Measure Space3)
    (∀ d, MemLp (P d) 2 ν) ∧
    (∑ d : Spins 1, ∫ z, ‖P d z‖^2 ∂ν) ≤
      (((n+m).factorial : ℝ) / m.factorial) * (responseCalibrationMarkCost c a mark)^2 *
        ∫ z : Modes (1+(n+m)), (∑ j, responseCalibrationOutsideWeight c.hbar a r B (z.1 j)^2) *
          ‖S.wave (1+(n+m)) v z.1 z.2‖^2 ∂dm (1+(n+m)) := by
  intro P ν
  have hLp := (responseCalibration_positionOutsideProfile_bound S c r a hB ha hr n m mark v).1
  refine ⟨hLp, ?_⟩
  have he (d : Spins 1) : (∫ z, ‖P d z‖^2 ∂ν) =
      (((n+m).factorial : ℝ) / m.factorial) *
        ∫ z, ‖responseCalibrationOutsideMarkedCartesian c a r B mark
          (S.wave (1+(n+m)) v) d z‖^2 ∂(dm (n+m)).prod volume :=
    responseCalibration_positionOutsideProfile_mass_eq S c r a B n m mark v d
  simp_rw [he]
  rw [← Finset.mul_sum, mul_assoc,
    ← (responseCalibration_outsideCartesian_norm c.quantum.le ha hr hB (S.valid (1+(n+m)) v)).2]
  exact mul_le_mul_of_nonneg_left
    (outsideMarkedCartesian_le c ha hr hB mark (S.valid (1+(n+m)) v)).2 (by positivity)

/-- On a sharp original exterior annular count, the marked squared mass
charges exactly the supplied annular count rather than the sector size. -/
theorem responseCalibration_positionOutsideProfile_annular (hB : MeasurableSet B)
    (ha : 0 < a) (hr : 0 ≤ r) (n m K : ℕ) (mark : Option Bool) (v : H.E)
    (hv : ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus a)
      (responseCalibration_outsideAnnulus_measurable a)).spectral S).P {(K : ℝ)} v = v) :
    let P := responseCalibrationPositionOutsideProfile S c r a B n m mark v
    let ν := ((dm n).prod (dm m)).prod (volume : Measure Space3)
    (∀ d, MemLp (P d) 2 ν) ∧
    (∑ d : Spins 1, ∫ z, ‖P d z‖^2 ∂ν) ≤
      (((n+m).factorial : ℝ) / m.factorial) * (responseCalibrationMarkCost c a mark)^2 *
        ((2 * c.hbar * (min 1 a⁻¹ * a) / r^2) * K *
          (sectorInner (S.wave (1+(n+m)) v) (S.wave (1+(n+m)) v)).re) := by
  intro P ν
  obtain ⟨hLp, hBound⟩ := responseCalibration_positionOutsideProfile_weighted S c r a B hB ha hr n m mark v
  refine ⟨hLp, hBound.trans ?_⟩
  rw [← (responseCalibration_outsideCartesian_norm c.quantum.le ha hr hB (S.valid (1+(n+m)) v)).2]
  exact mul_le_mul_of_nonneg_left
    (responseCalibration_outsideCartesian_sector_le S (n+m) K c.quantum.le ha hr hB v hv)
    (mul_nonneg (by positivity) (sq_nonneg _))

end QG.Scalar.Fields
