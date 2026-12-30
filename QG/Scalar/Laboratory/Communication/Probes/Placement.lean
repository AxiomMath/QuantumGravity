import QG.Scalar.Laboratory.Controls.LabClockFit
import QG.Scalar.Integration.Calibration.RegisteredLateCharge
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph

/-! `sp:III:installation`. All estimates are on the original band and the ordinary product
before the final field identification. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab QG.Recognition QG.Spectral

/-- A single interaction and a compact family of square-summable columns
on the elementary space. The index of a column includes all flag rows. -/
structure Request (H : Hilbert) (j : ℕ) where
  kernel : Op H
  bounded : IsSelfAdjoint kernel ∧ ‖kernel‖ ≤ physicalS j
  lists : Set (Idle H ℕ)
  compact : IsCompact lists

namespace Request

variable {H : Hilbert} {j : ℕ} (R : Request H j)

/-- The error includes the whole residual vector, with no second projection. -/
def PriorFit (c : Constants) (E : Spectrum H) (U : Unitary H H) (P : Op H) : Prop :=
  ∀ v, ∃ y, Graph E.operator (U (P v)) y ∧
    ‖y - c.mass • U (compressed j P R.kernel (P v))‖ ≤
      c.mass * Real.exp (-physicalS j) * ‖P v‖

/-- List approximation is measured after applying the shell multiplier. -/
def Covers (P : Op H) : Prop :=
  ∀ b ∈ R.lists, (∑' i, ENNReal.ofReal (‖P (b i) - b i‖^2)) ≤
    ENNReal.ofReal ((physicalS j)^(-4 : ℤ))

theorem Covers.column {R : Request H j} {P : Op H} (h : R.Covers P)
    {b : Idle H ℕ} (hb : b ∈ R.lists) (i : ℕ) :
    ‖P (b i) - b i‖ ≤ (physicalS j)^(-2 : ℤ) := by
  have hs : 0 < physicalS j := by unfold physicalS; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← zpow_natCast (physicalS j ^ (-2 : ℤ)), ← zpow_mul]
  exact (ENNReal.le_tsum (f := fun l => ENNReal.ofReal (‖P (b l) - b l‖^2)) i).trans
    (by simpa using h b hb)

end Request

variable {c : Constants} {x : Realized c} {j : ℕ} {f : Factors x} {P : Op x.H}

/-- The four original late maps fix the announced range. Unitarity gives
fixation by the inverse clock rotation, as used in the field map. -/
theorem late_fixed (hE : ∀ v, f.emission (P v) = P v)
    (hO : ∀ v, f.occupied (P v) = P v) (hR : ∀ v, f.clockRotation (P v) = P v)
    (hB : ∀ v, f.binding (P v) = P v) (v : x.H.E) :
    QG.Scalar.Integration.registeredLateProduct f (P v) = P v := by
  have hr : f.clockRotation.symm (P v) = P v :=
    f.clockRotation.symm_apply_eq.mpr (hR v).symm
  change f.binding (f.clockRotation.symm (f.occupied (f.emission (P v)))) = _
  rw [hE, hO, hr, hB]

/-- The prior placement estimate transports to the true generator, including
leakage transverse to P. Only the input and comparison vectors lie in P. -/
theorem true_generator_of_prior (hA : Assigned x f) (R : Request x.H j)
    (hP : P * P = P) (hFix : ∀ v, QG.Scalar.Integration.registeredLateProduct f (P v) = P v)
    (hFit : R.PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) P) (v : x.H.E) :
    ∃ y, Graph x.D.energy.operator (x.J (P v)) y ∧
      ‖x.J.symm y - c.mass • compressed j P R.kernel (P v)‖ ≤
        c.mass * Real.exp (-physicalS j) * ‖P v‖ := by
  let u := compressed j P R.kernel (P v)
  have hPP (z : x.H.E) : P (P z) = P z := DFunLike.congr_fun hP z
  have hu : P u = u := by
    simp only [u, compressed, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      map_add, map_real_smul P P.continuous, hPP]
  have hSpectral (z : x.H.E) (hz : P z = z) :
      x.energyMap (x.J z) = QG.Scalar.Integration.registeredPrincipalProduct f z := by
    rw [QG.Scalar.Integration.registeredSpectralProduct_eq hA, QG.Scalar.Integration.registeredProduct_split,
      LinearIsometryEquiv.trans_apply]
    exact congrArg (QG.Scalar.Integration.registeredPrincipalProduct f) (by simpa only [hz] using hFix z)
  obtain ⟨y, hy, hError⟩ := hFit v
  refine ⟨x.energyMap.symm y, ?_, ?_⟩
  · apply (transportGraph (QG.Scalar.Binding.BindingTrueGraph.energyTransport x) freqMeas _ _).mpr
    rwa [hSpectral (P v) (hPP v), x.energyMap.apply_symm_apply]
  · change ‖x.J.symm (x.energyMap.symm y) - c.mass • u‖ ≤ _
    rw [← x.J.norm_map, map_sub, x.J.apply_symm_apply, map_real_smul x.J x.J.continuous,
      ← x.energyMap.norm_map, map_sub, x.energyMap.apply_symm_apply,
      map_real_smul x.energyMap x.energyMap.continuous, hSpectral u hu]
    exact hError

/-- One fit supplies both signs of the wait at all times, on every preset. -/
theorem clockFit_of_placement (hA : Assigned x f) (R : Request x.H j)
    {D : Labels x j} (support : projection D P)
    (hFix : ∀ v, QG.Scalar.Integration.registeredLateProduct f (P v) = P v)
    (hFit : R.PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) P) :
    clockFit x j P R.kernel :=
  QG.Scalar.Laboratory.labClockFit_of_graph x j support.1 support.2.1 R.bounded.1
    (true_generator_of_prior hA R support.2.1 hFix hFit)

end QG.Scalar.Measurements.Laboratory
