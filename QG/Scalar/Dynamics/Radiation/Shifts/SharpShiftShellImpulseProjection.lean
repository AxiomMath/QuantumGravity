import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBandScales
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSum

/-! Coefficientwise spectral truncation on the physical impulse columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private project_union from QG.Scalar.Integration.LocalTests.RegisteredVisibleSum
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell
open private impulseOutside_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBand
open private impulseActiveWeight impulseActiveWeight_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph

variable {c : Constants} {x : Realized c} {H : Hilbert}

theorem shell_impulse_physical_energy (c : Constants) {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar k).1 = c.mass * Body.energy c k := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  rw [mul_comm]
  exact (div_eq_iff hm.ne').mp (freeTotal_div_mass c k)

theorem shell_impulse_energy_partition (c : Constants) (I : Set ℝ) {n : ℕ} (k : Shell n) :
    (responseBandSums c I k).1 + (responseBandSums c Iᶜ k).1 = Body.energy c k := by
  unfold responseBandSums Body.energy
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : frequency c (k i) ∈ I <;> simp [hi]

theorem shell_impulse_band_nonneg (c : Constants) (I : Set ℝ) {n : ℕ} (k : Shell n) :
    0 ≤ (responseBandSums c I k).1 := by
  unfold responseBandSums
  dsimp only
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Coefficientwise masks restrict support and preserve every incident support test. -/
theorem shell_impulse_mask_support (P : Op x.H) (p : ∀ n, Shell n → Prop)
    (u : x.H.E) (hP : ∀ n, x.F.wave n (P u) =ᵐ[volume]
      fun k => if p n k then x.F.wave n u k else 0)
    {R : ∀ n, Shell n → Spins n → Prop} (hR : Supported x u R) :
    Supported x (P u) (fun n k σ => R n k σ ∧ p n k) := by
  intro n
  filter_upwards [hP n, hR n] with k hWave hTest σ hNonzero
  by_cases hp : p n k
  · rw [ite_eq_left hp] at hWave
    exact ⟨hTest σ (fun hz => hNonzero ((congrFun hWave σ).trans hz)), hp⟩
  · exact (hNonzero (congrFun (hWave.trans (ite_eq_right hp)) σ)).elim

theorem shell_impulse_mask_fixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P : Op x.H) (p : ∀ n, Shell n → Prop) (u : x.H.E)
    (hP : ∀ n, x.F.wave n (P u) =ᵐ[volume]
      fun k => if p n k then x.F.wave n u k else 0) :
    P u = u ↔ Supported x u (fun n k _ => p n k) := by
  constructor
  · intro hFix
    have hAll : Supported x u (fun _ _ _ => True) :=
      fun _ => Eventually.of_forall fun _ _ _ => trivial
    have h := shell_impulse_mask_support P p u hP hAll
    rw [hFix] at h
    exact fun n => (h n).mono fun _ hk σ hσ => (hk σ hσ).2
  · intro h
    apply S.ext
    intro n
    have hCut := hP n
    have hSupp := h n
    rw [hF] at hCut hSupp
    filter_upwards [hCut, hSupp] with k hWave hTest
    change S.wave n (P u) k = (if p n k then S.wave n u k else 0) at hWave
    rw [hWave]
    by_cases hp : p n k
    · exact ite_eq_left hp
    · rw [ite_eq_right hp]
      funext σ
      exact (not_not.mp (fun hne => hp (hTest σ hne))).symm

theorem shell_impulse_outside_mask (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {I D : Set ℝ} (hI : MeasurableSet I) (hD : MeasurableSet D) (v : x.H.E) (n : ℕ) :
    x.F.wave n ((impulseOutsideEnergy S c hI).P D v) =ᵐ[volume]
      fun k => if c.mass * (responseBandSums c I k).1 ∈ D then x.F.wave n v k else 0 := by
  rw [hF]
  exact impulseOutside_spectral_event S c hI hD v n

theorem shell_impulse_total_mask {D : Set ℝ} (hD : MeasurableSet D) (v : x.H.E) (n : ℕ) :
    x.F.wave n (x.F.energy.P D v) =ᵐ[volume]
      fun k => if c.mass * Body.energy c k ∈ D then x.F.wave n v k else 0 := by
  filter_upwards [energy_wave x hD n v] with k hk
  rwa [shell_impulse_physical_energy] at hk

theorem shell_impulse_projection_error (E : Spectrum H) {D : Set ℝ}
    (hD : MeasurableSet D) (u : H.E) :
    u - E.P D u = E.P Dᶜ u := by
  have h := project_union E hD hD.compl disjoint_compl_right u
  rw [union_compl_self, E.unit, one_apply_eq_self] at h
  calc
    _ = (E.P D u + E.P Dᶜ u) - E.P D u := congrArg (· - E.P D u) h
    _ = _ := add_sub_cancel_left _ _

theorem shell_impulse_projection_mono (E : Spectrum H) {D F : Set ℝ}
    (hD : MeasurableSet D) (hF : MeasurableSet F) (hle : D ⊆ F) (u : H.E) :
    ‖E.P D u‖ ≤ ‖E.P F u‖ := by
  have he : E.P D (E.P F u) = E.P D u := by
    have h := DFunLike.congr_fun (E.inter D F hD hF) u
    rwa [inter_eq_left.mpr hle, eq_comm] at h
  rw [← he]
  exact impulse_shell_projection_norm E hD _

theorem shell_impulse_total_cut_error (E : Spectrum H) (a b : ℝ) (hab : a ≤ b) (u : H.E) :
    ‖u - E.P (Icc a b) u‖ ≤ ‖E.P (Iic a) u‖ + ‖E.P (Ioi b) u‖ := by
  have hComp : (Icc a b)ᶜ = Iio a ∪ Ioi b := by
    ext e
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  rw [shell_impulse_projection_error E measurableSet_Icc, hComp]
  have hDisj : Disjoint (Iio a) (Ioi b) := Set.disjoint_left.mpr
    fun _ hu hv => (not_lt_of_ge hab (lt_trans hv hu))
  rw [project_union E measurableSet_Iio measurableSet_Ioi hDisj]
  exact (norm_add_le _ _).trans (add_le_add
    (shell_impulse_projection_mono E measurableSet_Iio measurableSet_Iic Iio_subset_Iic_self u) le_rfl)

/-- When the annulus misses the first band, its complementary outside-energy
observable is the exact energy carried by the unchanged first-band legs. -/
theorem shell_impulse_inside_event (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {r R L : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)
    {I : Set ℝ} (hI : MeasurableSet I)
    (hMiss : ∀ k ∈ impulseAnnulus r R L, frequency c k ∉ I)
    {D : Set ℝ} (hD : MeasurableSet D) (v : x.H.E) :
    let E := impulseOutsideEnergy S c hI.compl
    let U := a.W S B (dilate L ((L*t) • f))
    E.P D (U v) = U (E.P D v) ∧ E.P D (U.symm v) = U.symm (E.P D v) := by
  apply impulse_exterior_event a S B hr hR hL hf hBand t
    (impulseActiveWeight_measurable c.hbar (impulseOutside_measurable c hI.compl)) _ hD v
  exact fun k hk => indicator_of_notMem (show ¬ frequency c k ∉ Iᶜ from
    not_not_intro (hMiss k hk)) _

end QG.Scalar.Dynamics.Radiation
