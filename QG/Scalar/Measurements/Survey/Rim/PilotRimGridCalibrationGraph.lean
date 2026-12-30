import QG.Scalar.Measurements.Survey.Rim.PilotRimGridImpulse

/-! The low-order graph bounds of the same normalized stationary axes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel.Stations (frequency)
open Filter Set Metric
open scoped InnerProductSpace

open private rimGrid_axis_label from QG.Scalar.Measurements.Survey.Rim.PilotRimGridImpulse

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

/-- Orders one through three of the scheduled moment theorem bound the
ordinary norm and the first three energy graph norms with one coefficient. -/
theorem pilotRimGridCalibration_graph (c : Constants) (χrim : ContDiffBump (0 : Space3))
    {lo hi ρ : ℝ} (hlo : 0 < lo) (hρ : 0 < ρ)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i) :
    ∃ M ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin 6, i.val < 2 →
      let K := κ i * frequency N i
      let radius := ρ/(N:ℝ)
      ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      ∀ (hr : 0 < radius)
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y radius, χrim.rOut < ‖q‖),
      let f := pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)
      let a := pilotChosenRimAxis c i K f
      1 ≤ K ∧ Amplitude a ∧ SmoothEnergy (toEnergy c a) ∧ normAmp a ≤ M ∧
        ∀ m : ℕ, m ≤ 2 → xNorm m (toEnergy c a) ≤ M*K^m*Real.sqrt K := by
  have hScheduled (m : Fin 3) (i : Fin 6) :=
    pilotRimNormalized_scheduledMoments c χrim (hi := hi) hlo (hκ i) hρ (m.val+1)
  choose Q hQ hScheduled using hScheduled
  let total : ℝ := ∑ m, ∑ i, Q m i
  have hTotal (m : Fin 3) (i : Fin 6) : Q m i ≤ total :=
    (Finset.single_le_sum (f := Q m) (fun j _ => hQ m j) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun m => ∑ j, Q m j)
        (fun n _ => Finset.sum_nonneg fun j _ => hQ n j) (Finset.mem_univ m))
  have hT : 0 ≤ total := (hQ 0 0).trans (hTotal 0 0)
  have hh := c.quantum.le
  let M := Real.sqrt (total+c.hbar*total)
  have hM₂ : M^2 = total+c.hbar*total := Real.sq_sqrt (add_nonneg hT (mul_nonneg hh hT))
  have hLarge (i : Fin 6) : ∀ᶠ N : ℕ in atTop, 1 ≤ κ i * (N:ℝ)^(25/24:ℝ) :=
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 25/24)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (hκ i)).eventually_ge_atTop 1
  refine ⟨M,Real.sqrt_nonneg _,?_⟩
  filter_upwards [eventually_all.mpr (fun m => eventually_all.mpr (hScheduled m)),
    eventually_all.mpr hLarge] with N hMoment hLargeN
  intro i hi K radius y p hy hb hp hTan hr hAnn f a
  have hFrequency : frequency N i = (N:ℝ)^(25/24:ℝ) := by simp only [frequency, ite_eq_left hi]
  have hCarrier : 1 ≤ K := by dsimp only [K]; rw [hFrequency]; exact hLargeN i
  have hCarrier₀ := zero_le_one.trans hCarrier
  obtain ⟨z,hz⟩ := rimGrid_axis_label c i K f
  have ha : Amplitude a := by
    change Amplitude (pilotChosenRimAxis c i K f)
    rw [hz]
    exact amplitude_valid c.quantum z
  have hsmooth : SmoothEnergy (toEnergy c a) := by
    change SmoothEnergy (toEnergy c (pilotChosenRimAxis c i K f))
    rw [hz]
    exact CarrierLabels.smoothLabels c z
  have hNorm (m : Fin 3) : xNorm m.val a ^ 2 ≤ K^(2*m.val)*Q m i ∧
      xNorm m.val (toEnergy c a)^2 ≤ K^(2*m.val)*(c.hbar*K)*Q m i := by
    have spec := hMoment m i
    simp only [← hFrequency] at spec
    have h := pilotRim_graphNorms_of_moment c m.val ha hCarrier (spec y p hy hb hp hTan hr hAnn i)
    exact ⟨h.2.1,h.2.2.2⟩
  refine ⟨hCarrier,ha,hsmooth,?_ ,?_⟩
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    calc
      _ ≤ Q 0 i := by simpa only [Fin.val_zero, Nat.mul_zero, pow_zero, one_mul, xNorm_zero_eq_normAmp]
        using (hNorm 0).1
      _ ≤ total := hTotal 0 i
      _ ≤ M^2 := by rw [hM₂]; exact le_add_of_nonneg_right (mul_nonneg hh hT)
  · intro m hm
    let j : Fin 3 := ⟨m,by omega⟩
    have hCost : c.hbar * Q j i ≤ M^2 := by
      rw [hM₂]
      exact (mul_le_mul_of_nonneg_left (hTotal j i) hh).trans (le_add_of_nonneg_left hT)
    have hPow : (K^m)^2 = K^(2*m) := by rw [← pow_mul, Nat.mul_comm m 2]
    apply le_of_sq_le_sq _ (by dsimp only [M]; positivity)
    calc
      _ ≤ K^(2*m)*(c.hbar*K)*Q j i := (hNorm j).2
      _ = K^(2*m)*K*(c.hbar*Q j i) := by ring
      _ ≤ K^(2*m)*K*M^2 := mul_le_mul_of_nonneg_left hCost (by positivity)
      _ = M^2*(K^m)^2*K := by rw [hPow]; ring
      _ = _ := by rw [mul_pow (M*K^m), mul_pow M, Real.sq_sqrt hCarrier₀]

end QG.Scalar.Measurements.Stations
