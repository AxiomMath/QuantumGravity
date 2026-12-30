import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalLift
import QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityPair
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Geometry.Flow.AmplitudeCurve

/-! Restricted physical energy of the total retained opening force. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows legEnergy)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The retained near and far shells have uniformly small opening force on
short physical leg-energy intervals. -/
theorem opening_force_interval {c : Constants} {N j₀ : ℕ} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (δ a : ℝ) (j : ℕ) (b : Bool) (M T : Finset ℕ),
      OpeningRetained w.d j b L M T →
      ∀ {f : Amp} (hf : Amplitude f), (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
      ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L^(1/100:ℝ) → hi-lo ≤ L^(-1/3:ℝ) →
      normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator
        (toEnergy c (openingForce C w δ a j M T hL hf))) ≤ L*L^(-1/200:ℝ) := by
  filter_upwards [opening_velocity_interval_of_pair C hw (opening_velocity_pair_bound c),
    newton_profile_cardinality (by norm_num : (0:ℝ) < 1/400),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/400)).eventually_ge_atTop (2:ℝ)]
    with L hShell hCard hLarge hL δ a j b M T hRet f hf hWeights hUnit lo hi hlo hOrder hHi hWidth
  have hL₀ := zero_lt_one.trans_le hL
  let S := (legEnergy c) ⁻¹' Icc lo hi
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  let E : Amp →ₗ[ℝ] Amp :=
    { toFun := fun g => S.indicator (toEnergy c g)
      map_add' := by
        intro g q
        funext k
        by_cases hk : k ∈ S
        · simp only [Pi.add_apply, indicator_of_mem hk, toEnergy, weightedAmp, smul_add]
        · simp only [Pi.add_apply, indicator_of_notMem hk, add_zero]
      map_smul' := by
        intro t g
        funext k
        by_cases hk : k ∈ S
        · simp only [Pi.smul_apply, indicator_of_mem hk, toEnergy, weightedAmp,
            RingHom.id_apply]
          exact smul_comm _ _ _
        · simp only [Pi.smul_apply, indicator_of_notMem hk, smul_zero] }
  let v (i : ℕ) := newtonCubicVelocity C w i hL hf
  let p (i : ℕ) := (openingProfile w δ a j L f i)^2
  let B := L*L^(-1/100:ℝ)
  obtain ⟨_, _, hVelocity⟩ := broad_velocity_weight C w
  have hValid (i : ℕ) : Amplitude (E (v i)) := by
    have hv := hVelocity hL i 1 hf
    have hEnergy : Amplitude (toEnergy c (v i)) := by
      simpa only [X, xWeight_zero_eq] using (QG.Scalar.Laboratory.newton_energy_label c 0 hv.1 hv.2.1).1
    exact amplitude_indicator hEnergy hS
  have hEach (i : ℕ) (hloR : L^(98/100:ℝ) ≤ r (w.d+i)) (hhiR : r (w.d+i) ≤ L^32) :
      normAmp (E (v i)) ≤ B :=
    hShell hL i hloR hhiR hf hWeights hUnit lo hi hlo hOrder hHi hWidth
  have hNearValid (i : ℕ) : Amplitude (E (p i • v i)) := by
    rw [map_smul]
    exact line_valid (hValid i) _
  have hNear (i : ℕ) (hi : i ∈ M) : normAmp (E (p i • v i)) ≤ B := by
    have hp : |p i| ≤ 1 := by
      dsimp only [p]
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (opening_profile_bound w δ a j L f i)
    rw [map_smul, normAmp_real_smul _ (hValid i)]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hp).trans
      (hEach i (hRet.near hi).1 (hRet.near hi).2)
  have hFar (i : ℕ) (hi : i ∈ T) : normAmp (E (v i)) ≤ B := by
    have hrs : L^(98/100:ℝ) ≤ L^(102/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    exact hEach i (hrs.trans (hRet.far hi).1) (hRet.far hi).2
  have hSum (I : Finset ℕ) (g : ℕ → Amp) (hg : ∀ i ∈ I, Amplitude (g i))
      (hB : ∀ i ∈ I, normAmp (g i) ≤ B) :
      normAmp (∑ i ∈ I, g i) ≤ (I.card : ℝ)*B := by
    calc
      _ ≤ ∑ i ∈ I, normAmp (g i) := normAmp_finset_le I g hg
      _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum hB
      _ = _ := by simp
  have hCount : (M.card : ℝ) + (T.card : ℝ) ≤ L^(1/200:ℝ) := calc
    _ ≤ L^(1/400:ℝ) + L^(1/400:ℝ) := add_le_add
      (hCard w.d M fun _ hi => (hRet.near hi).2) (hCard w.d T fun _ hi => (hRet.far hi).2)
    _ = 2*L^(1/400:ℝ) := by ring
    _ ≤ L^(1/400:ℝ)*L^(1/400:ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hL₀.le _)
    _ = _ := by
      rw [← Real.rpow_add hL₀]
      congr 1
      norm_num
  change normAmp (E ((∑ i ∈ M, p i • v i) + ∑ i ∈ T, v i)) ≤ _
  rw [map_add, map_sum, map_sum]
  calc
    _ ≤ normAmp (∑ i ∈ M, E (p i • v i)) + normAmp (∑ i ∈ T, E (v i)) :=
      normAmp_add_bound (amplitude_sum _ M fun i _ => hNearValid i)
        (amplitude_sum _ T fun i _ => hValid i)
    _ ≤ (M.card : ℝ)*B + (T.card : ℝ)*B :=
      add_le_add (hSum M _ (fun i _ => hNearValid i) hNear) (hSum T _ (fun i _ => hValid i) hFar)
    _ ≤ L^(1/200:ℝ)*B := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hCount (by dsimp only [B]; positivity)
    _ = _ := by
      dsimp only [B]
      rw [mul_left_comm, ← Real.rpow_add hL₀]
      congr 2
      norm_num

end QG.Scalar.Dynamics.Einstein
