import QG.Scalar.Fields.Newton.Activation.NewtonActivationGraph
import QG.Scalar.Fields.Newton.Activation.NewtonActivationValue
import QG.Scalar.Fields.Newton.Activation.NewtonMassValue
import QG.Scalar.Fields.Newton.Activation.NewtonExteriorRate
import QG.Scalar.Fields.Newton.Activation.HighTrialSchedule
import QG.Scalar.Scattering.RegisteredEinsteinTrial

/-! The actual exterior multiplier of the two ordered copies in `sp:II:dy:high`. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}

/-- Both exteriors use the same unsubtracted mass and the same strong taper. -/
def newtonGramValue (A : CellRegion.Data x d.windows a m) (f : Amp) (L : ℝ) (i : ℕ) : ℝ :=
  movingOrderedWaitTaylorMassProfile c a (L / scale i * normAmp (toEnergy c f)^2) *
    newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L

private theorem exterior_pair {H : Hilbert} {D G G' : Op H} {u : H.E}
    {s t B γ δ ε : ℝ} (hD : ‖D‖ ≤ B) (hs : |s| ≤ 1)
    (hOut : ‖(D * G) u - (D * G') u‖ ≤ γ)
    (hG' : ‖G' u - s • u‖ ≤ δ) (hMass : ‖D u - t • u‖ ≤ ε) :
    ‖(D * G) u - (t*s) • u‖ ≤ γ + (B*δ + ε) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((D * G') u) _).trans (add_le_add hOut ?_)
  have he : (D * G') u - (t*s) • u = D (G' u - s • u) + s • (D u - t • u) := by
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_smul, mul_comm s t]
    change D (G' u) - _ = _
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add ((D.le_opNorm _).trans
    (mul_le_mul hD hG' (norm_nonneg _) ((norm_nonneg _).trans hD))) ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans hMass

set_option maxHeartbeats 850000 in
/-- Uniform on every compact set of nonzero energy centres and both sides
of the scaled shell. The exponent includes the stage, occupation and ramp
costs. The spatial trace and the carrier interval have already been removed. -/
theorem newton_exterior_value (P : EinsteinStages A b ℓ C₀)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' Q)) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
      ∀ i : ℕ, m ≤ i → L ≤ R * scale i → scale i ≤ T * L →
        L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * scale i →
        let G := movingOrderedWait_strongGuard (QG.Scalar.Laboratory.faceFockSectors x.F) d A.profiles a
          A.carrierStart i _ (trialOrderedExteriorTaper_measurable d.windows i)
        let D := movingOrderedWaitMassGate x i (c.mass*a/16) (cut := fun _ => 0) measurable_const
          (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
        ‖D * G‖ ≤ 2/a ∧ |newtonGramValue d A f L i| ≤ 2/a ∧
          ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
            let u := S.scaling L (S.displacement (L • f) v)
            ‖(D * G) u - newtonGramValue d A f L i • u‖ ≤ L^(-1+1/512:ℝ) * ‖z‖ := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < c.mass*a/16 := by positivity
  obtain ⟨ρ,hρ,hSwitch⟩ := newton_activation_graph d A.profiles ha A.carrierStart S hFree hQ hCompact
  obtain ⟨K,hK,hAct⟩ := newton_activation_value S d A.profiles ha
  obtain ⟨M₀,hM,hMass⟩ := newton_mass_value S hFree ha
  have hRate := newton_exterior_rate_at hR hT hK hM (by positivity : 0 ≤ 2/a)
  have hTaperSchedule := (high_trial_schedule P).taper hT (by norm_num : (0:ℝ) < 1/4096)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hSwitch,hRate,hTaperSchedule,eventually_ge_atTop (1:ℝ)]
    with L hStep hPrice hWidth hL
  intro p hp f hE hClose hf hfW h₁₇ h₂ i hi hLo hHi hLower G D
  let j := d.windows.stage (scale i)
  have hζ := trialOrderedExteriorTaper_measurable d.windows i
  have hcut : Measurable (fun _ : Space3 => (0:ℝ)) := measurable_const
  have hD : ‖D‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec x i ha hσ le_rfl hcut).2.1
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm _ d A.profiles a A.carrierStart i _ hζ
  refine ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hG).trans hD), ?_⟩
  have hTaper := newton_taper_price j
  let s := newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L
  let t := movingOrderedWaitTaylorMassProfile c a (L / scale i * normAmp (toEnergy c f)^2)
  have hs : |s| ≤ 1 := abs_newtonActivationSymbol_le a (A.profiles.epsilon j)
    (fun l => newtonReading f L (scale i)
      (newtonActivationLeg c A.profiles j (scale i) (trialOrderedExteriorTaper d.windows i) l))
  have ht : |t| ≤ 2/a := movingOrderedWaitTaylorMassProfile_bound c ha
    (L / scale i * normAmp (toEnergy c f)^2)
  refine ⟨by
    change |t*s| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans ht, ?_⟩
  intro v z hz u
  obtain ⟨y,hy,hyN⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1:ℝ) ≤ 16) hz
  have hA := (hAct i hζ hTaper.1 hTaper.2 hL hf hfW hE hLower hy).2
  have hB := (hMass i hσ hcut (by simp) hL hf hfW hy).2
  rw [newton_mass_zero, newton_reading_energy hE (zero_lt_one.trans_le hL)] at hB
  have hOut := (hStep p hp hE hClose hf hfW h₁₇ hz i hζ hσ le_rfl hcut).1
  have hS : QG.Scalar.Laboratory.faceFockSectors x.F = S := by
    rw [hFree]
    rfl
  rw [hS] at hOut
  have hG₀ : G = movingOrderedWait_strongGuard S d A.profiles a A.carrierStart i _ hζ := by
    unfold G
    rw [hS]
  rw [hG₀]
  refine (exterior_pair (t := t) hD hs hOut hA hB).trans ?_
  let N := normAmp (weightAmp (labelWeight 2) f)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hr : 0 < scale i := by unfold scale; positivity
  have hε := A.profiles.epsilon_pos j
  have hScale : scale m ≤ scale i := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
  have hCount := P.count i hi
  have hPr := hPrice j (scale i) N hr hLo hHi hCount hN h₂ (A.profiles.epsilon j)
    hε (hWidth (scale i) hScale hHi hCount)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hPr (norm_nonneg z))
  rw [add_mul _ _ ‖z‖, add_mul _ _ ‖z‖, mul_assoc (2 / a)]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyN (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hyN (by positivity)))

end QG.Scalar.Fields
