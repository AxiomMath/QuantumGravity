import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Fields.Newton.Activation.HighTrialSchedule
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum

/-! The applied fitted Newton row for an incident label of unit energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open QG.Scalar.Laboratory (newtonSignedValue)
open private activation_comparison from QG.Scalar.Fields.Newton.Activation.NewtonActivationGraph
open private exterior_pair from QG.Scalar.Fields.Newton.Activation.NewtonExteriorValue
open private newton_gram_price_active from QG.Scalar.Fields.Newton.Activation.NewtonGramPrice
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A (fun j => b j) ℓ C₀)

include P in
private theorem opening_unit_exterior (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024 : ℝ) →
      ∀ i : ℕ, m ≤ i → L ≤ R * scale i → scale i ≤ T * L →
        L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * scale i →
        let G := movingOrderedWait_strongGuard (QG.Scalar.Laboratory.faceFockSectors x.F) d A.profiles a
          A.carrierStart i _ (trialOrderedExteriorTaper_measurable d.windows i)
        let D := movingOrderedWaitMassGate x i (c.mass*a/16) (cut := fun _ => 0) measurable_const
          (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
        ‖D * G‖ ≤ 2/a ∧ |newtonGramValue d A f L i| ≤ 2/a ∧
          ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
            let u := S.scaling L (S.displacement (L • f) v)
            (∃ y, ‖u-y‖ ≤ (L^12)⁻¹*N ∧
              ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
                k ∉ windowSet c d.windows n ∧ ¬CellRegion.carrier c d.windows A.carrierStart k ∧ 5 ≤ n) →
            ‖(D * G) u - newtonGramValue d A f L i • u‖ ≤ L^(-1+1/512:ℝ) * N := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < c.mass*a/16 := by positivity
  obtain ⟨K,hK,hAct⟩ := newton_activation_value S d A.profiles ha
  obtain ⟨M₀,hM,hMass⟩ := newton_mass_value S hFree ha
  have hRate := newton_exterior_rate_at hR hT hK hM (by positivity : 0 ≤ 2/a)
  have widths := (high_trial_schedule P).taper hT (by norm_num : (0:ℝ) < 1/4096)
  filter_upwards [hRate, widths, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*(2/a))]
    with L hPrice hWidth hL hLarge
  intro f hf hfW hE h₂ i hi hLo hHi hLower G D
  let j := d.windows.stage (scale i)
  have hζ := trialOrderedExteriorTaper_measurable d.windows i
  have hcut : Measurable (fun _ : Space3 => (0:ℝ)) := measurable_const
  have hD : ‖D‖ ≤ 2/a := (movingOrderedWaitTaylorMassGate_spec x i ha hσ le_rfl hcut).2.1
  let G' := newtonActivation S d A.profiles a i _ hζ
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm _ d A.profiles a A.carrierStart i _ hζ
  have hG' : ‖G'‖ ≤ 1 := newtonActivation_norm S d A.profiles a i _ hζ
  have hExteriorNorm {B : Op x.H} (hB : ‖B‖ ≤ 1) : ‖D * B‖ ≤ 2/a :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hB).trans hD)
  refine ⟨hExteriorNorm hG, ?_⟩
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
  intro v N hv u hApprox
  obtain ⟨z,hz,hzN⟩ := hv
  have hNN := (norm_nonneg z).trans hzN
  obtain ⟨v₁,hv₁,hv₁N⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1:ℝ) ≤ 16) hz
  have hOne := hv₁N.trans hzN
  have hA := (hAct i hζ hTaper.1 hTaper.2 hL hf hfW hE hLower hv₁).2
  have hB := (hMass i hσ hcut (by simp) hL hf hfW hv₁).2
  have hL₀ := zero_lt_one.trans_le hL
  rw [newton_mass_zero, newton_reading_energy hE hL₀] at hB
  obtain ⟨y,hy,hySupport⟩ := hApprox
  have hS : QG.Scalar.Laboratory.faceFockSectors x.F = S := by
    rw [hFree]
    rfl
  obtain ⟨hEq, _⟩ := newtonActivation_massGate_eq x d A.profiles ha A.carrierStart i _ hζ
    hσ le_rfl hcut y (by rw [hFree]; exact hySupport)
  have hAgree : (D*G) y = (D*G') y := by
    change (D*G) y =
      (D * newtonActivation S d A.profiles a i (trialOrderedExteriorTaper d.windows i) hζ) y
    rw [← hS]
    exact hEq
  have hLargePow : 2*(2/a) ≤ L^3 := hLarge.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : (1:ℕ) ≤ 3))
  have hApproxPrice : 2*(2/a)*‖u-y‖ ≤ (L^9)⁻¹*N := calc
    _ ≤ L^3*((L^12)⁻¹*N) := mul_le_mul hLargePow hy (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hL₀.ne']
  have hOut := (activation_comparison (u := u) (hExteriorNorm hG)
    (hExteriorNorm hG') hAgree).trans hApproxPrice
  refine (exterior_pair (t := t) hD hs hOut hA hB).trans ?_
  let W := normAmp (weightAmp (labelWeight 2) f)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hr : 0 < scale i := by unfold scale; positivity
  have hε := A.profiles.epsilon_pos j
  have hPr := hPrice j (scale i) W hr hLo hHi (P.count i hi) hW h₂ _ hε
    (hWidth (scale i) (pow_le_pow_right₀ (by norm_num) hi) hHi (P.count i hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hPr hNN)
  rw [add_mul _ _ N, add_mul _ _ N, mul_assoc (2 / a)]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOne (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hOne (by positivity)))

/-- On a unit-energy opening label, the off-window and off-carrier column
approximation and the two raw Wick margins price the actual applied row. -/
theorem opening_unit_row (hP : P.controls) (hC : 0 < C₀)
    (hb : Tendsto (fun j => (b j : ℝ)) atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a (fun j => b j) ℓ (d.windows.stage r) ≤ r) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      let e := normAmp (toEnergy c f)^2
      e = 1 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
      ∀ i : ℕ, L*e/4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*(L*e) →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let u := S.scaling L (S.displacement (L • f) v)
          (∃ y, ‖u-y‖ ≤ (L^12)⁻¹*N ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              k ∉ windowSet c d.windows n ∧ ¬CellRegion.carrier c d.windows A.carrierStart k ∧ 5 ≤ n) →
          (newtonGramValue d A f L i ≠ 0 →
            ∀ q, q = 1 ∨ q = 2 → |(newtonDyadWick d a (fun j => b j) ℓ f L i q).1| ≤ P.b₀*a^3/2) →
          ‖P.rows d i u - (L * newtonSignedValue d P f L i) • u‖ ≤ L^(1/256:ℝ)*N := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let R := 4*(c.mass*a)
  let T := max 1 (4/(c.mass*a))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hT₁ : 1 ≤ T := le_max_left _ _
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  let β (j : ℕ) : ℝ := b j
  have hScale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hbLate := (hb.comp (d.windows.unbounded.comp hScale)).eventually_ge_atTop 1
  have h₀ := hP ⟨P.first,le_rfl⟩
  have hSoft := newton_gram_soft S hFree hR hT ha P.positive h₀.1.1 (h₀.2.1 hC)
  have hWick := newton_wick_columns S hFree ha β ℓ hR hT₁ (show 0 < (1:ℝ) from one_pos)
  have hGram := newton_gram_price_active (H := x.H) (by positivity : 0 ≤ 2/a) hT.le
    (by positivity : 0 ≤ c.mass/4800*a^3)
  have hInstall := (eventually_ge_atTop m).and (hbLate.and (hScale.eventually hCost))
  filter_upwards [hSoft,hWick,opening_unit_exterior d P S hFree hR hT,hGram,eventually_ge_atTop (1:ℝ),
    near_dyad_tail (B := 1) one_pos (mul_pos hm ha) hInstall]
    with L hMid hPaidColumns hOuter hPrice hL hTail
  intro f hf hfW hE e he h₁₇ h₂ i hNear v N hv u hApprox hMargin
  have heRange : e ∈ Icc (1:ℝ) 1 := by rw [he]; exact ⟨le_rfl,le_rfl⟩
  obtain ⟨⟨hi,hb',hWickCost⟩,hHi₀⟩ := hTail e heRange i hNear
  have hLo : L ≤ R * scale i := by
    have hLower := hNear.1
    rw [he, mul_one] at hLower
    dsimp only [R]
    linarith only [hLower]
  have hHi : scale i ≤ T * L := hHi₀.trans (mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using le_max_right (1:ℝ) (4/(c.mass*a))) (zero_le_one.trans hL))
  let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
  have hPaid : (P.words j).onset ≤ scale i := (P.onset i hi).choose_spec
  have hRad := (P.words j).onset_le.trans hPaid
  let w := newtonDyadWick d a (fun j => b j) ℓ f L i
  let t := newtonGramSoftValue (P.words j) f L (scale i) w
  have hMiddle (hActive : newtonGramValue d A f L i ≠ 0) :
      ‖newtonGramMiddle d P i u - t • u‖ ≤ L^(-1+1/512:ℝ)*N := by
    have hMass : movingOrderedWaitTaylorMassProfile c a (L/scale i*e) ≠ 0 :=
      left_ne_zero_of_mul (show movingOrderedWaitTaylorMassProfile c a (L/scale i*e) *
        newtonActivationValue d A.profiles a i (trialOrderedExteriorTaper d.windows i) f L ≠ 0
        from hActive)
    have hSix : NewtonGramColumns x A.profiles (P.start.trans j.property) A.a_pos
        (P.lower j j.property) (P.upper j j.property) (P.widths j j.property)
        (trialOrderedEinsteinTerms c j) hRad w u (L^(-1+5/4096:ℝ)*N) := by
      rw [high_trial_inner P]
      exact hPaidColumns hf hfW hE h₁₇ heRange.1 j (P.start.trans j.property)
        (P.lower j j.property) (P.upper j j.property) (P.widths j j.property)
        hRad hLo hHi hWickCost hMass hv
    rw [newtonGramMiddle, trialOrderedGramDyadic, dite_eq_left hi]
    exact hMid A.profiles j (P.start.trans j.property) (P.lower j j.property)
      (P.upper j j.property) hb' (P.widths j j.property) _ (P.words j) (hP j) hPaid hRad
      hLo hHi (P.count i hi) hf hfW hE h₂ hNear.1 hv w (hMargin hActive) hSix
  obtain ⟨hE₁,hs,hCol⟩ := hOuter hf hfW hE h₂ i hi hLo hHi hNear.1
  have hMiddleNorm : ‖newtonGramMiddle d P i‖ ≤ c.mass/4800*a^3 :=
    (trialOrderedGramDyadic_spec x d A β ℓ (trialOrderedEinsteinTerms c) P.start P.lower P.upper
      P.widths P.words P.onset i hi).2.2.2.1
  obtain ⟨z,hz,hzN⟩ := hv
  rw [newtonSignedValue, newtonDyadValue, dite_eq_left hi,
    EinsteinStages.rows, ite_eq_left hi, newton_gram_exterior A i _ (c.mass*a/16)]
  exact hPrice (by unfold scale; positivity) hHi ((norm_nonneg z).trans hzN) hE₁ hs hMiddleNorm
    (hCol ⟨z,hz,hzN⟩ hApprox) hMiddle

end QG.Scalar.Dynamics.Einstein
