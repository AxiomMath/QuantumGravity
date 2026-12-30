import QG.Scalar.Dynamics.Radiation.Counting.PulseJetFitted
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! The recursive quadratic coefficient of an arbitrary freely closed history. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open QG.Scalar.Geometry (x_add xNorm_add_le xNorm_nonneg xNorm_zero x_zero)
open QG.Scalar.Integration.RegisteredSplitting
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private centre_bound_congr from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn
open private toEnergy_add toEnergy_flight from
  QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private toAmp_add toAmp_zero from QG.Scalar.Fields.Operators.Restart

set_option autoImplicit false

/-- Transport each contribution from its exit date, while updating the
incoming linear amplitude at each kick and wait. -/
def closingListCoefficient (c : Constants) {N : ℕ} {H : Hilbert} (w : SplittingWindows N c)
    (S : Sectors H) (B : ℕ → Op H) (A : Shear c) (l : ℝ) : Amp → History → Amp
  | _, [] => 0
  | u, (z, T) :: d =>
      freeFlight (duration d) (pulseCoefficient w S B A T (u + amplitude c.hbar z) l) +
        closingListCoefficient c w S B A l (freeFlight T (u + amplitude c.hbar z)) d

variable {c : Constants} {x : Realized c} {N : ℕ} {w : SplittingWindows N c}
  {S : Sectors x.H} {B : ℕ → Op x.H} {A : Shear c} {e : Canonical.Background x}

/-- Peeling the first closing pulse gives exactly the same coefficient,
pointwise in the laboratory scale and momentum. -/
theorem closingListCoefficient_cons_cons (l : ℝ) {T t : ℝ} {z u : Label} {tail : History}
    (hz : Annular (amplitude c.hbar z)) :
    closingListCoefficient c w S B A l 0 ((z, T) :: (u, t) :: tail) =
      freeFlight (duration (closingRest c T z hz u t tail))
        (pulseCoefficient w S B A T (amplitude c.hbar z) l) +
        closingListCoefficient c w S B A l 0 (closingRest c T z hz u t tail) := by
  simp only [closingRest, closingListCoefficient, zero_add, amplitude_sub_label,
    cancelPulse_amplitude, sub_neg_eq_add, add_comm (amplitude c.hbar u), duration,
    List.map_cons, List.sum_cons]

private theorem closingJet_flight_sub (t : ℝ) (u v : Amp) :
    freeFlight t (u - v) = freeFlight t u - freeFlight t v := by
  funext k i
  simp only [freeFlight, Pi.sub_apply, mul_sub]

private theorem closingJet_weight_flight (t : ℝ) (u : Amp) (a : Space3 → ℝ) :
    weightedAmp (freeFlight t u) a = freeFlight t (weightedAmp u a) := by
  funext k i
  simp only [weightedAmp, freeFlight, Pi.smul_apply, Complex.real_smul]
  ring

section

variable {ι : Type} [Preorder ι]

/-- Small error in the amplitude and smooth energy norms, along real scales
or along a sequence of scales. -/
def ClosingJetError (c : Constants) (m : ℕ) (u : ι → Amp) : Prop :=
  (∀ᶠ l in atTop, Amplitude (toAmp c (u l)) ∧ X m (u l)) ∧
    Tendsto (fun l => normAmp (toAmp c (u l)) + xNorm m (u l)) atTop (𝓝 0)

private theorem closingJetError_of_bound {m : ℕ} {u : ι → Amp} {ε : ι → ℝ}
    (h : ∀ᶠ l in atTop, Amplitude (toAmp c (u l)) ∧ X m (u l) ∧
      normAmp (toAmp c (u l)) + xNorm m (u l) ≤ ε l)
    (hε : Tendsto ε atTop (𝓝 0)) : ClosingJetError c m u :=
  ⟨h.mono fun _ hl => ⟨hl.1, hl.2.1⟩,
    squeeze_zero' (Eventually.of_forall fun _ => add_nonneg (Real.sqrt_nonneg _) (xNorm_nonneg _ _))
      (h.mono fun _ hl => hl.2.2) hε⟩

private theorem closingJetError_congr {m : ℕ} {u v : ι → Amp}
    (h : ClosingJetError c m u) (huv : ∀ l, u l =ᵐ[volume] v l) : ClosingJetError c m v :=
  closingJetError_of_bound
    (h.1.mono fun l hl => centre_bound_congr (c := c) m (huv l) ⟨hl.1, hl.2, le_rfl⟩) h.2

private theorem closingJetError_flight_add {m : ℕ} {u v : ι → Amp}
    (t : ℝ) (hu : ClosingJetError c m u) (hv : ClosingJetError c m v) :
    ClosingJetError c m (fun l => freeFlight t (u l) + v l) := by
  apply closingJetError_of_bound
    (ε := fun l => (normAmp (toAmp c (u l)) + xNorm m (u l)) +
      (normAmp (toAmp c (v l)) + xNorm m (v l)))
  · filter_upwards [hu.1, hv.1] with l hu hv
    have hAmp : toAmp c (freeFlight t (u l)) = freeFlight t (toAmp c (u l)) :=
      closingJet_weight_flight t (u l) _
    have ha := freeFlight_valid t hu.1
    have hx := freeFlight_X t hu.2
    have hA := normAmp_add_bound ha hv.1
    have hX := xNorm_add_le hx hv.2
    rw [normAmp_flight] at hA
    have he : xNorm m (freeFlight t (u l)) = xNorm m (u l) := by
      simp only [xNorm, xWeight, closingJet_weight_flight, normAmp_flight]
    rw [he] at hX
    rw [toAmp_add, hAmp]
    exact ⟨amplitude_add ha hv.1, x_add hx hv.2, by linarith⟩
  · simpa only [add_zero] using hu.2.add hv.2

end

/-- The recursive coefficient converges to the quadratic coefficient of
the very same canonical closing history. -/
theorem closingListCoefficient_limit (hC : PulseCoefficientLimit e w S B A) {d : History}
    (hd : closing c d) {r : Amp} (hr : Canonical.ReturnWave e d r) (m : ℕ) :
    let δ l := toEnergy c r - closingListCoefficient c w S B A l 0 d
    (∀ᶠ l in atTop, Amplitude (toAmp c (δ l)) ∧ X m (δ l)) ∧
      Tendsto (fun l => normAmp (toAmp c (δ l)) + xNorm m (δ l)) atTop (𝓝 0) := by
  change ClosingJetError c m (fun l => toEnergy c r - closingListCoefficient c w S B A l 0 d)
  match d with
  | [] =>
    have hZero : ClosingJetError c m (fun _ : ℝ => (0 : Amp)) := by
      refine ⟨Eventually.of_forall fun _ => ⟨?_, x_zero m⟩, ?_⟩
      · rw [toAmp_zero]
        exact zero_amplitude
      · simpa only [toAmp_zero, normAmp_zero, xNorm_zero, add_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    apply closingJetError_congr hZero
    intro l
    have he := (closingList_nil_returnWave e hr).symm
    filter_upwards [he] with k hk
    simp [closingListCoefficient, toEnergy, weightedAmp, ← hk]
  | [(z, T)] =>
    have hz := hd.1 (z, T) (by simp)
    obtain ⟨p, hp⟩ := returnWave_of_closing e _ (closingPulse_closing c T z hz)
    have he := (closingList_idlePulse_returnWave e hz (closing_singleton_amplitude_zero hd) hp).trans
      (closingList_singleton_returnWave e hd hr).symm
    apply closingJetError_congr (hC T z hz hp m)
    intro l
    filter_upwards [he] with k hk
    simp [closingListCoefficient, duration, freeFlight_zero, toEnergy, weightedAmp, hk]
  | (z, T) :: (u, t) :: tail =>
    have hz := hd.1 (z, T) (by simp)
    let d' := closingRest c T z hz u t tail
    have hd' : closing c d' := closingRest_closing hz hd
    obtain ⟨p, hp⟩ := returnWave_of_closing e _ (closingPulse_closing c T z hz)
    obtain ⟨q, hq⟩ := returnWave_of_closing e d' hd'
    have hPulse : ClosingJetError c m
        (fun l => toEnergy c p - pulseCoefficient w S B A T (amplitude c.hbar z) l) := hC T z hz hp m
    have hRest : ClosingJetError c m
        (fun l => toEnergy c q - closingListCoefficient c w S B A l 0 d') :=
      closingListCoefficient_limit hC hd' hq m
    have hEnergy : toEnergy c r =ᵐ[volume] freeFlight (duration d') (toEnergy c p) + toEnergy c q := by
      rw [← toEnergy_flight, ← toEnergy_add]
      exact (closingList_returnWave e hz hd hr hp hq).mono fun k hk => by
        simp only [toEnergy, weightedAmp, hk]
        rfl
    apply closingJetError_congr (closingJetError_flight_add (duration d') hPulse hRest)
    intro l
    rw [closingListCoefficient_cons_cons l hz, closingJet_flight_sub]
    filter_upwards [hEnergy] with k hk
    simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
    rw [hk]
    abel
termination_by d.length
decreasing_by simp [closingRest]

end QG.Scalar.Dynamics.Radiation
