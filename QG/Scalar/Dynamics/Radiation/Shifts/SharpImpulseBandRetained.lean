import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBandScales
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained

/-! The outside cap on the actual retained vectors, with the old hard part separated. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open private centralBand filling bandSums_measurable bandSums_perm
  from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private tt_retained_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
open private impulse_spin_partition impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin

variable {c : Constants} {x : Realized c}

private def retainedBandObservable (c : Constants) (C d : ℝ) : SpinShellObservable (ℝ × ℝ) where
  value k _ := responseBandSums c (centralBand C d) k
  measurable := fun _ => bandSums_measurable _ measurableSet_Icc _
  perm := fun π k _ => bandSums_perm _ _ π k
  tt := fun _ _ _ _ _ => rfl

private def retainedFillingEvent (C d : ℝ) : Set (ℝ × ℝ) :=
  Iic (C*d^(79/100 : ℝ)) ×ˢ Iic (C*d^(17/20 : ℝ))

private theorem retainedFillingEvent_measurable (C d : ℝ) : MeasurableSet (retainedFillingEvent C d) :=
  measurableSet_Iic.prod measurableSet_Iic

private theorem retained_carrier_filling {C R₀ : ℝ} {patch : SpinShellObservable (ResponseRetainedRow → Prop)}
    {i : ResponseRetainedRow} (hi : i.1 = 2) {n : ℕ} {k : Shell n} {σ : Spins n}
    (h : responseRetainedTest c C R₀ patch i k σ) :
    let d : ℝ := 2 ^ i.2.2
    filling C d (responseBandSums c (centralBand C d) k) := by
  simp only [responseRetainedTest, hi, ite_true] at h
  rcases h with ⟨_, _, _, _, _, _, _, hFill⟩
  exact hFill

section Retained

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "row" => responseRetainedVector S C R₀ patch top order

/-- The portion of a retained row satisfying both tests of its original central band. -/
def responseRetainedFillingVector (v : x.H.E) (i : ResponseRetainedRow) : x.H.E :=
  let d : ℝ := 2 ^ i.2.2
  ((retainedBandObservable c C d).spectral S).P (retainedFillingEvent C d) (row v i)

/-- The remainder of a retained row satisfying the old hard alternative. -/
def responseRetainedHardVector (v : x.H.E) (i : ResponseRetainedRow) : x.H.E :=
  let d : ℝ := 2 ^ i.2.2
  ((retainedBandObservable c C d).spectral S).P (retainedFillingEvent C d)ᶜ (row v i)

local notation "band" => responseRetainedFillingVector S C R₀ patch top order
local notation "hard" => responseRetainedHardVector S C R₀ patch top order

include hF

/-- The original retained wave is the exact sum of its filling part and its
hard remainder. Each part retains the original row tests on its support. -/
theorem responseRetained_band_partition (v : x.H.E) (i : ResponseRetainedRow) :
    let d : ℝ := 2 ^ i.2.2
    band v i + hard v i = row v i ∧
    Supported x (band v i) (fun _ k σ => responseRetainedTest c C R₀ patch i k σ ∧
      filling C d (responseBandSums c (centralBand C d) k)) ∧
    Supported x (hard v i) (fun _ k σ => responseRetainedTest c C R₀ patch i k σ ∧
      i.1 ≠ 2 ∧ responseOldHardTest c C d k σ ∧ patch.value k σ i) := by
  intro d
  let A := retainedBandObservable c C d
  let D := retainedFillingEvent C d
  have hD : MeasurableSet D := retainedFillingEvent_measurable C d
  refine ⟨?_, ?_, ?_⟩
  · change (A.spectral S).P D (row v i) + (A.spectral S).P Dᶜ (row v i) = row v i
    have h := impulse_spin_partition A hD (row v i)
    rwa [impulse_housing_eq x S hF] at h
  · intro n
    have hRow := tt_retained_support S hF C R₀ patch top order v i n
    rw [hF] at hRow ⊢
    filter_upwards [A.event S D hD (row v i) n, hRow] with k hBand hRow σ hσ
    have hIn : A.value k σ ∈ D := by
      by_contra hn
      exact hσ ((hBand σ).trans (ite_eq_right hn))
    exact ⟨hRow σ (fun hz => hσ ((hBand σ).trans ((ite_eq_left hIn).trans hz))), hIn⟩
  · intro n
    have hRow := tt_retained_support S hF C R₀ patch top order v i n
    rw [hF] at hRow ⊢
    filter_upwards [A.event S Dᶜ hD.compl (row v i) n, hRow] with k hHard hRow σ hσ
    have hIn : A.value k σ ∈ Dᶜ := by
      by_contra hn
      exact hσ ((hHard σ).trans (ite_eq_right hn))
    have hTest := hRow σ (fun hz => hσ ((hHard σ).trans ((ite_eq_left hIn).trans hz)))
    have hOld : i.1 ≠ 2 := fun hi => hIn (retained_carrier_filling hi hTest)
    refine ⟨hTest, hOld, ?_⟩
    simp only [responseRetainedTest, hOld, ite_false] at hTest
    exact hTest.2.2.2.2.2.resolve_left hIn

/-- The filling projection is redundant on the original carrying row. -/
theorem responseRetained_carrier_eq_filling (v : x.H.E) {i : ResponseRetainedRow} (hi : i.1 = 2) :
    band v i = row v i := by
  let d : ℝ := 2 ^ i.2.2
  let A := retainedBandObservable c C d
  let D := retainedFillingEvent C d
  have hD := retainedFillingEvent_measurable C d
  have hHard : hard v i = 0 := by
    apply (A.event_zero_iff S hD.compl (row v i)).mpr
    intro n
    have hRow := tt_retained_support S hF C R₀ patch top order v i n
    rw [hF] at hRow
    filter_upwards [hRow] with k hk σ hOutside
    by_contra hne
    exact hOutside (retained_carrier_filling hi (hk σ hne))
  simpa only [hHard, add_zero] using (responseRetained_band_partition S hF C R₀ patch top order v i).1

/-- The retained filling component starts at the original first-band outside
frequency cap in every sector, or at any larger cap. -/
theorem responseRetained_filling_supported (v : x.H.E) (i : ResponseRetainedRow) {A : ℝ}
    (hA : C*((2 : ℝ)^i.2.2)^(79/100 : ℝ) ≤ A) :
    let d : ℝ := 2 ^ i.2.2
    Supported x (band v i) (fun _ k _ => (responseBandSums c (centralBand C d) k).1 ≤ A) :=
  fun n => ((responseRetained_band_partition S hF C R₀ patch top order v i).2.1 n).mono
    fun _ hk σ hσ => (hk σ hσ).2.1.trans hA

/-- The first-type component of the original retained row has a rapid
outside-energy tail if the impulse misses the main band. If it meets, a
measurable enlargement with arbitrarily small power loss preserves the cap. -/
theorem shifted_impulse_retained_band (a : Shear c) {f : Amp} (hf : Annular f)
    {r R p q δ N K M η : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (hC : 0 < C) (hp : (79/100 : ℝ) < p) (hpq : p < q) (hδ : 0 < δ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ P ≥ (1 : ℝ), ∃ d₀ ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K*|b| →
      ∀ (B : WhiteBasis) (v : x.H.E) (i : ResponseRetainedRow),
        let d : ℝ := 2 ^ i.2.2
        let I := centralBand C d
        let w := band v i
        let U := a.W S B (dilate L ((L*t) • f))
        d₀ ≤ d →
        ((∀ k ∈ impulseAnnulus r R L, frequency c k ∉ I) →
          L ≤ d^(1/δ) → 1+L*b^2 ≤ d^p →
          let E := impulseOutsideEnergy S c (measurableSet_Icc : MeasurableSet I)
          ‖E.P (Ioi (d^q)) (U w)‖ ≤ P*d^(-N)*‖w‖ ∧
          ‖E.P (Ioi (d^q)) (U.symm w)‖ ≤ P*d^(-N)*‖w‖) ∧
        ((∃ k ∈ impulseAnnulus r R L, frequency c k ∈ I) →
          d ≤ L^8 ∧ ∃ J : Set ℝ, MeasurableSet J ∧ I ⊆ J ∧
          (∀ k ∈ impulseAnnulus r R L, frequency c k ∈ J) ∧
          J ⊆ Icc (d^(-(49/200)-η)) (d^(-(29/200)+η)) ∧
          Supported x (U w) (fun _ k _ => (responseBandSums c J k).1 ≤ C*d^(79/100 : ℝ)) ∧
          Supported x (U.symm w) (fun _ k _ => (responseBandSums c J k).1 ≤ C*d^(79/100 : ℝ))) := by
  obtain ⟨P, hP, hMiss⟩ := shifted_impulse_band_missed a S hF hf hr hR hBand hpq hδ hN hK hM
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hScales := impulseAnnulus_meeting_enclosure c hr hR hC
    (by norm_num : (49/200 : ℝ) < 1/2) (by norm_num : (1/8 : ℝ) < 29/200) hη
  obtain ⟨d₀, hEventually⟩ := eventually_atTop.mp
    (hScales.and ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (c.mass*C)))
  refine ⟨P, hP, max 1 d₀, le_max_left _ _, ?_⟩
  intro L b t hL hb ht B v i d I w U hd
  obtain ⟨hScale, hAbsorb⟩ := hEventually d ((le_max_right _ _).trans hd)
  have hd₁ := (le_max_left (1 : ℝ) d₀).trans hd
  have hI : MeasurableSet I := measurableSet_Icc
  constructor
  · intro hOutside hLd hShift
    let A := d^p/c.mass
    have hCapEq : c.mass*A = d^p := by dsimp only [A]; field_simp
    have hCap : C*d^(79/100 : ℝ) ≤ A := by
      apply (le_div_iff₀ hm).mpr
      calc
        C*d^(79/100 : ℝ)*c.mass = (c.mass*C)*d^(79/100 : ℝ) := by ring
        _ ≤ d^(p-79/100)*d^(79/100 : ℝ) := mul_le_mul_of_nonneg_right hAbsorb (by positivity)
        _ = d^p := by rw [← Real.rpow_add (zero_lt_one.trans_le hd₁), sub_add_cancel]
    exact hMiss hL hb ht hd₁ hLd B hI hOutside (hCapEq ▸ hShift) hCapEq.le
      (responseRetained_filling_supported S hF C R₀ patch top order v i hCap)
  · intro hMeet
    have hCentral : I ⊆ Icc (d^(-(49/200 : ℝ))/C) (C*d^(-(29/200 : ℝ))) := by
      change centralBand C d ⊆ _
      unfold centralBand
      rw [neg_div, neg_div]
    obtain ⟨_, hdL, J, hJ, hIJ, hCover, hEnclose⟩ := hScale hL hI hCentral hMeet
    have hw := responseRetained_filling_supported S hF C R₀ patch top order v i
      (le_rfl : C*d^(79/100 : ℝ) ≤ C*d^(79/100 : ℝ))
    obtain ⟨hForward, hReverse⟩ := shifted_impulse_band_enlarged a S hF B hr hR
      (zero_lt_one.trans_le hL) hf.1 hBand t hIJ hJ hCover hw
    exact ⟨hdL, J, hJ, hIJ, hCover, hEnclose,
      (impulseOutside_cap_iff S hF hJ _ _).1 hForward,
      (impulseOutside_cap_iff S hF hJ _ _).1 hReverse⟩

end Retained

end QG.Scalar.Dynamics.Radiation
