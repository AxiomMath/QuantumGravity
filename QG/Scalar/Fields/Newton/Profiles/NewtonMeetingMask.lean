import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobal
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayGuard

/-! Agreement of the global Newton colour profiles across meeting dyads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- On the common soft, quadratic-count ray band all meeting dyads give the
same global mask, including the case where the carrier exclusion applies. -/
theorem newtonColourGlobal_meeting (c : Constants) (W : Windows) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ {n : ℕ} (k : Shell n), (n : ℝ) ≤ K*d^2 →
        (freeTotal c.hbar k).1 ∈ QG.Scalar.Laboratory.newtonColourBand d 10 →
        (∀ i, frequency c (k i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        ∀ Ec δ a s t : ℝ,
          (newtonColourGlobal c W Ec δ a (r j) s t).value n k =
            (newtonColourGlobal c W Ec δ a (r j') s t).value n k := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  let cap := K * (8*c.mass)^2
  have hCap : 0 < cap := by dsimp only [cap]; positivity
  obtain ⟨B₀, hEligible⟩ := eventually_atTop.mp (QG.Scalar.Laboratory.newton_ray_eligible c 0 hCap)
  have hStage : Tendsto (fun B : ℝ => (W.stage B : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  have hPrice : ∀ᶠ B : ℝ in atTop, (W.stage B : ℝ)^(-2/3 : ℝ) < 1 / (256 * cap) := by
    simpa only [Function.comp_apply, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2/3)).comp hStage).eventually_lt_const
        (show 0 < 1 / (256 * cap) by positivity)
  obtain ⟨B₁, hLate⟩ := eventually_atTop.mp hPrice
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (8 * (c.mass * B₀)),
    eventually_ge_atTop (8 * (c.mass * B₁))] with d hd hLarge hStageLarge
  intro j j' hj hj' n k hn hE hSoft Ec δ a s t
  rw [reached_prefix_energy_eq] at hE
  change d - 10 * (d/1000) ≤ c.mass * Body.energy c k ∧
    c.mass * Body.energy c k ≤ d + 10 * (d/1000) at hE
  have hOn (l : ℕ) (hl : d/8 ≤ c.mass * r l ∧ c.mass * r l ≤ 8*d) :
      (∀ i, frequency c (k i) ≤ (Real.sqrt (r l))⁻¹) ∧
        (W.stage (r l) : ℝ)^(-2/3 : ℝ) ≤ outerSmallSquare c (r l) k := by
    have hScale : d ≤ (8*c.mass) * r l := by linarith only [hl.1]
    have hDyad : B₀ ≤ r l :=
      (mul_le_mul_iff_right₀ hm).mp (by linarith only [hLarge, hl.1])
    have hLateDyad : B₁ ≤ r l :=
      (mul_le_mul_iff_right₀ hm).mp (by linarith only [hStageLarge, hl.1])
    have hFrequency : (Real.sqrt (8*d/c.mass))⁻¹ ≤ (Real.sqrt (r l))⁻¹ := by
      apply inv_anti₀ (Real.sqrt_pos.2 (radialDyad_pos l))
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hm).2 (by simpa only [mul_comm] using hl.2))
    have hLeg (i : Fin n) : frequency c (k i) ≤ (Real.sqrt (r l))⁻¹ :=
      (hSoft i).trans hFrequency
    have hCount : (n : ℝ) ≤ cap * (r l)^2 := calc
      _ ≤ K*d^2 := hn
      _ ≤ K * ((8*c.mass) * r l)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hd) hScale 2) hK.le
      _ = _ := by simp only [cap, mul_pow, mul_assoc]
    have hBody : Body.energy c k ∈ Icc (r l/16) (16*r l) :=
      ⟨(mul_le_mul_iff_right₀ hm).mp (by linarith only [hd, hl.2, hE.1]),
        (mul_le_mul_iff_right₀ hm).mp (by linarith only [hd, hl.1, hE.2])⟩
    have hGuard := hEligible (r l) hDyad (hLate (r l) hLateDyad) k hBody hCount hLeg
    exact ⟨hLeg, hGuard.2.1.le⟩
  obtain ⟨hLeg, hGuard⟩ := hOn j hj
  obtain ⟨hLeg', hGuard'⟩ := hOn j' hj'
  simp only [newtonColourGlobal, newtonColourExclusion, hGuard, hGuard', and_true,
    newtonColourCharge, hLeg, hLeg', ite_true]

/-- The same equality holds on vectors with the ray energy projection,
quadratic count bound and almost-everywhere soft wave support. -/
theorem NewtonColourProfiles.meeting_eq {Nw : ℕ} {c : Constants} {w : SplittingWindows Nw c}
    {W : Windows} {Ec δ a : ℝ} {B : ℕ → ℕ → Op completedHilbert}
    (hB : NewtonColourProfiles w W Ec δ a B) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ {N : ℕ} {v : completedHilbert.E}, (N : ℝ) ≤ K*d^2 → finiteCount (base c) N v →
        (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 10) v = v →
        (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
          ∀ i, frequency c (k i) ≤ (Real.sqrt (8*d/c.mass))⁻¹) →
        ∀ i, B j i v = B j' i v := by
  filter_upwards [newtonColourGlobal_meeting c W hK] with d hMeet
  intro j j' hj hj' N v hN hv hFix hSoft i
  apply completedSectors.ext
  intro n
  have hCount : ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 → (n : ℝ) ≤ K*d^2 := by
    by_cases h : n ≤ N
    · exact ae_of_all _ fun _ _ => (Nat.cast_le.mpr h).trans hN
    · refine ((finiteCount_iff (x := base c) N v).mp hv n (lt_of_not_ge h)).mono fun k hz hnz => ?_
      change completedSectors.wave n v k = (0 : Spins n → ℂ) at hz
      exact (hnz hz).elim
  have hEnergy := energy_wave (base c)
    (show MeasurableSet (QG.Scalar.Laboratory.newtonColourBand d 10) from measurableSet_Icc) n v
  rw [hFix] at hEnergy
  filter_upwards [hB j i n v, hB j' i n v, hCount, hEnergy, hSoft n]
    with k hLeft hRight hCount hEnergy hSoft
  rw [hLeft, hRight]
  by_cases hk : completedSectors.wave n v k = 0
  · rw [hk, smul_zero, smul_zero]
  have hE : (freeTotal c.hbar k).1 ∈ QG.Scalar.Laboratory.newtonColourBand d 10 := by
    by_contra h
    exact hk (hEnergy.trans (ite_eq_right h))
  rw [hMeet j j' hj hj' k (hCount hk) hE (hSoft hk) Ec δ a (r (w.d+i)) (w.J i)]

end QG.Scalar.Fields
