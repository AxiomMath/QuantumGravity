import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLoweringImpulse

/-! Maximum TT transport above a fixed frequency and the separation of retained prices. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private maxTT_mono maxTT_common_frequency tt_retained_support tt_retained_zero tt_retained_old_test
  tt_retained_carrier_test from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "row" => responseRetainedVector S C R₀ patch top order
set_option quotPrecheck false in
local notation "ρ" => fun i : ResponseRetainedRow => r i.2.1
set_option quotPrecheck false in
local notation "dyad" => fun i : ResponseRetainedRow => (2 : ℝ)^i.2.2

private theorem retained_impulse_test_exists (v : x.H.E) (i : ResponseRetainedRow)
    (hv : row v i ≠ 0) :
    ∃ (n : ℕ) (k : Shell n) (σ : Spins n), responseRetainedTest c C R₀ patch i k σ := by
  by_contra h
  apply hv
  apply ((responseRetainedObservable c C R₀ patch).event_zero_iff S
    (responseRetainedEvent_measurable top order i) v).mpr
  intro n
  exact Eventually.of_forall fun k σ hMem =>
    (h ⟨n,k,σ,(responseRetainedEvent_test top order i hMem).2⟩).elim

private theorem retained_impulse_lower_tt {C b : ℝ} (hC : 0 < C) :
    ∃ R₁ ≥ Real.exp 1, ∀ u ≥ R₁, ∀ e ∈ ttWindow C u,
      b < e ∧ C^(3 / 20 : ℝ) * u^(1 / 4 : ℝ) < e := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
    (eventually_gt_atTop (C*b))
  have h2 := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
    (eventually_gt_atTop (C*C^(3/20 : ℝ)))
  have h : ∀ᶠ u : ℝ in atTop, Real.exp 1 ≤ u ∧
      ∀ e ∈ ttWindow C u, b < e ∧ C^(3 / 20 : ℝ) * u^(1 / 4 : ℝ) < e := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), h1, h2] with u hu hB hOld
    refine ⟨hu, fun e he => ?_⟩
    have hu₀ := (Real.exp_pos 1).trans_le hu
    have hLog : 1 ≤ Real.log u := by
      rw [← Real.log_exp (1 : ℝ)]
      exact Real.log_le_log (Real.exp_pos 1) hu
    have hLow : Real.sqrt u ≤ u / Real.sqrt (Real.log u) := by
      apply (le_div_iff₀ (Real.sqrt_pos_of_pos (zero_lt_one.trans_le hLog))).mpr
      calc
        _ ≤ Real.sqrt u * Real.sqrt u :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hu₀]))
            (Real.sqrt_nonneg _)
        _ = u := Real.mul_self_sqrt hu₀.le
    have hu4 := Real.rpow_pos_of_pos hu₀ (1/4 : ℝ)
    have hOld' := mul_lt_mul_of_pos_right hOld hu4
    rw [← Real.rpow_add hu₀, show (1/4:ℝ)+(1/4)=1/2 by norm_num] at hOld'
    have hBase : Real.sqrt u / C ≤ e :=
      (div_le_div_of_nonneg_right hLow hC.le).trans he.1
    rw [Real.sqrt_eq_rpow] at hBase
    exact ⟨((lt_div_iff₀ hC).mpr (by linarith only [hB])).trans_le hBase,
      ((lt_div_iff₀ hC).mpr (by linarith only [hOld'])).trans_le hBase⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp h
  exact ⟨R₁, (hR₁ _ le_rfl).1, fun u hu => (hR₁ u hu).2⟩

/-- A unitary preserves support for either truth value of every maximum
TT event whose frequency window is strictly above the active band. -/
def RetainedTTTransport {c : Constants} {x : Realized c} (B : ℝ)
    (U : Unitary x.H x.H) : Prop :=
  ∀ (I : Set ℝ), MeasurableSet I → I ⊆ Ioi B → ∀ (p : Prop) {v : x.H.E},
    Supported x v (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) →
    Supported x (U v) (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p)

theorem RetainedTTTransport.mono {B B' : ℝ} {U : Unitary x.H x.H}
    (h : RetainedTTTransport B U) (hB : B ≤ B') : RetainedTTTransport B' U := by
  intro I hI hAbove p v hv
  exact h I hI (hAbove.trans (Ioi_subset_Ioi hB)) p hv

theorem RetainedTTTransport.trans {B : ℝ} {U V : Unitary x.H x.H}
    (hU : RetainedTTTransport B U) (hV : RetainedTTTransport B V) :
    RetainedTTTransport B (U.trans V) := by
  intro I hI hAbove p v hv
  exact hV I hI hAbove p (hU I hI hAbove p hv)

theorem sharp_retained_tt_transport_of_commutes (hF : x.F = S.fock c.hbar)
    {B : ℝ} (U : Unitary x.H x.H)
    (hU : ∀ (I : Set ℝ) (hI : MeasurableSet I), I ⊆ Ioi B → ∀ D : Set Prop,
      MeasurableSet D → Function.Commute (((impulseMaxTTObservable c I hI).spectral S).P D) U) :
    RetainedTTTransport B U := by
  intro I hI hAbove p v hv
  let A := impulseMaxTTObservable c I hI
  let D := ({p} : Set Prop)ᶜ
  have hD : MeasurableSet D := (measurableSet_singleton p).compl
  have hSupport (w : x.H.E) : Supported x w (fun _ k σ => (ResponseMaxTTIn c I k σ ↔ p)) ↔
      (A.spectral S).P D w = 0 := by
    rw [A.event_zero_iff S hD w]
    constructor
    · intro hw n
      have hw' := hw n
      rw [hF] at hw'
      filter_upwards [hw'] with k hk σ hσ
      by_contra h
      exact hσ (propext (hk σ h))
    · intro hw n
      rw [hF]
      filter_upwards [hw n] with k hk σ hσ
      apply Iff.of_eq
      by_contra h
      exact hσ (hk σ h)
  exact (hSupport _).mpr ((hU I hI hAbove D hD v).trans
    (by rw [(hSupport _).mp hv,map_zero]))

/-- For every bounded active frequency, an excessive output carrying
price is excluded from either incident type. -/
theorem sharp_retained_unitary_carry_zero (hC : 1 ≤ C) {B : ℝ} :
    ∃ R₁ ≥ Real.exp 1, ∀ (S : Sectors x.H), x.F = S.fock c.hbar →
      ∀ Rmin ≥ R₁, ∀ (testPatch : SpinShellObservable (ResponseRetainedRow → Prop))
        (cut : ℝ) (enumerate : ResponseRetainedRow ≃ ℕ),
        ∀ U : Unitary x.H x.H, RetainedTTTransport B U → ∀ v : x.H.E,
        ∀ {i j : ResponseRetainedRow}, j.1 = 2 → C^4 * ρ i < ρ j →
          let col := responseRetainedVector S C Rmin testPatch cut enumerate
          col (U (col v i)) j = 0 := by
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨R₁,hR₁,hTT⟩ := retained_impulse_lower_tt (b := B) hC₀
  refine ⟨R₁,hR₁,?_⟩
  intro S hF Rmin hR₀ testPatch cut enumerate U hU v i j hj hPrice col
  by_cases hi0 : col v i = 0
  · rw [hi0, map_zero]
    exact map_zero _
  obtain ⟨n,k,σ,hiTest⟩ := retained_impulse_test_exists S C Rmin testPatch cut enumerate v i hi0
  have hLevelI : R₁ ≤ ρ i := hR₀.trans hiTest.1
  have hri : 0 ≤ ρ i := by unfold r; positivity
  have hri_j : ρ i ≤ ρ j :=
    (le_mul_of_one_le_left hri (one_le_pow₀ hC)).trans hPrice.le
  have hLevelJ := hLevelI.trans hri_j
  by_cases hi : i.1 = 2
  · let I := ttWindow C (ρ i)
    have hAbove : I ⊆ Ioi B := fun _ he => (hTT _ hLevelI _ he).1
    have hv : Supported x (col v i)
        (fun _ k σ => (ResponseMaxTTIn c I k σ ↔ True)) := by
      intro n
      exact (tt_retained_support S hF C Rmin testPatch cut enumerate v i n).mono fun k hk σ hσ =>
        iff_true_intro (tt_retained_carrier_test C Rmin testPatch hi (hk σ hσ))
    have hOut := hU I measurableSet_Icc hAbove True hv
    refine tt_retained_zero S hF C Rmin testPatch cut enumerate hOut j ?_
    intro n k σ ht hTest
    obtain ⟨e,heI,heJ⟩ := maxTT_common_frequency (ht.mpr trivial)
      (tt_retained_carrier_test C Rmin testPatch hj hTest)
    exact (not_lt_of_ge (impulse_ttWindow_comparable hC (hR₁.trans hLevelI)
      (hR₁.trans hLevelJ) heI heJ).2) hPrice
  · simp only [responseRetainedTest, hi, ite_false] at hiTest
    let z := max B ((dyad i) ^ (3/20 : ℝ))
    have hOld : (dyad i) ^ (3/20 : ℝ) ≤ C^(3/20 : ℝ) * (ρ j)^(1/4 : ℝ) := by
      have hDi := (div_le_iff₀ hC₀).mp hiTest.2.1
      have hPowI := Real.rpow_le_rpow hri hri_j (by norm_num : (0:ℝ) ≤ 5/3)
      have hD : dyad i ≤ C * (ρ j)^(5/3 : ℝ) := by
        rw [mul_comm]
        exact hDi.trans (mul_le_mul_of_nonneg_right hPowI hC₀.le)
      have h := Real.rpow_le_rpow (show 0 ≤ dyad i by positivity) hD
        (by norm_num : (0:ℝ) ≤ 3/20)
      rwa [Real.mul_rpow hC₀.le (Real.rpow_nonneg (hri.trans hri_j) _),
        ← Real.rpow_mul (hri.trans hri_j), show (5/3:ℝ)*(3/20)=1/4 by norm_num] at h
    have hv : Supported x (col v i)
        (fun _ k σ => (ResponseMaxTTIn c (Ioi z) k σ ↔ False)) := by
      intro n
      exact (tt_retained_support S hF C Rmin testPatch cut enumerate v i n).mono fun k hk σ hσ =>
        iff_false_intro (fun hm => tt_retained_old_test C Rmin testPatch hi (hk σ hσ)
          (maxTT_mono (I := Ioi z) (J := Ioi ((dyad i)^(3/20 : ℝ)))
            (fun e he => show (dyad i)^(3/20 : ℝ) < e from
              (le_max_right B ((dyad i)^(3/20 : ℝ))).trans_lt (show z < e from he)) hm))
    have hOut := hU (Ioi z) measurableSet_Ioi (Ioi_subset_Ioi (le_max_left _ _)) False hv
    refine tt_retained_zero S hF C Rmin testPatch cut enumerate hOut j ?_
    intro n k σ h ht
    apply h.mp
    apply maxTT_mono _ (tt_retained_carrier_test C Rmin testPatch hj ht)
    intro e he
    exact max_lt ((hTT _ hLevelJ e he).1) (hOld.trans_lt (hTT _ hLevelJ e he).2)

end QG.Scalar.Dynamics.Radiation
