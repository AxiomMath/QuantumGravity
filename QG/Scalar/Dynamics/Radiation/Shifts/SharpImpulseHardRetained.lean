import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection

/-! The signed, widened outside-energy cutoff on the old retained hard remainder. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open private impulseOutside_cut_error from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection

variable {c : Constants} {x : Realized c}

/-- The separating frequency used for the hard group at incident dyad `d`. -/
def impulseHardThreshold (C d : ℝ) : ℝ := d/(40*C)

/-- The installed patch test at the marked retained row. -/
def responseRetainedPatchAt (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (i : ResponseRetainedRow) : SpinShellObservable Prop where
  value k σ := patch.value k σ i
  measurable := fun σ => (measurable_pi_apply i).comp (patch.measurable σ)
  perm := fun π k σ => congrFun (patch.perm π k σ) i
  tt := fun k σ j p q => congrFun (patch.tt k σ j p q) i

/-- Eventually the separating threshold accounts for the original hard group,
the enlarged outside cutoff, and every impulse annulus with `L ≥ 1`. -/
theorem impulseHardThreshold_eventually (c : Constants) {C r R p q : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hR : 0 ≤ R) (hp : (2/5 : ℝ) < p) (hq : q < 1) :
    ∀ᶠ d : ℝ in atTop,
      let T := impulseHardThreshold C d
      1 ≤ d ∧ C*d^(2/5 : ℝ) ≤ T ∧ T ≤ (1/10 : ℝ)*(d/C-C*d^(2/5 : ℝ)) ∧
      c.mass*(C*d^(2/5 : ℝ)) ≤ d^p ∧ d^q/c.mass < T ∧
      ∀ L ≥ (1 : ℝ), ∀ k ∈ impulseAnnulus r R L, frequency c k ≤ T := by
  obtain ⟨b, hb, hBand⟩ := impulseAnnulus_frequency_ceiling (c := c) hr hR
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have h40 : 0 < 40*C := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (3/5 : ℝ))).eventually_ge_atTop (40*C^2),
    (tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (c.mass*C),
    (tendsto_rpow_atTop (sub_pos.mpr hq)).eventually_gt_atTop (40*C/c.mass),
    eventually_ge_atTop (b*(40*C))] with d hd hLow hInput hOut hCeiling
  intro T
  have hd₀ := zero_lt_one.trans_le hd
  have hT₀ : 0 ≤ T := by dsimp only [T, impulseHardThreshold]; positivity
  have hTLow : C*d^(2/5 : ℝ) ≤ T := by
    apply (le_div_iff₀ h40).mpr
    calc
      _ = (40*C^2)*d^(2/5 : ℝ) := by ring
      _ ≤ d^(3/5 : ℝ)*d^(2/5 : ℝ) := mul_le_mul_of_nonneg_right hLow (by positivity)
      _ = d := by rw [← Real.rpow_add hd₀]; norm_num
  have hEq : d/C = 40*T := by dsimp only [T, impulseHardThreshold]; field_simp
  have hTHigh : T ≤ (1/10 : ℝ)*(d/C-C*d^(2/5 : ℝ)) := by linarith
  have hInput' : c.mass*(C*d^(2/5 : ℝ)) ≤ d^p := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hInput (by positivity)).trans_eq
      (by rw [← Real.rpow_add hd₀, sub_add_cancel])
  have hMargin : d^q/c.mass < T := by
    apply (div_lt_div_iff₀ hm h40).mpr
    calc
      d^q*(40*C) = (40*C/c.mass)*(c.mass*d^q) := by field_simp
      _ < d^(1-q)*(c.mass*d^q) := mul_lt_mul_of_pos_right hOut (by positivity)
      _ = d*c.mass := by
        rw [← mul_assoc, mul_comm (d^(1-q)) c.mass, mul_assoc, ← Real.rpow_add hd₀, sub_add_cancel,
          Real.rpow_one, mul_comm]
  exact ⟨hd, hTLow, hTHigh, hInput', hMargin,
    fun L hL k hk => (hBand L hL k hk).trans ((le_div_iff₀ h40).mpr hCeiling)⟩

section Retained

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "hard" => responseRetainedHardVector S C R₀ patch top order

include hF

/-- The actual old hard remainder starts with the exact threshold-selected
hard group, the original outside cap, and the originally installed patch. -/
theorem responseRetained_hard_group (v : x.H.E) (i : ResponseRetainedRow) {T : ℝ}
    (hLow : C*((2 : ℝ)^i.2.2)^(2/5 : ℝ) ≤ T)
    (hHigh : T ≤ (1/10 : ℝ)*((2 : ℝ)^i.2.2/C-C*((2 : ℝ)^i.2.2)^(2/5 : ℝ))) :
    let d : ℝ := 2 ^ i.2.2
    Supported x (hard v i) (fun _ k σ => impulseHardGroup c T k σ ∧
      (responseBandSums c (Ioi T) k).1 ≤ C*d^(2/5 : ℝ) ∧ patch.value k σ i) := by
  intro d n
  filter_upwards [(responseRetained_band_partition S hF C R₀ patch top order v i).2.2 n] with k hk σ hσ
  obtain ⟨hTest, hOld, hHard, hPatch⟩ := hk σ hσ
  simp only [responseRetainedTest, hOld, ite_false] at hTest
  obtain ⟨_, _, _, hEnergy, _, _⟩ := hTest
  obtain ⟨hGroup, hCap⟩ := responseOldHard_impulseHardGroup hEnergy.1 hHard hLow hHigh
  exact ⟨hGroup, hCap, hPatch⟩

/-- The two low-energy projections of the signed impulse on the old hard
remainder have rapid errors and retain its hard group. The cutoff is strictly
below the separating threshold in frequency units. The installed patch
persists whenever it ignores the lower legs. -/
theorem shifted_impulse_retained_hard (a : Shear c) {f : Amp} (hf : Annular f)
    {r R p q δ N K M : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (hC : 0 < C) (hp : (2/5 : ℝ) < p) (hpq : p < q) (hq : q < 1)
    (hδ : 0 < δ) (hN : 0 ≤ N) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ P ≥ (1 : ℝ), ∃ d₀ ≥ (1 : ℝ), ∀ {L b t : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K*|b| →
      ∀ (B : WhiteBasis) (v : x.H.E) (i : ResponseRetainedRow),
        let d : ℝ := 2 ^ i.2.2
        let T := impulseHardThreshold C d
        let E := impulseHardOutsideEnergy S c T
        let w := hard v i
        let U := a.W S B (dilate L ((L*t) • f))
        let forward := E.P (Iic (d^q)) (U w)
        let reverse := E.P (Iic (d^q)) (U.symm w)
        d₀ ≤ d →
        L ≤ d^(1/δ) → 1+L*b^2 ≤ d^p →
        ‖U w - forward‖ ≤ P*d^(-N)*‖w‖ ∧ ‖U.symm w - reverse‖ ≤ P*d^(-N)*‖w‖ ∧
        d^q/c.mass < T ∧
        Supported x forward (fun _ k σ => impulseHardGroup c T k σ ∧
          (responseBandSums c (Ioi T) k).1 ≤ d^q/c.mass) ∧
        Supported x reverse (fun _ k σ => impulseHardGroup c T k σ ∧
          (responseBandSums c (Ioi T) k).1 ≤ d^q/c.mass) ∧
        ((responseRetainedPatchAt patch i).ignoresActive {k | frequency c k ≤ T} →
          Supported x forward (fun _ k σ => patch.value k σ i) ∧
          Supported x reverse (fun _ k σ => patch.value k σ i)) := by
  obtain ⟨P, hP, hTail⟩ := shifted_impulse_band_missed a S hF hf hr hR hBand hpq hδ hN hK hM
  obtain ⟨d₀, hEventually⟩ := eventually_atTop.mp (impulseHardThreshold_eventually c hC hr hR hp hq)
  refine ⟨P, hP, max 1 d₀, le_max_left _ _, ?_⟩
  intro L b t hL hb ht B v i d T E w U forward reverse hd hLd hShift
  obtain ⟨hd₁, hLow, hHigh, hInput, hMargin, hAnnulus⟩ := hEventually d ((le_max_right _ _).trans hd)
  have hw := responseRetained_hard_group S hF C R₀ patch top order v i hLow hHigh
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hCap : C*d^(2/5 : ℝ) ≤ d^p/c.mass := by
    apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm] using hInput
  have hCapEq : c.mass*(d^p/c.mass) = d^p := by field_simp
  have hShiftCap : 1+L*b^2 ≤ c.mass*(d^p/c.mass) := hCapEq.symm ▸ hShift
  have hwCap : Supported x w (fun _ k _ => (responseBandSums c (Ioi T) k).1 ≤ d^p/c.mass) :=
    fun n => (hw n).mono (fun _ hk σ hσ => (hk σ hσ).2.1.trans hCap)
  obtain ⟨hForward, hReverse⟩ := hTail hL hb ht hd₁ hLd B (measurableSet_Ioi (a := T))
    (fun k hk => not_lt.mpr (hAnnulus L hL k hk)) hShiftCap hCapEq.le hwCap
  have hwGroup : Supported x w (fun _ k σ => impulseHardGroup c T k σ) :=
    fun n => (hw n).mono (fun _ hk σ hσ => (hk σ hσ).1)
  obtain ⟨hGroupForward, hGroupReverse⟩ := shifted_impulse_hard_group_support a S hF B hr hR
    (zero_lt_one.trans_le hL) hf.1 hBand t (hAnnulus L hL) (D := d^q) hwGroup
  have hErrorForward : U w - forward = E.P (Ioi (d^q)) (U w) :=
    impulseOutside_cut_error S c measurableSet_Ioi (d^q) (U w)
  have hErrorReverse : U.symm w - reverse = E.P (Ioi (d^q)) (U.symm w) :=
    impulseOutside_cut_error S c measurableSet_Ioi (d^q) (U.symm w)
  refine ⟨?_, ?_, hMargin, hGroupForward, hGroupReverse, ?_⟩
  · rwa [hErrorForward]
  · rwa [hErrorReverse]
  · intro hPatch
    let A := responseRetainedPatchAt patch i
    have hwPatch : Supported x w (fun _ k σ => A.value k σ ∈ ({True} : Set Prop)) := fun n =>
      (hw n).mono (fun _ hk σ hσ => propext (iff_true_intro (hk σ hσ).2.2))
    obtain ⟨hPatchForward, hPatchReverse⟩ := shifted_impulse_hard_patch_support a S hF B hr hR
      (zero_lt_one.trans_le hL) hf.1 hBand t (hAnnulus L hL) A hPatch (measurableSet_singleton True)
      (measurableSet_Iic (a := d^q)) hwPatch
    exact ⟨fun n => (hPatchForward n).mono (fun _ hk σ hσ => (Iff.of_eq (hk σ hσ)).mpr trivial),
      fun n => (hPatchReverse n).mono (fun _ hk σ hσ => (Iff.of_eq (hk σ hσ)).mpr trivial)⟩

end Retained
end QG.Scalar.Dynamics.Radiation
