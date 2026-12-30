import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns
import QG.Scalar.Integration.Splitting.RegisteredOuterWord

/-! Composition in the two actual orders of the registered outer word. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness QG.Canonical
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Anchor Slow outerWord outerWord_apply outerWord_inverse)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def ShiftOuterFillingPropagation (c : Constants) (H : ℝ) (U : Unitary completedHilbert completedHilbert)
    (energyGrowth bandGrowth : ℝ) : Prop :=
  ∀ {C ρ θ θ' α β N : ℝ}, 1 ≤ C → 0 ≤ ρ → ρ < θ/10 → 0 < θ → θ < θ' → θ' < 1/10000 →
    24/100 ≤ α → α ≤ 247/1000 → 143/1000 ≤ β → β ≤ 15/100 → 0 ≤ N →
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ sign : Bool,
      ShiftOuterStep c H (if sign then U else U.symm) (K*d^(-N))
        (ShiftOuterFilling c C C d ρ θ' α β)
        (ShiftOuterFilling c (energyGrowth*C) (bandGrowth*C) d ρ θ α β)

def ShiftOuterHardPropagation (c : Constants) (H : ℝ)
    (U : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ {C C₀ θ θ' N : ℝ}, 1 ≤ C → 1 ≤ C₀ → 0 < θ → θ < θ' → θ' < 1/10000 → 0 ≤ N →
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ sign : Bool,
      ShiftOuterStep c H (if sign then U else U.symm) (K*d^(-N))
        (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ)

def ShiftOuterPropagation (c : Constants) (H : ℝ)
    (U : Unitary completedHilbert completedHilbert) : Prop :=
  ShiftOuterFillingPropagation c H U 81 81 ∧ ShiftOuterHardPropagation c H U

/-- Both shell estimates can use one error constant and one scale floor. -/
theorem ShiftOuterPropagation.joint {c : Constants} {H : ℝ}
    {U : Unitary completedHilbert completedHilbert} (h : ShiftOuterPropagation c H U) :
    ∀ {C C₀ ρ θ θ' α β N : ℝ}, 1 ≤ C → 1 ≤ C₀ → 0 ≤ ρ → ρ < θ/10 →
    0 < θ → θ < θ' → θ' < 1/10000 →
    24/100 ≤ α → α ≤ 247/1000 → 143/1000 ≤ β → β ≤ 15/100 → 0 ≤ N →
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ sign : Bool,
      ShiftOuterStep c H (if sign then U else U.symm) (K*d^(-N))
        (ShiftOuterFilling c C C d ρ θ' α β) (ShiftOuterFilling c (81*C) (81*C) d ρ θ α β) ∧
      ShiftOuterStep c H (if sign then U else U.symm) (K*d^(-N))
        (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ) := by
  intro C C₀ ρ θ θ' α β N hC hC₀ hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hN
  obtain ⟨F, hF, hf⟩ := h.1 hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hN
  obtain ⟨G, hG, hg⟩ := h.2 hC hC₀ hθ hGap hθ' hN
  refine ⟨F+G, add_nonneg hF hG, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hf, hg] with d hd hf hg sign
  have hdN : 0 ≤ d^(-N) := Real.rpow_nonneg hd _
  exact ⟨(hf sign).error_mono (mul_le_mul_of_nonneg_right (by linarith) hdN),
    (hg sign).error_mono (mul_le_mul_of_nonneg_right (by linarith) hdN)⟩

theorem ShiftOuterHardPropagation.threshold {c : Constants} {H H' : ℝ}
    {U : Unitary completedHilbert completedHilbert}
    (h : ShiftOuterHardPropagation c H U) (hH : H ≤ H') : ShiftOuterHardPropagation c H' U := by
  intro C C₀ θ θ' N hC hC₀ hθ hGap hθ' hN
  obtain ⟨K, hK, h⟩ := h hC hC₀ hθ hGap hθ' hN
  exact ⟨K, hK, h.mono fun _ hd sign => (hd sign).threshold hH⟩

private theorem outer_two_errors {K K₁ K₂ d N : ℝ} (hd : 0 < d) (h : K₁+K₂ ≤ K) :
    K₁*d^(-N)+K₂*d^(-N) ≤ K*d^(-N) := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd.le _)

private theorem outer_three_errors {K K₁ K₂ K₃ d N : ℝ} (hd : 0 < d) (h : K₁+K₂+K₃ ≤ K) :
    K₁*d^(-N)+K₂*d^(-N)+K₃*d^(-N) ≤ K*d^(-N) := by
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd.le _)

variable {c : Constants} {x : Realized c} {W : Windows} {a : ℝ} {m : ℕ} {B H : ℝ}
    {F K G : ℕ → Op completedHilbert}
    {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)}

private theorem shift_outer_carrier_fixed
    (A : CellRegion.Data x W a m) {C C₀ ρ θ : ℝ} (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀)
    (hρ : 0 ≤ ρ) (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ v : completedHilbert.E, ShiftShellColumn c C C₀ d ρ θ v →
      ∀ {U V : Unitary completedHilbert completedHilbert},
        Anchor c W A.carrierStart F U → Slow c W A.carrierStart B K G V →
        (U v = v ∧ U.symm v = v) ∧ (V v = v ∧ V.symm v = v) := by
  filter_upwards [shifted_shell_carrier_exclusions c W A.stage_min A.profiles A.a_pos
    A.carrierStart m hC hC₀ hρ hρθ hθ hθ'] with d hMiss v hv U V hU hV
  have hFix := (shifted_shell_occupied_fixes W A.carrierStart hv
    (fun k σ h => (hMiss k σ h).1)).2
  exact ⟨hFix U hU.sandwich, hFix V hV.sandwich⟩

theorem sharp_shift_shell_outer_filling_compose
    (A : CellRegion.Data x W a m)
    (hSa : Anchor c W A.carrierStart F Sa.map) (hSs : Slow c W A.carrierStart B K G Ss.map)
    {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ} {scale : ℝ} {ha : 0 < scale}
    {L : ℕ → Op completedHilbert} {first : ℕ}
    (hR : Installed D c s stage ha L B first R.map) (hB : 0 < B)
    (h₀ : ShiftOuterFillingPropagation c H U₀.map 9 1)
    (hg : ShiftOuterFillingPropagation c H Ug.map 9 1) :
    ShiftOuterFillingPropagation c H (outerWord U₀ Ug Sa Ss R).map 81 81 := by
  intro C ρ θ θ' α β N hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hN
  let t := (θ+θ')/2
  have ht : θ < t := by dsimp only [t]; linarith
  have ht' : t < θ' := by dsimp only [t]; linarith
  have ht₀ : 0 < t := hθ.trans ht
  have ht₁ : t < 1/10000 := ht'.trans hθ'
  have hρt : ρ < t/10 := by linarith
  have hC9 : 1 ≤ 9*C := by linarith
  have hC81 : 1 ≤ 81*C := by linarith
  obtain ⟨K₀, hK₀, hs₀⟩ := h₀ (α := α) (β := β) (N := N)
    hC hρ hρt ht₀ ht' hθ' hα₁ hα₂ hβ₁ hβ₂ hN
  obtain ⟨K₁, hK₁, hsg⟩ := hg (α := α) (β := β) (N := N)
    hC9 hρ hρθ hθ ht ht₁ hα₁ hα₂ hβ₁ hβ₂ hN
  obtain ⟨J₀, hJ₀, ht₀'⟩ := hg (α := α) (β := β) (N := N)
    hC hρ hρt ht₀ ht' hθ' hα₁ hα₂ hβ₁ hβ₂ hN
  obtain ⟨J₁, hJ₁, ht₁'⟩ := h₀ (α := α) (β := β) (N := N)
    hC9 hρ hρθ hθ ht ht₁ hα₁ hα₂ hβ₁ hβ₂ hN
  refine ⟨K₀+K₁+J₀+J₁, by positivity, ?_⟩
  have hc₁ := shift_outer_carrier_fixed (F := F) (K := K) (G := G) (B := B) A hC (C₀ := 1) le_rfl hρ
    (show ρ < θ'/10 by linarith) (hθ.trans hGap) hθ'
  have hc₂ := shift_outer_carrier_fixed (F := F) (K := K) (G := G) (B := B) A hC81 (C₀ := 1) le_rfl hρ hρθ hθ (hGap.trans hθ')
  have hr₁ := sharp_shift_shell_conversion hR hB hC hα₁ hα₂ hβ₁ hβ₂ hρ
    (show ρ < θ'/10 by linarith) (hθ.trans hGap) hθ'
  have hr₂ := sharp_shift_shell_conversion hR hB hC81 hα₁ hα₂ hβ₁ hβ₂ hρ hρθ hθ (hGap.trans hθ')
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs₀, hsg, ht₀', ht₁', hc₁, hc₂, hr₁, hr₂]
    with d hd hs₀ hsg ht₀' ht₁' hc₁ hc₂ hr₁ hr₂ sign
  have hd₀ := zero_lt_one.trans_le hd
  let P₁ := ShiftOuterFilling c C C d ρ θ' α β
  let P₂ := ShiftOuterFilling c (9*C) C d ρ t α β
  let P₂' := ShiftOuterFilling c (9*C) (9*C) d ρ t α β
  let P₃ := ShiftOuterFilling c (81*C) (81*C) d ρ θ α β
  have hMid (v) (hv : P₂ v) : P₂' v :=
    shiftOuterFilling_mono hd₀ (by positivity) (zero_lt_one.trans_le hC) le_rfl (by linarith) hv
  have hLast (v) (hv : ShiftOuterFilling c (9*(9*C)) (1*(9*C)) d ρ θ α β v) : P₃ v :=
    shiftOuterFilling_mono hd₀ (by positivity) (by positivity) (by ring_nf; rfl) (by linarith) hv
  have hA₁ (v) (hv : P₁ v) := hc₁ v
    (shiftOuterFilling_carrier hd (zero_lt_one.trans_le hC) hα₂ hβ₁ hv) hSa hSs
  have hA₂ (v) (hv : P₃ v) := hc₂ v
    (shiftOuterFilling_carrier hd (zero_lt_one.trans_le hC81) hα₂ hβ₁ hv) hSa hSs
  cases sign
  · have hFirst : ShiftOuterStep c H Ug.map.symm (J₀*d^(-N)) P₁ P₂ := by
      have h := ht₀' false
      rw [one_mul] at h
      exact h
    have hSecond := ((ht₁' true).from_stronger hMid).to_weaker hLast
    have h := hFirst.trans (V := U₀.map) hSecond (by positivity)
    have h := ((h.fixed_before (V := Ss.map) (fun v hv => (hA₁ v hv).2.1)).fixed_before
      (V := Sa.map) (fun v hv => (hA₁ v hv).1.1)).fixed_before (V := R.map) (fun v hv => (hr₁ v hv).1)
    have he : J₀*d^(-N)+J₁*d^(-N) ≤ (K₀+K₁+J₀+J₁)*d^(-N) :=
      outer_two_errors hd₀ (by linarith)
    change ShiftOuterStep c H (outerWord U₀ Ug Sa Ss R).map.symm ((K₀+K₁+J₀+J₁)*d^(-N)) P₁ P₃
    intro v hv
    obtain ⟨y, hn, he', hy, hTT⟩ := (h.error_mono he) v hv
    refine ⟨y, hn, ?_, hy, hTT⟩
    rw [outerWord_inverse]
    exact he'
  · have hFirst : ShiftOuterStep c H U₀.map.symm (K₀*d^(-N)) P₁ P₂ := by
      have h := hs₀ false
      rw [one_mul] at h
      exact h
    have hSecond := ((hsg true).from_stronger hMid).to_weaker hLast
    have h := hFirst.trans (V := Ug.map) hSecond (by positivity)
    have h := ((h.fixed_after (V := Ss.map.symm) (fun v hv => (hA₂ v hv).2.2)).fixed_after
      (V := Sa.map.symm) (fun v hv => (hA₂ v hv).1.2)).fixed_after (V := R.map.symm) (fun v hv => (hr₂ v hv).2)
    have he : K₀*d^(-N)+K₁*d^(-N) ≤ (K₀+K₁+J₀+J₁)*d^(-N) :=
      outer_two_errors hd₀ (by linarith)
    change ShiftOuterStep c H (outerWord U₀ Ug Sa Ss R).map ((K₀+K₁+J₀+J₁)*d^(-N)) P₁ P₃
    intro v hv
    obtain ⟨y, hn, he', hy, hTT⟩ := (h.error_mono he) v hv
    refine ⟨y, hn, ?_, hy, hTT⟩
    rw [outerWord_apply]
    exact he'

theorem sharp_shift_shell_outer_hard_compose
    (A : CellRegion.Data x W a m)
    (hSa : Anchor c W A.carrierStart F Sa.map) (hSs : Slow c W A.carrierStart B K G Ss.map)
    (h₀ : ShiftOuterHardPropagation c H U₀.map)
    (hg : ShiftOuterHardPropagation c H Ug.map)
    (hR : ShiftOuterHardPropagation c H R.map) :
    ShiftOuterHardPropagation c H (outerWord U₀ Ug Sa Ss R).map := by
  intro C C₀ θ θ' N hC hC₀ hθ hGap hθ' hN
  let t₁ := (2*θ'+θ)/3
  let t₂ := (θ'+2*θ)/3
  have h₁ : θ < t₂ := by dsimp only [t₂]; linarith
  have h₂ : t₂ < t₁ := by dsimp only [t₁,t₂]; linarith
  have h₃ : t₁ < θ' := by dsimp only [t₁]; linarith
  have ht₂ := hθ.trans h₁
  have ht₁ := ht₂.trans h₂
  have ht₁' := h₃.trans hθ'
  have ht₂' := h₂.trans ht₁'
  obtain ⟨K₀, hK₀, hs₀⟩ := h₀ (N := N) hC hC₀ ht₁ h₃ hθ' hN
  obtain ⟨K₁, hK₁, hsg⟩ := hg (N := N) hC hC₀ ht₂ h₂ ht₁' hN
  obtain ⟨K₂, hK₂, hsR⟩ := hR (N := N) hC hC₀ hθ h₁ ht₂' hN
  obtain ⟨J₀, hJ₀, htR⟩ := hR (N := N) hC hC₀ ht₁ h₃ hθ' hN
  obtain ⟨J₂, hJ₂, ht₀⟩ := h₀ (N := N) hC hC₀ hθ h₁ ht₂' hN
  refine ⟨K₀+K₁+K₂+J₀+J₂, by positivity, ?_⟩
  have hc₁ := shift_outer_carrier_fixed (F := F) (K := K) (G := G) (B := B) A hC hC₀ (ρ := 0) le_rfl
    (show 0 < t₁/10 by positivity) ht₁ ht₁'
  have hc₂ := shift_outer_carrier_fixed (F := F) (K := K) (G := G) (B := B) A hC hC₀ (ρ := 0) le_rfl
    (show 0 < t₂/10 by positivity) ht₂ ht₂'
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs₀, hsg, hsR, htR, ht₀, hc₁, hc₂]
    with d hd hs₀ hsg hsR htR ht₀ hc₁ hc₂ sign
  have hd₀ := zero_lt_one.trans_le hd
  have hA₁ (v) (hv : ShiftOuterHard c C C₀ d t₁ v) := hc₁ v (shiftOuterHard_carrier hv) hSa hSs
  have hA₂ (v) (hv : ShiftOuterHard c C C₀ d t₂ v) := hc₂ v (shiftOuterHard_carrier hv) hSa hSs
  cases sign
  · have h := ((htR true).fixed_after (V := Sa.map) (fun v hv => (hA₁ v hv).1.1)).fixed_after
      (V := Ss.map) (fun v hv => (hA₁ v hv).2.1)
    have h := (h.trans (V := Ug.map.symm) (hsg false) (by positivity)).trans
      (V := U₀.map) (ht₀ true) (by positivity)
    have he : J₀*d^(-N)+K₁*d^(-N)+J₂*d^(-N) ≤ (K₀+K₁+K₂+J₀+J₂)*d^(-N) :=
      outer_three_errors hd₀ (by linarith)
    change ShiftOuterStep c H (outerWord U₀ Ug Sa Ss R).map.symm ((K₀+K₁+K₂+J₀+J₂)*d^(-N)) (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ)
    intro v hv
    obtain ⟨y, hn, he', hy, hTT⟩ := (h.error_mono he) v hv
    refine ⟨y, hn, ?_, hy, hTT⟩
    rw [outerWord_inverse]
    exact he'
  · have h := (hs₀ false).trans (V := Ug.map) (hsg true) (by positivity)
    have h := ((h.fixed_after (V := Ss.map.symm) (fun v hv => (hA₂ v hv).2.2)).fixed_after
      (V := Sa.map.symm) (fun v hv => (hA₂ v hv).1.2)).trans (V := R.map.symm) (hsR false) (by positivity)
    have he : K₀*d^(-N)+K₁*d^(-N)+K₂*d^(-N) ≤ (K₀+K₁+K₂+J₀+J₂)*d^(-N) :=
      outer_three_errors hd₀ (by linarith)
    change ShiftOuterStep c H (outerWord U₀ Ug Sa Ss R).map ((K₀+K₁+K₂+J₀+J₂)*d^(-N)) (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ)
    intro v hv
    obtain ⟨y, hn, he', hy, hTT⟩ := (h.error_mono he) v hv
    refine ⟨y, hn, ?_, hy, hTT⟩
    rw [outerWord_apply]
    exact he'

end QG.Scalar.Dynamics.Radiation
