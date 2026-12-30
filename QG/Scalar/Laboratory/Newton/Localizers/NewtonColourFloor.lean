import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered

/-! A positive energy floor for both signed colour arcs from either endpoint. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem colour_motion_energy_compare {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {b L t p M A : ℝ} {f : ℝ → Amp} (hL : 0 < L)
    (motion : NewtonColourMotion c s visible stage K H near b L t p M A f)
    {u v : ℝ} (hu : u ∈ uIcc 0 t) (hv : v ∈ uIcc 0 t) :
    normAmp (toEnergy c (f u))^2 / 2 ≤ normAmp (toEnergy c (f v))^2 := by
  have hUpper := (abs_le.mp (motion.2.2 u hu).2.2.2.2.1).2
  have hLower := (abs_le.mp (motion.2.2 v hv).2.2.2.2.1).1
  apply (mul_le_mul_iff_right₀ hL).mp
  rw [← mul_div_assoc]
  linarith only [hUpper, hLower, mul_nonneg hL.le (sq_nonneg (normAmp (toEnergy c (f 0))))]

private theorem colour_motion_floor {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {b b' L t p M A : ℝ} {f : ℝ → Amp}
    (motion : NewtonColourMotion c s visible stage K H near b L t p M A f)
    (hFloor : ∀ u ∈ uIcc 0 t, b' ≤ normAmp (toEnergy c (f u))^2) :
    NewtonColourMotion c s visible stage K H near b' L t p M A f := by
  obtain ⟨hf, hfW, test⟩ := motion
  refine ⟨hf, hfW, ?_⟩
  intro d u hu
  obtain ⟨huW, huE, _, huLoad, huDrift, testU⟩ := test u hu
  exact ⟨huW, huE, hFloor u hu, huLoad, huDrift, testU⟩

/-- Both endpoints of a signed pair have valid energy amplitudes. -/
theorem NewtonColourPair.endpoints {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {rev : Bool} {b L p A D : ℝ} {x y : Amp}
    (pair : NewtonColourPair c s visible stage K H near rev b L p A D x y) :
    Amplitude (toEnergy c x) ∧ Amplitude (toEnergy c y) := by
  let t : ℝ := if rev then -1 else 1
  obtain ⟨f, g, _, _, hx, _, hy, _, _, _, hf, hg⟩ := pair
  rw [← hx, ← hy]
  exact ⟨(hf.2.2 0 left_mem_uIcc).2.1, (hg.2.2 t right_mem_uIcc).2.1⟩

/-- An energy floor at either endpoint gives a quarter of that floor on
both of the original arcs, with the same graph prices. -/
theorem NewtonColourPair.floor {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {rev : Bool} {L p A D : ℝ} {x y : Amp}
    (hL : 0 < L) (pair : NewtonColourPair c s visible stage K H near rev 0 L p A D x y)
    {b : ℝ} (hb : 0 < b) (hEnd : b ≤ normAmp (toEnergy c x)^2 ∨ b ≤ normAmp (toEnergy c y)^2) :
    NewtonColourPair c s visible stage K H near rev (b / 4) L p A D x y := by
  let t : ℝ := if rev then -1 else 1
  obtain ⟨f, g, M, N, hx, join, hy, hM, hN, price, hf, hg⟩ := pair
  have hQuarter : b / 4 ≤ b / 2 := by linarith only [hb]
  have floors : (∀ u ∈ uIcc 0 t, b / 4 ≤ normAmp (toEnergy c (f u))^2) ∧
      (∀ u ∈ uIcc 0 t, b / 4 ≤ normAmp (toEnergy c (g u))^2) := by
    rcases hEnd with hStart | hLast
    · have hFirst {u : ℝ} (hu : u ∈ uIcc 0 t) : b / 2 ≤ normAmp (toEnergy c (f u))^2 := by
        have h := colour_motion_energy_compare hL hf left_mem_uIcc hu
        rw [hx] at h
        linarith only [hStart, h]
      refine ⟨fun u hu => hQuarter.trans (hFirst hu), ?_⟩
      intro u hu
      have h := colour_motion_energy_compare hL hg left_mem_uIcc hu
      rw [← join] at h
      linarith only [hFirst right_mem_uIcc, h]
    · have hSecond {u : ℝ} (hu : u ∈ uIcc 0 t) : b / 2 ≤ normAmp (toEnergy c (g u))^2 := by
        have h := colour_motion_energy_compare hL hg right_mem_uIcc hu
        rw [hy] at h
        linarith only [hLast, h]
      refine ⟨?_, fun u hu => hQuarter.trans (hSecond hu)⟩
      intro u hu
      have h := colour_motion_energy_compare hL hf right_mem_uIcc hu
      rw [join] at h
      linarith only [hSecond left_mem_uIcc, h]
  exact ⟨f, g, M, N, hx, join, hy, hM, hN, price,
    colour_motion_floor hf floors.1, colour_motion_floor hg floors.2⟩

end QG.Scalar.Laboratory
