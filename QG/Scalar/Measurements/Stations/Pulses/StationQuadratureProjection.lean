import QG.Canonical.StationFlags
import QG.Boson.AmpSpace
import QG.Scalar.Fields.Operators.Continuity

/-! The symplectic projection onto the returned station axes. -/

noncomputable section

open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Scalar.Fields

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {α : Type}

/-- The coordinate of an ordinary amplitude in the finite returned
symplectic plane. Its position coefficient pairs with momentum. -/
def stationReturnedCoeff (g : AxisIndex α → Amp) (f : Amp) (j : AxisIndex α) : ℝ :=
  if j.2 then 2 * (pairAmp (g (j.1,false)) f).im else -2 * (pairAmp (g (j.1,true)) f).im

/-- The ordinary amplitude left after subtracting the selected plane. -/
def stationReturnedResidual [Fintype α] (g : AxisIndex α → Amp) (f : Amp) : Amp :=
  f - ∑ i, (stationReturnedCoeff g f (i,false) • g (i,false) +
    stationReturnedCoeff g f (i,true) • g (i,true))

private theorem stationPairSum (s : Finset α) (f : α → Amp) (h : ∀ i ∈ s, Amplitude (f i))
    {u : Amp} (hu : Amplitude u) :
    Amplitude (∑ i ∈ s, f i) ∧ (pairAmp u (∑ i ∈ s, f i)).im = ∑ i ∈ s, (pairAmp u (f i)).im := by
  induction s using Finset.induction_on with
  | empty => simp [pairAmp, zero_amplitude]
  | @insert i s hi ih =>
    have hf := h i (Finset.mem_insert_self i s)
    obtain ⟨hA,hP⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨amplitude_add hf hA, by rw [pair_add_right hf hA hu, Complex.add_im, hP]⟩

private theorem stationPairIm_real (a : ℝ) (f g : Amp) :
    (pairAmp f (a • g)).im = a * (pairAmp f g).im := by
  change (pairAmp f ((a : ℂ) • g)).im = _
  rw [pair_smul_right]
  simp [Complex.mul_im]

/-- The literal residual is valid and symplectically orthogonal to every
selected position and momentum line, including for an empty list. -/
theorem stationReturnedResidual_orthogonal [Fintype α] (g : AxisIndex α → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    {f : Amp} (hf : Amplitude f) :
    Amplitude (stationReturnedResidual g f) ∧
      ∀ j, (pairAmp (g j) (stationReturnedResidual g f)).im = 0 := by
  let d := stationReturnedCoeff g f
  let h (i : α) := d (i,false) • g (i,false) + d (i,true) • g (i,true)
  have hq (i : α) := (hg.1 i).1
  have hp (i : α) := (hg.1 i).2
  have hAmp (i : α) : Amplitude (h i) :=
    amplitude_add (line_valid (hq i) _) (line_valid (hp i) _)
  have hsplit (u : Amp) (hu : Amplitude u) (i : α) :
      (pairAmp u (h i)).im =
        d (i,false) * (pairAmp u (g (i,false))).im +
        d (i,true) * (pairAmp u (g (i,true))).im := by
    rw [show h i = _ by rfl, pair_add_right (line_valid (hq i) _) (line_valid (hp i) _) hu,
      Complex.add_im, stationPairIm_real, stationPairIm_real]
  have hPQ (i j : α) :
      2 * (pairAmp (g (i,true)) (g (j,false))).im = -(if i = j then 1 else 0) := by
    rw [← pair_conj]
    simp only [Complex.conj_im]
    rw [mul_neg, (hg.2 j i).2.2]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hProj (j : AxisIndex α) (hj : Amplitude (g j)) :
      (pairAmp (g j) (∑ i, h i)).im = (pairAmp (g j) f).im := by
    rw [(stationPairSum Finset.univ h (fun i _ => hAmp i) hj).2]
    rcases j with ⟨j,_|_⟩
    · have hTerm (i : α) :
          (pairAmp (g (j,false)) (h i)).im =
            if i = j then (pairAmp (g (j,false)) f).im else 0 := by
        rw [hsplit _ (hq j), (hg.2 j i).1, mul_zero, zero_add]
        have hcross := (hg.2 j i).2.2
        by_cases hi : i = j
        · subst i
          simp only [ite_true] at hcross ⊢
          change (2 * (pairAmp (g (j,false)) f).im) * _ = _
          rw [show (pairAmp (g (j,false)) (g (j,true))).im = 1/2 by linarith]
          ring
        · have hj' := Ne.symm hi
          simp only [hj', hi, ite_false] at hcross ⊢
          rw [show (pairAmp (g (j,false)) (g (i,true))).im = 0 by linarith, mul_zero]
      simp_rw [hTerm]
      simp
    · have hTerm (i : α) :
          (pairAmp (g (j,true)) (h i)).im =
            if i = j then (pairAmp (g (j,true)) f).im else 0 := by
        rw [hsplit _ (hp j), (hg.2 j i).2.1, mul_zero, add_zero]
        have hcross := hPQ j i
        by_cases hi : i = j
        · subst i
          simp only [ite_true] at hcross ⊢
          change (-2 * (pairAmp (g (j,true)) f).im) * _ = _
          rw [show (pairAmp (g (j,true)) (g (j,false))).im = -(1/2) by linarith]
          ring
        · have hj' := Ne.symm hi
          simp only [hj', hi, ite_false, neg_zero] at hcross ⊢
          rw [show (pairAmp (g (j,true)) (g (i,false))).im = 0 by linarith, mul_zero]
      simp_rw [hTerm]
      simp
  have hSum : Amplitude (∑ i, h i) := (stationPairSum Finset.univ h (fun i _ => hAmp i) hf).1
  refine ⟨amplitude_sub hf hSum, fun j => ?_⟩
  have hj : Amplitude (g j) := by
    rcases j with ⟨j,_|_⟩
    · exact hq j
    · exact hp j
  change (pairAmp (g j) (f - ∑ i, h i)).im = 0
  rw [sub_eq_add_neg, pair_add_right hf (amplitude_neg hSum) hj,
    show -(∑ i, h i) = (-1 : ℂ) • (∑ i, h i) by simp,
    pair_smul_right, neg_one_mul, Complex.add_im, Complex.neg_im, hProj j hj, add_neg_cancel]

end QG.Scalar.Measurements.Stations
