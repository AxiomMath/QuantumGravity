import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalizedFourier

/-! The ordinary real slots for a complex tensor and its reflected companion. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ComplexConjugate SchwartzMap

set_option autoImplicit false

open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

/-- Fourier transform of the complex modulated tensor before reflection. -/
def pilotGrazingSpectrum (N q : ℕ) (K : ℝ) (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) : Amp :=
  let l := Real.sqrt K
  fun k => Sum.elim (fun d =>
    ((l⁻¹ ^ 3 : ℝ) : ℂ) * (N:ℂ)^q * grazingCarrierPhase (-k) y *
      faceFlatComplexFourier (H d.1 d.2) (l⁻¹ • (k-K • p))) (fun _ => 0)

private theorem ordinarySlots_modulate_linear (l : ℝ) (y p : Space3)
    (a b : ℂ) (f g : 𝓢(Space3, ℂ)) (x : Space3) :
    pilotGrazingModulate l y p (a • (f + b • g)) x =
      a * (pilotGrazingModulate l y p f x + b * pilotGrazingModulate l y p g x) := by
  simp only [pilotGrazingModulate, smul_apply, add_apply, smul_eq_mul]
  ring

private theorem ordinarySlots_spectrum_linear (N q : ℕ) (K : ℝ) (y p : Space3)
    (a b : ℂ) (F G : Axis → Axis → 𝓢(Space3, ℂ)) (k : Space3) (i j : Axis) :
    pilotGrazingSpectrum N q K y p (fun i j => a • (F i j + b • G i j)) k (tt i j) =
      a * (pilotGrazingSpectrum N q K y p F k (tt i j) +
        b * pilotGrazingSpectrum N q K y p G k (tt i j)) := by
  simp only [pilotGrazingSpectrum, tt, Sum.elim_inl, ← grazingComplexFourier_eq_faceFlat,
    map_smul, map_add, smul_apply, add_apply, smul_eq_mul]
  ring

private theorem ordinarySlots_odd_linear {l : ℝ} {y p : Space3} {F G : Axis → Axis → 𝓢(Space3, ℂ)}
    (hF : PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (F i j)))
    (hG : PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (G i j))) (a b : ℂ) :
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (a • (F i j + b • G i j))) := by
  have h := (hF.sub (hG.mul (-b))).mul a
  have hLinear : (fun i j => pilotGrazingModulate l y p (a • (F i j + b • G i j))) =
      fun i j x => a * (pilotGrazingModulate l y p (F i j) x +
        b * pilotGrazingModulate l y p (G i j) x) :=
    funext fun i => funext fun j => funext (ordinarySlots_modulate_linear l y p a b (F i j) (G i j))
  rw [hLinear]
  simpa only [neg_mul, sub_neg_eq_add] using h

theorem pilotGrazingOrdinarySlots (c : Constants) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ (q N : ℕ) (K : ℝ) (y p : Space3),
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, H s i j ∈ U) →
    (∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H s i j))) →
    ∃ G : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s i j, G s i j ∈ V) ∧
    (∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (G s i j))) ∧
    let A := fun s => weightedAmp (pilotGrazingSlotSpectrum N q K y p (G s)) (fun k => Real.sqrt ‖k‖)
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    toEnergy c (m false + realMate (m true)) = (Real.sqrt 2 : ℂ)⁻¹ • (A false + Complex.I • A true) := by
  let r := Real.sqrt (2*c.hbar)
  let F₀ (fg : 𝓢(Space3, ℂ) × 𝓢(Space3, ℂ)) := (r:ℂ) • (fg.1 + fg.2)
  let F₁ (fg : 𝓢(Space3, ℂ) × 𝓢(Space3, ℂ)) := (-Complex.I * (r:ℂ)) • (fg.1 - fg.2)
  have hF₀ : Continuous F₀ := (continuous_fst.add continuous_snd).const_smul (r:ℂ)
  have hF₁ : Continuous F₁ := (continuous_fst.sub continuous_snd).const_smul (-Complex.I * (r:ℂ))
  refine ⟨F₀ '' (U ×ˢ U) ∪ F₁ '' (U ×ˢ U),
    ((hU.prod hU).image hF₀).union ((hU.prod hU).image hF₁), ?_⟩
  intro q N K y p H hH hOdd
  let G : Bool → Axis → Axis → 𝓢(Space3, ℂ) :=
    fun s i j => if s then F₁ (H false i j, H true i j) else F₀ (H false i j, H true i j)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro s i j
    cases s
    · exact Or.inl ⟨(H false i j, H true i j), ⟨hH false i j, hH true i j⟩, rfl⟩
    · exact Or.inr ⟨(H false i j, H true i j), ⟨hH false i j, hH true i j⟩, rfl⟩
  · intro s
    cases s
    · simpa only [G, F₀, Bool.false_eq_true, ite_false, one_smul] using
        ordinarySlots_odd_linear (hOdd false) (hOdd true) (r:ℂ) 1
    · simpa only [G, F₁, ite_true, neg_smul, one_smul, sub_eq_add_neg] using
        ordinarySlots_odd_linear (hOdd false) (hOdd true) (-Complex.I * (r:ℂ)) (-1)
  intro A m
  have hEven (k : Space3) (i j : Axis) :
      pilotGrazingSpectrum N q K y p (G false) k (tt i j) =
        (r:ℂ) * (m false k (tt i j) + m true k (tt i j)) := by
    simpa only [G, F₀, Bool.false_eq_true, ite_false, one_smul, one_mul, m] using
      ordinarySlots_spectrum_linear N q K y p (r:ℂ) 1 (H false) (H true) k i j
  have hOddSpectrum (k : Space3) (i j : Axis) :
      pilotGrazingSpectrum N q K y p (G true) k (tt i j) =
        (-Complex.I * (r:ℂ)) * (m false k (tt i j) - m true k (tt i j)) := by
    simpa only [G, F₁, ite_true, neg_smul, one_smul, sub_eq_add_neg, neg_mul, one_mul, m] using
      ordinarySlots_spectrum_linear N q K y p (-Complex.I * (r:ℂ)) (-1) (H false) (H true) k i j
  have hSlot (s : Bool) (k : Space3) (i j : Axis) :
      A s k (tt i j) = (Real.sqrt ‖k‖ : ℂ) *
        ((pilotGrazingSpectrum N q K y p (G s) k (tt i j) +
          conj (pilotGrazingSpectrum N q K y p (G s) (-k) (tt i j)))/2) := by
    simp only [A, weightedAmp, Pi.smul_apply, Complex.real_smul, pilotGrazingSlotSpectrum,
      pilotGrazingSpectrum, tt, Sum.elim_inl]
  funext k a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change ((Real.sqrt (c.hbar * ‖k‖) : ℝ) : ℂ) *
        (m false k (tt i j) + conj (m true (-k) (tt i j))) =
      (Real.sqrt 2 : ℂ)⁻¹ * (A false k (tt i j) + Complex.I * A true k (tt i j))
    have hTwo : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hScale : ((Real.sqrt (c.hbar * ‖k‖) : ℝ) : ℂ) =
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt ‖k‖ : ℂ) * (r:ℂ) := by
      dsimp only [r]
      rw [Real.sqrt_mul c.quantum.le, Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),
        Complex.ofReal_mul, Complex.ofReal_mul]
      field_simp
    rw [hSlot false, hSlot true, hEven, hEven, hOddSpectrum, hOddSpectrum, hScale]
    simp only [map_mul, map_add, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_neg]
    ring_nf
    simp only [Complex.I_sq, mul_neg, mul_one, neg_mul, add_neg_cancel_right]
    ring
  · change toEnergy c (m false + realMate (m true)) k sc =
      ((Real.sqrt 2 : ℂ)⁻¹ • (A false + Complex.I • A true)) k sc
    simp only [toEnergy, weightedAmp, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
      smul_eq_mul, realMate, m, pilotGrazingSpectrum, A, pilotGrazingSlotSpectrum,
      sc, Sum.elim_inr, map_zero, add_zero, mul_zero]

end QG.Scalar.Measurements.Stations
