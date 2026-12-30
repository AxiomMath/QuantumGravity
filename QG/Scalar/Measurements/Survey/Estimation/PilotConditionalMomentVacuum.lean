import QG.Scalar.Measurements.Survey.Estimation.PilotConditionalMoment
import QG.Scalar.Measurements.Survey.Estimation.PilotChordMomentVacuum

/-! The ordinary vacuum chord estimate supplies the marginal observation
moments on the same canonical conditional law. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.Scalar.Laboratory.NativePilotTree (histories)
open QG.Scalar.Laboratory.PilotChordInverse (divisor)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {S : History → Tangent} {T : PilotPlan w P N L C}

/-- A normalized conditional residue law turns the even chord bound
of order 2p into the chord bound of order p. -/
theorem pilot_conditional_chord_of_even (W : PilotCyclicKernel T) (β : P.box)
    (i : Fin 6) (r : ↥(histories T i.val)) (p : ℕ) {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t)
    (h : (∑ m : Fin (T.arms i r.val).P,
      W.weight i r.val m.val * (pilotConditionalChord S T β i r.val m.val)^(2*p)) ≤ B * t^(2*p)) :
    (∑ m : Fin (T.arms i r.val).P,
      W.weight i r.val m.val * (pilotConditionalChord S T β i r.val m.val)^p) ≤
      Real.sqrt B * t^p := by
  let v (m : Fin (T.arms i r.val).P) := pilotConditionalChord S T β i r.val m.val
  let q (m : Fin (T.arms i r.val).P) := W.weight i r.val m.val
  have hq (m : Fin (T.arms i r.val).P) : 0 ≤ q m := W.nonneg i r m.val m.isLt
  have hv (m : Fin (T.arms i r.val).P) : 0 ≤ v m := norm_nonneg _
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := q) (g := fun m => q m * (v m)^(2*p)) (r := fun m => q m * (v m)^p)
    (fun m _ => hq m) (fun m _ => mul_nonneg (hq m) (pow_nonneg (hv m) _))
    (fun m _ => by rw [mul_pow, ← pow_mul, Nat.mul_comm p 2, pow_two, mul_assoc])
  have hs' : (∑ m, q m * (v m)^p)^2 ≤ ∑ m, q m * (v m)^(2*p) := by
    simpa only [q, W.normalized, one_mul] using hs
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun m _ => mul_nonneg (hq m) (pow_nonneg (hv m) _)))
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg ht _))).mp
  rw [mul_pow, Real.sq_sqrt hB, ← pow_mul, Nat.mul_comm p 2]
  exact hs'.trans h

/-- At any native parent the literal ideal arm branch supplies the
single-observation bound, including its exact divisor. The constant
and threshold are fixed by the smooth sample and the order. -/
theorem pilot_conditional_vacuum_moment (W : PilotCyclicKernel T) (S : History → Tangent) (β : P.box)
    (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f) (hs : tsupport f ⊆ Set.Ioo 0 1)
    (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ P₀ : ℕ, ∀ i (r : ↥(histories T i.val)),
      let a := T.arms i r.val
      P₀ ≤ a.P → a.sample = f → ∀ (V : Sectors x.H) {d : Amp}, Amplitude d →
      ∀ {A : Spectrum x.H}, Stone A (fun t => V.displacement (t • d)) →
      ∀ (v : x.H.E) (U : Unitary x.H x.H),
        (∀ m, a.U m (L * a.stop) v =
          cis (-(m.val : ℝ) * Canonical.Stations.phase S P a β.val) •
            U (V.displacement (Real.sqrt m.val • d) V.vac)) →
        (∀ m : Fin a.P, W.weight i r.val m.val = ‖a.branch m.val v‖^2) →
        (∑ m : Fin a.P, W.weight i r.val m.val * (pilotConditionalChord S T β i r.val m.val)^p) ≤
          B * (((a.P : ℝ)⁻¹ + normAmp d / Real.sqrt a.P) / |divisor T r.val i|)^p := by
  obtain ⟨B, hB, P₀, hVac⟩ := pilot_arm_vacuum_chord_moment (w := w) (L := L) f hf hs hne p
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, P₀, ?_⟩
  intro i r
  dsimp only
  intro hP hf' V d hd A hA v U hU hW
  let a := T.arms i r.val
  let t := (a.P : ℝ)⁻¹ + normAmp d / Real.sqrt a.P
  let Φ := Canonical.Stations.phase S P a β.val
  have hVac' := hVac a hP hf' V hd hA v U Φ hU
  have ht : 0 ≤ t := by
    dsimp only [t, normAmp]
    positivity
  apply pilot_conditional_chord_of_even W (S := S) β i r p hB (div_nonneg ht (abs_nonneg _))
  have he (m : Fin a.P) :
      pilotConditionalChord S T β i r.val m.val =
        ‖pilotCyclicOutcome m - cis (-Φ)‖ / |divisor T r.val i| := by
    simp only [pilotConditionalChord, pilotCyclicOutcome, Φ, a, norm_div, Complex.norm_real,
      Real.norm_eq_abs]
  simp_rw [he, hW, div_pow, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
  simpa only [mul_comm] using hVac'

end QG.Scalar.Measurements.Stations
