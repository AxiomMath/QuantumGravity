import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedInverse

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open _root_.QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false

/-- The exact history label in the coordinates at the end of prefix `i`. -/
def suffixLabel (T : History → Tangent) (h : ℕ → History) (i n : ℕ) (f : Amp) : Amp :=
  (T ((h n).take i)).direct ((T (h n)).inverse f)

/-- Single-wait inverse errors tending to zero give convergence of the finite fitted pullback. -/
theorem signedPull_tendsto {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (T : History → Tangent) (hT : Canonical.Linearizes e T)
    (h : ℕ → History) (N : ℕ) (hLen : ∀ n, (h n).length ≤ N)
    (R : ℕ → ℕ → Tangent) (f : Amp) (hf : Amplitude f)
    (hStep : ∀ i < N, ∃ K ≥ (0 : ℝ),
      (∀ᶠ n in atTop, ∀ a, Amplitude a → normAmp ((R i n).inverse a) ≤ K * normAmp a) ∧
      Tendsto (fun n => normAmp ((R i n).inverse (suffixLabel T h (i+1) n f) -
        suffixLabel T h i n f)) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (signedPull R N n f - (T (h n)).inverse f)) atTop (𝓝 0) := by
  have hInverse (n : ℕ) : Amplitude ((T (h n)).inverse f) := mapValid (T (h n)).continuous.2 hf
  have hSuffix (i n : ℕ) : Amplitude (suffixLabel T h i n f) :=
    mapValid (T ((h n).take i)).continuous.1 (hInverse n)
  have hZero (n : ℕ) : suffixLabel T h 0 n f =ᵐ[volume] (T (h n)).inverse f := by
    change (T []).direct ((T (h n)).inverse f) =ᵐ[volume] (T (h n)).inverse f
    have hEmpty := QG.Scalar.Integration.instantaneous_inverse_tangent e hT (Canonical.emptyRegular e) (by simp)
      (mapValid (T []).continuous.1 (hInverse n))
    exact hEmpty.symm.trans ((T []).onto _ (hInverse n)).2
  have hPrefix (i : ℕ) (hi : i ≤ N) (u : ℕ → Amp) (hu : ∀ n, Amplitude (u n))
      (hLim : Tendsto (fun n => normAmp (u n - suffixLabel T h i n f)) atTop (𝓝 0)) :
      Tendsto (fun n => normAmp (signedPull R i n (u n) - (T (h n)).inverse f)) atTop (𝓝 0) := by
    induction i generalizing u with
    | zero =>
      simpa only [signedPull] using hLim.congr (fun n => normCongr (EventuallyEq.rfl.sub (hZero n)))
    | succ i ih =>
      have hi' := Nat.lt_of_succ_le hi
      obtain ⟨K, _, hBound, hLocal⟩ := hStep i hi'
      let v (n : ℕ) := (R i n).inverse (u n)
      have hv (n : ℕ) : Amplitude (v n) := mapValid (R i n).continuous.2 (hu n)
      have hUpper : Tendsto (fun n => K * normAmp (u n - suffixLabel T h (i+1) n f) +
          normAmp ((R i n).inverse (suffixLabel T h (i+1) n f) - suffixLabel T h i n f)) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (hLim.const_mul K).add hLocal
      have hClose : Tendsto (fun n => normAmp (v n - suffixLabel T h i n f)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
        filter_upwards [hBound] with n hn
        let a := suffixLabel T h (i+1) n f
        let b := suffixLabel T h i n f
        let z := (R i n).inverse a
        have hz : Amplitude z := mapValid (R i n).continuous.2 (hSuffix (i+1) n)
        have hDifference := mapSub (R i n).continuous.2 (hu n) (hSuffix (i+1) n)
        have hEq : v n - b = (v n - z) + (z - b) := by abel
        change normAmp (v n - b) ≤ K * normAmp (u n - a) + normAmp (z - b)
        rw [hEq]
        refine (norm_add_le_amp (amplitude_sub (hv n) hz) (amplitude_sub hz (hSuffix i n))).trans
          (add_le_add ?_ le_rfl)
        rw [← normCongr hDifference]
        exact hn _ (amplitude_sub (hu n) (hSuffix (i+1) n))
      simpa only [signedPull, v] using ih hi'.le v hv hClose
  refine hPrefix N le_rfl (fun _ => f) (fun _ => hf) ?_
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => ?_
  have hEnd : suffixLabel T h N n f =ᵐ[volume] f := by
    simpa only [suffixLabel, List.take_of_length_le (hLen n)] using ((T (h n)).onto f hf).1
  rw [normCongr (EventuallyEq.rfl.sub hEnd), sub_self, normAmp_zero]

end QG.Scalar.Dynamics.Einstein
