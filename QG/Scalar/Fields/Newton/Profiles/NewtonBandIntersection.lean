import QG.Scalar.Fields.Newton.Profiles.NewtonBandScaling
import QG.Scalar.Fields.Newton.Profiles.NewtonBandTail

/-! A common spectral cut for finite lists of scaled additive observables. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false

/-- Successive band projections preserve the support tests already imposed.
Each projection costs at most its single-band tail on the original vector. -/
theorem newton_band_intersection_finite (ι : Type) [Fintype ι] {c : Constants} {H : Hilbert} (S : Sectors H)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (w : ι → Space3 → ℝ),
      (∀ i, Measurable (w i)) →
      (∀ i k, |w i k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
      ∀ (b : ℝ), 0 < b →
      let a i := (pairAmp f (weightAmp (w i) f)).re
      let u := S.scaling L (S.displacement (L • f) v)
      ∃ y : H.E,
        ‖u - y‖ ≤ (Fintype.card ι : ℝ) * (((L * b)^n)⁻¹ *
          ((κ + C * normAmp (weightAmp (labelWeight (n + 1)) f))^n * ‖z‖)) ∧
        ∀ m, ∀ᵐ k ∂volume, S.wave m y k ≠ 0 → ∀ i,
          (∑ j, w i (L • k j)) ∈ Icc (L^2 * (a i - b)) (L^2 * (a i + b)) := by
  classical
  obtain ⟨C, hC, hTail⟩ := newton_band_tail (c := c) S hκ n
  refine ⟨C, hC, ?_⟩
  intro w hw hWeight L hL f hf hfW v z hz b hb a u
  let u₀ := S.displacement (L • f) v
  let M := ((L * b)^n)⁻¹ *
    ((κ + C * normAmp (weightAmp (labelWeight (n + 1)) f))^n * ‖z‖)
  let D (i : ι) := Icc (L^2 * (a i - b)) (L^2 * (a i + b))
  have hD (i : ι) : MeasurableSet (D i) := measurableSet_Icc
  have hwL (i : ι) : Measurable (fun k : Space3 => w i (L • k)) :=
    (hw i).comp (by fun_prop)
  let W (i : ι) := sharpAdditiveObservable (fun k => w i (L • k)) (hwL i)
  let A (i : ι) := (W i).spectral S
  let P (i : ι) := (A i).P (D i)
  have hTailScaled (i : ι) : ‖u - P i u‖ ≤ M := by
    have he : P i u =
        S.scaling L (((sharpAdditiveObservable (w i) (hw i)).spectral S).P (D i) u₀) :=
      newton_band_scaling S (hw i) (zero_lt_one.trans_le hL) (hD i) u₀
    rw [he]
    change ‖S.scaling L u₀ -
      S.scaling L (((sharpAdditiveObservable (w i) (hw i)).spectral S).P (D i) u₀)‖ ≤ M
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hTail (hw i) (hWeight i) hL hf hfW hz b hb
  have hContract (i : ι) (q : H.E) : ‖P i q‖ ≤ ‖q‖ :=
    Events.contract ⟨(A i).P, (A i).unit, (A i).symm, (A i).inter⟩ (hD i) q
  have hCut (s : Finset ι) :
      ∃ y : H.E, ‖u - y‖ ≤ (s.card : ℝ) * M ∧
        ∀ m, ∀ᵐ k ∂volume, S.wave m y k ≠ 0 → ∀ i ∈ s, (W i).value m k ∈ D i := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨u, by simp, fun m => ae_of_all _ fun k _ i hi => ?_⟩
        exact (Finset.notMem_empty i hi).elim
    | insert i s hi ih =>
        obtain ⟨y, hy, hSupport⟩ := ih
        refine ⟨P i y, ?_, ?_⟩
        · calc
            ‖u - P i y‖ ≤ ‖u - P i u‖ + ‖P i u - P i y‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ M + (s.card : ℝ) * M := by
              rw [← map_sub]
              exact add_le_add (hTailScaled i) ((hContract i (u - y)).trans hy)
            _ = ((insert i s).card : ℝ) * M := by
              rw [Finset.card_insert_of_notMem hi, Nat.cast_succ]
              ring
        · intro m
          filter_upwards [(W i).spectral_event S (D i) (hD i) m y, hSupport m] with k hk hkOld
          intro hNonzero j hj
          by_cases hInside : (W i).value m k ∈ D i
          · have hOldNonzero : S.wave m y k ≠ 0 := by
              rwa [hk, ite_eq_left hInside] at hNonzero
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact hInside
            · exact hkOld hOldNonzero j hj
          · exact (hNonzero (hk.trans (ite_eq_right hInside))).elim
  obtain ⟨y, hy, hSupport⟩ := hCut Finset.univ
  refine ⟨y, by simpa only [Finset.card_univ, M] using hy, fun m => ?_⟩
  exact (hSupport m).mono fun k hk hNonzero i => hk hNonzero i (Finset.mem_univ i)

/-- The pulse uses the total energy and the counts on three disjoint annuli. -/
theorem newton_band_intersection {c : Constants} {H : Hilbert} (S : Sectors H)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (w : Option (Fin 3) → Space3 → ℝ),
      (∀ i, Measurable (w i)) →
      (∀ i k, |w i k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
      ∀ (b : ℝ), 0 < b →
      let a i := (pairAmp f (weightAmp (w i) f)).re
      let u := S.scaling L (S.displacement (L • f) v)
      ∃ y : H.E,
        ‖u - y‖ ≤ 4 * (((L * b)^n)⁻¹ *
          ((κ + C * normAmp (weightAmp (labelWeight (n + 1)) f))^n * ‖z‖)) ∧
        ∀ m, ∀ᵐ k ∂volume, S.wave m y k ≠ 0 → ∀ i,
          (∑ j, w i (L • k j)) ∈ Icc (L^2 * (a i - b)) (L^2 * (a i + b)) := by
  have hCard : Fintype.card (Option (Fin 3)) = 4 := by decide
  simpa only [hCard, Nat.cast_ofNat] using
    newton_band_intersection_finite (Option (Fin 3)) (c := c) S hκ n

end QG.Scalar.Fields
