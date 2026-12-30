import QG.Oscillator.ScaleSteps
import QG.Oscillator.Segment
import QG.Oscillator.BandFlight
import QG.Oscillator.Insertion

noncomputable section

namespace QG.Oscillator

open ScalarModel Spectral

variable {H : Hilbert} {n w r : ℕ} {a p C L R : ℝ}

theorem first_weight_bound (b : HilbertBasis (Occupation n) ℂ H.E)
    {g d : Occupation n → ℝ} (hC : 0 ≤ C) (hd : ∀ j, 0 ≤ d j)
    (hg : ∀ j, 0 ≤ g j) (hcomp : ∀ j, d j ≤ C * g j)
    {x y : H.E} (hy : Graph ((weightSpectrum b g).power 1) x y) :
    (weightSpectrum b d).graphBound 1 x (C * ‖y‖) := by
  have hsum := (weightBoundIff b g 1 x (norm_nonneg y)).mp ⟨y, hy, le_rfl⟩
  apply (weightBoundIff b d 1 x (mul_nonneg hC (norm_nonneg _))).mpr
  intro s
  simp only [Real.rpow_one] at hsum ⊢
  rw [mul_pow]
  calc
    _ ≤ ∑ j ∈ s, C ^ 2 * ‖(g j : ℂ) * b.repr x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd j),
        Real.norm_of_nonneg (hg j)]
      rw [← mul_pow, ← mul_assoc C]
      exact pow_le_pow_left₀ (mul_nonneg (hd j) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hcomp j) (norm_nonneg _)) 2
    _ = C ^ 2 * ∑ j ∈ s, ‖(g j : ℂ) * b.repr x j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum s) (sq_nonneg _)

/-- A single constant bounds the generator insertion and the flight difference on bounded dates. -/
theorem generator_and_flight_insertion_bound (b : HilbertBasis (Occupation n) ℂ H.E)
    (ha : 0 < a) (hp : 0 ≤ p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : Occupation n → ℝ), (∀ j, shiftLevel j ≤ d j) → LogSteps d L →
      (∀ j, d j ^ p ≤ C * growth a j) → (∀ j, d j ≤ C * growth a j) →
      ∀ (E F : Spectrum H), E.nonnegative → F.nonnegative →
      ∀ (T U : Entries n), MatrixColumns E.operator b T → MatrixColumns F.operator b U →
      (∀ i j, T i j ≠ 0 → Shift w i j) → (∀ i j, U i j ≠ 0 → Shift w i j) →
      (∀ i j, ‖T i j‖ ≤ C * d j) → (∀ i j, ‖U i j‖ ≤ C * shiftLevel j) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ i j, ‖T i j - U i j‖ ≤ ε * growth a j) →
      (∀ j, r < level j → ∃ e : ℝ, Graph F.operator (b j) (e • b j)) →
      (∀ (ζ : {z : ℂ // 0 ≤ z.re}) (x y : H.E),
        Graph ((weightSpectrum b d).power p) x y →
        (weightSpectrum b d).graphBound p (flight E ζ x) (C * ‖y‖)) →
      ∀ x y : H.E, Graph ((weightSpectrum b (growth (a + a))).power 1) x y →
      (∃ u v, Graph E.operator x u ∧ Graph F.operator x v ∧
        (weightSpectrum b d).graphBound p (u - v) (B * ε * ‖y‖)) ∧
      ∀ ζ : {z : ℂ // 0 ≤ z.re}, ‖ζ.val‖ ≤ R →
        (weightSpectrum b d).graphBound p (flight E ζ x - flight F ζ x) (B * ε * ‖y‖) := by
  have haa : 0 ≤ a + a := add_nonneg ha.le ha.le
  obtain ⟨S, hS, hband⟩ := band_flight_bound (r := r) (a := a + a) b haa
  obtain ⟨_, _, hstep⟩ := log_steps_operator_bound (w := w) (p := 0) b le_rfl hL hC
  let K : ℝ := (((2 * w + 1) ^ n : ℕ) : ℝ) * (C * Real.exp (a * Real.sqrt w))
  let M : ℝ := C * (K * S)
  let B : ℝ := max K (R * M) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hKle : K ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hMle : R * M ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hB : 0 < B :=
    add_pos_of_nonneg_of_pos ((mul_nonneg hR hM).trans (le_max_right _ _)) zero_lt_one
  refine ⟨B, hB, ?_⟩
  intro d hd hlog hdp hdg E F hE hF T U hT hU hTs hUs hTe hUe ε hε hεe hEig hpres x y hy
  have hd' (j : Occupation n) : 1 ≤ d j := (shiftLevel_one j).trans (hd j)
  have hUe' (i j : Occupation n) : ‖U i j‖ ≤ C * d j :=
    (hUe i j).trans (mul_le_mul_of_nonneg_left (hd j) hC)
  have hdiff (i j : Occupation n) (hij : T i j - U i j ≠ 0) : Shift w i j := by
    by_contra hs
    have hT0 : T i j = 0 := by by_contra hne; exact hs (hTs i j hne)
    have hU0 : U i j = 0 := by by_contra hne; exact hs (hUs i j hne)
    exact hij (by rw [hT0, hU0, sub_zero])
  have hdom (j : Occupation n) : d j ≤ C * growth (a + a) j :=
    (hdg j).trans (mul_le_mul_of_nonneg_left (growth_mono (le_add_of_nonneg_right ha.le) j) hC)
  have hins {s t : H.E} (hst : Graph ((weightSpectrum b (growth (a + a))).power 1) s t) :
      ∃ u v, Graph E.operator s u ∧ Graph F.operator s v ∧
        (weightSpectrum b d).graphBound p (u - v) (K * ε * ‖t‖) := by
    obtain ⟨q, hq, _⟩ := first_weight_bound b hC (fun j => zero_le_one.trans (hd' j))
      (fun j => (growth_pos (a + a) j).le) hdom hst
    have hq' : Graph ((weightSpectrum b d).power ((0 : ℝ) + 1)) s q := by rwa [zero_add]
    obtain ⟨u, hu, _⟩ := hstep d hd' hlog E T hT hTs hTe s q hq'
    obtain ⟨v, hv, _⟩ := hstep d hd' hlog F U hU hUs hUe' s q hq'
    exact ⟨u, v, hu, hv, insertion_bound b ha.le d hd' hp hC hdp hε hdiff hεe hT hU hst hu hv⟩
  constructor
  · obtain ⟨u, v, hu, hv, z, hz, hb⟩ := hins hy
    exact ⟨u, v, hu, hv, z, hz, hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKle hε) (norm_nonneg _))⟩
  · intro ζ hζ
    have hseg (t : ℝ) : ∃ u v,
        Graph E.operator (flight F (scaledDate t ζ) x) u ∧
        Graph F.operator (flight F (scaledDate t ζ) x) v ∧
        (weightSpectrum b d).graphBound p (flight E (scaledDate (1 - t) ζ) (u - v))
          (M * ε * ‖y‖) := by
      obtain ⟨q, hq, hqb⟩ := hband F hF hEig (scaledDate t ζ) x y hy
      obtain ⟨u, v, hu, hv, z, hz, hzb⟩ := hins hq
      obtain ⟨z', hz', hzb'⟩ := hpres (scaledDate (1 - t) ζ) (u - v) z hz
      refine ⟨u, v, hu, hv, z', hz', hzb'.trans ?_⟩
      calc
        _ ≤ C * (K * ε * ‖q‖) := mul_le_mul_of_nonneg_left hzb hC
        _ ≤ C * (K * ε * (S * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqb (mul_nonneg hK hε)) hC
        _ = _ := by dsimp [M]; ring
    obtain ⟨z, hz, hb⟩ := flight_segment hE hF (weightNonnegative b d hd') hp ζ x
      (C := M * ε * ‖y‖) (by positivity) (fun t _ _ => hseg t)
    refine ⟨z, hz, hb.trans ?_⟩
    calc
      _ = (‖ζ.val‖ * M) * ε * ‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hζ hM).trans hMle) hε) (norm_nonneg _)

end QG.Oscillator
