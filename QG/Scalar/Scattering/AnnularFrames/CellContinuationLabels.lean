import QG.Scalar.Scattering.AnnularFrames.CellContinuationPhysicalFactors
import QG.Approximation.FiniteNets.SchwartzTests

/-! Stronger finite Fourier-Schwartz bounds control the actual reference labels. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Boson Boson.Labels Approximation QG.Scalar.Fields

open private amplitudeToLp amplitudeToLp_coe from QG.Boson.Labels

/-- The position or momentum Fourier component of the original Schwartz label. -/
def continuationFourierSlot (j : Bool × ScalarModel.Component) : Label →L[ℝ] SpectrumTest :=
  transformSchwartz.comp ((sliceComponent j.2).comp
    (if j.1 then ContinuousLinearMap.snd ℝ Slice Slice else ContinuousLinearMap.fst ℝ Slice Slice))

private def weightedLabelSlot (b : Bool) : SpectrumTest →L[ℝ] MomentumLp :=
  if b then momentumToLp else positionToLp

private def weightedLabelSlots (z : Label) (j : Bool × ScalarModel.Component) : MomentumLp :=
  weightedLabelSlot j.1 (continuationFourierSlot j z)

private theorem amplitudeToLp_slots (h : ℝ) (a : ScalarModel.Component) (z : Label) :
    amplitudeToLp h a z = fieldScale h •
      (weightedLabelSlots z (false,a) + Complex.I • weightedLabelSlots z (true,a)) := rfl

private theorem labelVector_norm_sq (c : Constants) (z : Label) :
    ‖labelVector c z‖ ^ 2 = ∑ a : ScalarModel.Component, ‖amplitudeToLp c.hbar a z‖ ^ 2 := by
  have hf := amplitude_valid c.quantum z
  have hpair (a : ScalarModel.Component) :
      (∫ k, conj (amplitude c.hbar z k a) * amplitude c.hbar z k a) =
        ((‖amplitudeToLp c.hbar a z‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ⟪amplitudeToLp c.hbar a z, amplitudeToLp c.hbar a z⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [amplitudeToLp_coe c.quantum a z] with k hk
        rw [hk, RCLike.inner_apply']
      _ = _ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm
  rw [labelVector_norm, ← Complex.ofReal_inj, Complex.ofReal_pow, ← pair_norm_sq hf,
    pairAmp, integral_finsetSum]
  · simp only [hpair, Complex.ofReal_sum, Complex.ofReal_pow]
  · intro a _
    exact (hf.1 a).star.integrable_mul (hf.1 a)

private theorem labelVector_dist_le (c : Constants) (z w : Label) :
    dist (labelVector c z) (labelVector c w) ≤
      (2 * ‖fieldScale c.hbar‖ * Real.sqrt (Fintype.card ScalarModel.Component)) *
        dist (weightedLabelSlots z) (weightedLabelSlots w) := by
  let δ := dist (weightedLabelSlots z) (weightedLabelSlots w)
  let B := 2 * ‖fieldScale c.hbar‖ * δ
  have hslot (j : Bool × ScalarModel.Component) : ‖weightedLabelSlots (z - w) j‖ ≤ δ := by
    unfold weightedLabelSlots
    rw [map_sub, map_sub, ← dist_eq_norm]
    exact dist_le_pi_dist (weightedLabelSlots z) (weightedLabelSlots w) j
  have hcomponent (a : ScalarModel.Component) : ‖amplitudeToLp c.hbar a (z - w)‖ ≤ B := by
    rw [amplitudeToLp_slots, norm_smul]
    calc
      _ ≤ ‖fieldScale c.hbar‖ *
          (‖weightedLabelSlots (z - w) (false,a)‖ + ‖weightedLabelSlots (z - w) (true,a)‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul])
      _ ≤ ‖fieldScale c.hbar‖ * (δ + δ) :=
        mul_le_mul_of_nonneg_left (add_le_add (hslot _) (hslot _)) (norm_nonneg _)
      _ = B := by dsimp [B]; ring
  have hB0 : 0 ≤ B := by dsimp [B, δ]; positivity
  have hs : ‖labelVector c (z - w)‖ ^ 2 ≤ (Fintype.card ScalarModel.Component : ℝ) * B ^ 2 := by
    rw [labelVector_norm_sq]
    calc
      _ ≤ ∑ _ : ScalarModel.Component, B ^ 2 := Finset.sum_le_sum fun a _ =>
        (sq_le_sq₀ (norm_nonneg _) hB0).mpr (hcomponent a)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [dist_eq_norm, ← map_sub]
  have hh : ‖labelVector c (z - w)‖ ≤ Real.sqrt (Fintype.card ScalarModel.Component) * B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB0)).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hs
  exact hh.trans_eq (by dsimp [B, δ]; ring)

private theorem weightedLabelSlots_precompact :
    ∃ r : ℕ, ∀ (Z : Set Label) (A : ℝ), 0 < A →
      (∀ z ∈ Z, ∀ j, Approximation.envelope r r (continuationFourierSlot j z) ≤ A) →
      TotallyBounded (weightedLabelSlots '' Z) := by
  classical
  choose r hr using fun b => finite_schwartz_test (weightedLabelSlot b)
  let R := max (r false) (r true)
  refine ⟨R, fun Z A hA hZ => ?_⟩
  apply tb_function
  intro j
  change TotallyBounded ((fun z : Label => weightedLabelSlot j.1 (continuationFourierSlot j z)) '' Z)
  rw [← image_image (weightedLabelSlot j.1 : SpectrumTest → MomentumLp)
    (continuationFourierSlot j : Label → SpectrumTest) Z]
  apply hr j.1 _ A hA
  rintro _ ⟨z, hz, rfl⟩
  have hle : r j.1 ≤ R := by cases j.1 <;> simp [R]
  exact (envelope_mono hle hle _).trans (hZ z hz j)

/-- Closure of the actual weighted Fourier labels is compact in amplitude
norm under bounds on finitely many stronger Schwartz seminorms. -/
theorem compactReferenceLabels (c : Constants) :
    ∃ r : ℕ, ∀ (Z : Set Label) (A : ℝ), 0 < A →
      (∀ z ∈ Z, ∀ j, Approximation.envelope r r (continuationFourierSlot j z) ≤ A) →
      IsCompact (closure (labelVector c '' Z)) := by
  obtain ⟨r, hr⟩ := weightedLabelSlots_precompact
  refine ⟨r, fun Z A hA hZ => tb_closure ?_⟩
  let B := 2 * ‖fieldScale c.hbar‖ * Real.sqrt (Fintype.card ScalarModel.Component)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine tb_lipschitz (hr Z A hA hZ) (show 0 < B + 1 by linarith) fun z _ w _ => ?_
  exact (labelVector_dist_le c z w).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

/-- The physical Weyls of both signs on the same Fourier-bounded list are
pointwise strongly precompact. The completion uses the Lebesgue amplitude norm. -/
theorem referenceWeylFamily_precompact {c : Constants} {x : Realized c} (w : Field x) :
    ∃ r : ℕ, ∀ (Z : Set Label) (A : ℝ), 0 < A →
      (∀ z ∈ Z, ∀ j, Approximation.envelope r r (continuationFourierSlot j z) ≤ A) →
      PrecompactUnitaryFamily (w.W '' (amplitude c.hbar '' (Z ∪ Neg.neg '' Z))) := by
  obtain ⟨r, hr⟩ := compactReferenceLabels c
  refine ⟨r, fun Z A hA hZ => ?_⟩
  let K := closure (labelVector c '' Z)
  have hK := cutWeylFamily_precompact w (hr Z A hA hZ)
  intro v
  refine (hK v).subset ?_
  rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  have hg : labelVector c z ∈ K ∪ Neg.neg '' K := by
    rcases hz with hz | ⟨z, hz, rfl⟩
    · exact Or.inl (subset_closure ⟨z, hz, rfl⟩)
    · exact Or.inr ⟨labelVector c z, subset_closure ⟨z, hz, rfl⟩, (map_neg _ _).symm⟩
  have he := completedCutWeyl_on_amplitude w (amplitude_valid c.quantum z)
    (labelVector c z) rfl
  exact ⟨completedCutWeyl w (labelVector c z), ⟨_, hg, rfl⟩, congrArg (fun U : Unitary x.H x.H => U v) he⟩

end QG.Scalar.Scattering.AnnularFrame
