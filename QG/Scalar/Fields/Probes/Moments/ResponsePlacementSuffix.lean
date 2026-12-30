import QG.Scalar.Fields.Probes.Moments.ResponseDilatedShearSuffix
import QG.Scalar.Fields.Probes.Moments.ResponseMomentEnclosure
import QG.Boson.Free

/-! Sector enclosures and the retained two-removal cost on a signed suffix. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Boson.Removal
open private responseActualMarkLetters responseWordUnitary_append
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

/-- The three enlarged placement inequalities on every occupied wave
    sector. Only legs within the shear edge need to be covered. -/
def ResponsePlacementSupport {H : Hilbert} (S : Sectors H)
    (scale B₁ B₂ B₃ : ℝ) (v : H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, (∃ s t : Finset (Fin n),
    (∀ i, ‖k i‖ ≤ 2 → i ∈ s ∨ i ∈ t) ∧ (∀ i ∈ t, ‖k i‖ ≤ 2) ∧
    (∑ i ∈ s, ‖k i‖) ≤ B₁ * scale ∧
    (∑ i ∈ s, ‖k i‖ ^ (2 : ℝ)) ≤ B₂ * scale ^ (17 / 20 : ℝ) ∧
    (∑ i ∈ t, ‖k i‖) ≤ B₃ * scale ^ (79 / 100 : ℝ)) ∨ S.wave n v k = 0

/-- Every bounded charge multiplier in the Fock coordinates, in particular
    either sign of a free flight, preserves the same placement enclosure. -/
theorem ResponsePlacementSupport.fock_bounded {H : Hilbert} {S : Sectors H}
    {scale B₁ B₂ B₃ : ℝ} {v : H.E} (hv : ResponsePlacementSupport S scale B₁ B₂ B₃ v)
    (hbar : ℝ) {g : Four → ℂ} (hg : IsBoundedBorel g) :
    ResponsePlacementSupport S scale B₁ B₂ B₃ ((S.fock hbar).charge.bounded g v) := by
  intro n
  filter_upwards [hv n, (ShellObservable.charge hbar).spectral_bounded S hg n v] with k hk he
  rcases hk with hs | hz
  · exact Or.inl hs
  · exact Or.inr (he.trans (by rw [hz, smul_zero]))

private theorem response_placement_split_price {R : ℝ} (hR : 0 ≤ R) {d e : ℕ} (h : d + e = 2) :
    Real.sqrt ((1 + R) ^ d) * Real.sqrt ((1 + R) ^ e) = 1 + R := by
  have hBase : 0 ≤ 1 + R := by positivity
  rw [← Real.sqrt_mul (pow_nonneg hBase d), ← pow_add, h, Real.sqrt_sq hBase]

/-- With the enlarged placement enclosure on both actual cut vectors,
    the reflected two-removal form costs one power of the placement
    price and one exact dilation factor. The incident unitary and the
    terminal dilation preserve the norm appearing in this bound. -/
theorem response_installed_shear_placement_suffix (c : Constants) :
    ∃ C > (0 : ℝ), ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ d u v : realFrameSpace, A.A d u v = (∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep d) (frameRep u) (frameRep v) p).re) ∧
      ∀ {x : Realized c} (w : Field x) (S : Sectors x.H) (s : TestsAtMarks) (L b : ℝ),
        0 < L → ∀ {front rear : List (ResponseLetter x)} {f : Amp},
        let g := L • dilate L f
        responseExperimentLetters w L s = front ++ Sum.inr g :: rear →
        Amplitude f → Amplitude (weightAmp responseContractedWeight f) →
        ∀ (i : Spins 3) {d e : ℕ} (h : d + e = 2) (r t : Bool),
          let F := firstLeg (i 0) (fun k => K k i) (frameRep (shift g))
          let P := fun p => realPlane F (reflectPair r t p) * legPhase r (i 1) * legPhase t (i 2)
          let Q := pairLift h (i 1) (i 2) P
          ∃ front' rear' : List (ResponseLetter x),
            s.flatMap (responseActualMarkLetters w L) = front' ++ Sum.inr g :: rear' ∧
            rear = rear' ++ [Sum.inl (x.F.scaling L)] ∧
            ∀ {scale a κ B₁ B₂ B₃ : ℝ}, 1 ≤ scale → 0 ≤ a → 0 ≤ κ →
              0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ → scale ^ (3 / 5 : ℝ) ≤ κ * a →
              ∀ {v u : x.H.E},
                ResponsePlacementSupport S scale B₁ B₂ B₃ (x.J.symm v) →
                ResponsePlacementSupport S scale B₁ B₂ B₃
                  (x.J.symm (responseWordUnitary w b rear' (x.F.scaling L u))) →
                let R := (B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) + (2 : ℝ) ^ (8 / 15 : ℝ) * B₃) *
                  κ ^ (23 / 15 : ℝ) * a ^ (23 / 15 : ℝ)
                ‖Removal.normal S Q (x.J.symm v) (x.J.symm (responseWordUnitary w b rear u))‖ ≤
                  (C * (L ^ (23 / 15 : ℝ) * normAmp (weightAmp responseContractedWeight f))) *
                    (1 + R) * ‖v‖ * ‖u‖ := by
  obtain ⟨C, hC, hShear⟩ := response_installed_shear_dilated_suffix c
  refine ⟨C, hC, fun A => ?_⟩
  obtain ⟨K, hEq, hSuffix⟩ := hShear A
  refine ⟨K, hEq, fun {x} w S s L b hL {front rear f} hWord hf hw i {d e} h r t => ?_⟩
  obtain ⟨front', rear', hLetters, hRear, hForm⟩ := hSuffix w S s L b hL hWord hf hw i h r t
  refine ⟨front', rear', hLetters, hRear, ?_⟩
  intro scale a κ B₁ B₂ B₃ hScale ha hκ hB₁ hB₂ hB₃ hPrice v u hv hu
  let R := (B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) + (2 : ℝ) ^ (8 / 15 : ℝ) * B₃) *
    κ ^ (23 / 15 : ℝ) * a ^ (23 / 15 : ℝ)
  let P := C * (L ^ (23 / 15 : ℝ) * normAmp (weightAmp responseContractedWeight f))
  have hP : 0 ≤ P := mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.sqrt_nonneg _))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨z, hz, hzn⟩ := response_momentGraph_of_placement S d hScale ha hκ hB₁ hB₂ hB₃ hPrice _ hv
  obtain ⟨y, hy, hyn⟩ := response_momentGraph_of_placement S e hScale ha hκ hB₁ hB₂ hB₃ hPrice _ hu
  simp only [LinearIsometryEquiv.norm_map] at hzn hyn
  refine (hForm hz hy).trans ?_
  change P * ‖z‖ * ‖y‖ ≤ P * (1 + R) * ‖v‖ * ‖u‖
  calc
    _ ≤ (P * (Real.sqrt ((1 + R) ^ d) * ‖v‖)) * (Real.sqrt ((1 + R) ^ e) * ‖u‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hzn hP) hyn (norm_nonneg _) (by positivity)
    _ = P * (Real.sqrt ((1 + R) ^ d) * Real.sqrt ((1 + R) ^ e)) * ‖v‖ * ‖u‖ := by ring
    _ = _ := by rw [response_placement_split_price hR h]

end QG.Scalar.Fields
