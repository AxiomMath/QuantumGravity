import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.Normalization.RecenterBlank
import QG.Scalar.Integration.Calibration.UniformCarrierOccupation

/-! Uniform covariance and occupation bounds on the original continuation pair. -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open QG.Scalar.Geometry (TangentBound part_amplitude)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open QG.Scalar.Geometry.PriorGaussian

open private part_pythagorean from QG.Scalar.Geometry.Normalization.RecenterBlank

private theorem gaussian_le_of_tangentBound (p : Prior) (n : ℕ) {S : Tangent} {L : ℝ}
    (hS : TangentBound L S) {f : Amp} (hf : Amplitude f) :
    gaussian p n S f ≤ L ^ 4 * normAmp f ^ 2 := by
  let u := S.direct f
  let v := part p n u
  have hu : Amplitude u := mapValid S.continuous.1 hf
  have hv : Amplitude v := part_amplitude p n
  have hInv := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hS.2 _ (amplitude_sub hu hv)).2 2
  have hDir := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hS.2 f hf).1 2
  change normAmp v ^ 2 + normAmp (S.inverse (u - v)) ^ 2 ≤ _
  calc
    _ ≤ normAmp v ^ 2 + (L * normAmp (u - v)) ^ 2 := add_le_add_right hInv _
    _ ≤ L ^ 2 * normAmp v ^ 2 + L ^ 2 * normAmp (u - v) ^ 2 := by
      rw [mul_pow]
      exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hS.1)) _
    _ = L ^ 2 * normAmp u ^ 2 := by rw [← mul_add, part_pythagorean p n hu]
    _ ≤ L ^ 2 * (L * normAmp f) ^ 2 := mul_le_mul_of_nonneg_left hDir (sq_nonneg _)
    _ = _ := by ring

/-- A common bound on the direct and inverse amplitude maps bounds the
prescribed covariance in every orthonormal basis of the finite carrier. -/
theorem finiteCovariance_le_of_tangentBound {p : Prior} {m n : ℕ} {S : Tangent} {L : ℝ}
    (D : Difference p n S) (b : OrthonormalBasis (Fin m) ℂ (carrier D))
    (hS : TangentBound L S) (z : PhaseLabel m) :
    z ⬝ᵥ finiteCovariance D b *ᵥ z ≤ L ^ 4 * carrierRadius z := by
  have hf := ampLabel_valid D b z
  have hnorm : normAmp (ampLabel D b z) ^ 2 = carrierRadius z := by
    rw [← ampLp_norm hf, ampLp_ampLabel]
    change ‖b.repr.symm (complexLabel z)‖ ^ 2 = _
    rw [b.repr.symm.norm_map, complexLabel_norm_sq]
    simp only [dotProduct, carrierRadius, pow_two]
  rw [← finiteCovariance_value D b hf z rfl, ← hnorm]
  exact gaussian_le_of_tangentBound p n hS hf

/-- The two native motions on compact entrance date sets give one
covariance coefficient. It works at every prior stage and in every
orthonormal basis of the actual carrier. -/
theorem nativePair_finiteCovariance_uniform {J : ℝ} (A : Canonical.BH.Pair J) (p : Prior)
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    ∃ C ≥ (1 : ℝ), ∀ (i : Bool) (a : ℝ), a ∈ K i → ∀ {n m : ℕ}
      (D : Difference p n ((A.ref i).evolution.tangent a p.date))
      (b : OrthonormalBasis (Fin m) ℂ (carrier D)) (z : PhaseLabel m),
      z ⬝ᵥ finiteCovariance D b *ᵥ z ≤ C * carrierRadius z := by
  have hNative (i : Bool) : ∃ L : ℝ, ∀ a ∈ K i, ∀ f, Amplitude f →
      normAmp (((A.ref i).evolution.tangent a p.date).direct f) +
      normAmp (((A.ref i).evolution.tangent a p.date).inverse f) ≤ L * normAmp f := by
    obtain ⟨_, _, _, _, L, _, _, _, _, _, _, _, _, _, _, hmove⟩ :=
      (A.ref i).evolution.moves (insert p.date (K i)) ((hK i).insert _)
    exact ⟨L, fun a ha => ((hmove a (Set.mem_insert_of_mem _ ha)).2.1 p.date (Set.mem_insert _ _)).1⟩
  choose L hL using hNative
  let L₀ := max 1 (max (L false) (L true))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hLe (i : Bool) : L i ≤ L₀ := by
    cases i
    · exact (le_max_left (L false) (L true)).trans (le_max_right _ _)
    · exact (le_max_right (L false) (L true)).trans (le_max_right _ _)
  refine ⟨L₀ ^ 4, one_le_pow₀ hL₀, fun i a ha n m D b z => ?_⟩
  apply finiteCovariance_le_of_tangentBound D b _ z
  refine ⟨hL₀, fun f hf => ?_⟩
  have hSum := (hL i a ha f hf).trans (mul_le_mul_of_nonneg_right (hLe i) (Real.sqrt_nonneg _))
  exact ⟨(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hSum,
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hSum⟩

/-- One occupation moment bound at a fixed stage on the two native date
sets, for every density with the prescribed carrier characteristic. -/
theorem nativePair_occupation_pow_uniform {J : ℝ} (A : Canonical.BH.Pair J) (p : Prior)
    (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
      (i : Bool) (a : ℝ), a ∈ K i →
      ∀ (D : Difference p n ((A.ref i).evolution.tangent a p.date))
        (ρ : Density (fockCarrier F (carrier D))),
      (∀ f, Amplitude f → ampLp f ∈ carrier D →
        ρ.read (carrierWeyl F (carrier D) f) =
          Complex.exp (-(gaussian p n ((A.ref i).evolution.tangent a p.date) f / 2 : ℝ) : ℂ)) →
      (∫⁻ e, ENNReal.ofReal (e ^ k) ∂Measure.sum (fun j => F.number.law (ρ.vec j : H.E))) ≤
        ENNReal.ofReal B := by
  obtain ⟨C, hC, hCov⟩ := nativePair_finiteCovariance_uniform A p K hK
  obtain ⟨B, hB, hMoment⟩ := finiteCarrierGaussian_occupation_pow_uniform C
    (zero_le_one.trans hC) (4 * p.count n) k
  refine ⟨B, hB, ?_⟩
  intro H ħ F i a ha D ρ hρ
  let b := stdOrthonormalBasis ℂ (carrier D)
  exact hMoment F D b (carrier_finrank D) (hCov i a ha D b) ρ hρ

end QG.Scalar.Integration
