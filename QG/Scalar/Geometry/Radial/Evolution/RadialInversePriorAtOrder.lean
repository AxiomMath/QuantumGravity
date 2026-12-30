import QG.Scalar.Geometry.Radial.Evolution.RadialInverseAnnularEnergy
import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation
import QG.Scalar.Geometry.Flow.ReadingFirst
import QG.Scalar.Fields.Reconstruction.ReadingBasis

/-! Compact-date estimates for both original inverse prior quadratures. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification
open private annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private amplitude_congr from QG.Scalar.Geometry.Flow.ReadingFirst

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem annular_order_six_price {f : Amp} (hf : Annular f) :
    ∃ C ≥ (0 : ℝ), ∀ m, xNorm 6 (toEnergy units f) ≤ C * xNorm m (toEnergy units f) := by
  obtain ⟨r,R,hr,hR,hSupport⟩ := hf.2.2
  let C := (Real.sqrt (1 + R ^ 2)) ^ 6
  have hC : 0 ≤ C := by positivity
  let u := toEnergy units f
  have hu : SmoothEnergy u := annular_toEnergy_smooth hf
  let w (k : Space3) := min C (bracket k ^ 6)
  have hW : Measurable w := measurable_const.min (by dsimp only [bracket]; fun_prop)
  have hBound (k : Space3) : |w k| ≤ C * bracket k ^ 0 := by
    change |min C (bracket k ^ 6)| ≤ C * bracket k ^ 0
    have hbr : 0 ≤ bracket k := Real.sqrt_nonneg _
    rw [abs_of_nonneg (le_min hC (pow_nonneg hbr 6)), pow_zero, mul_one]
    exact min_le_left _ _
  have hEq : weightedAmp u w = xWeight 6 u := by
    funext k
    by_cases hk : ‖k‖ ∈ Icc r R
    · have hbr : bracket k ≤ Real.sqrt (1 + R ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hk.2 2)
      exact congrArg (fun s : ℝ => s • u k) (min_eq_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbr 6))
    · have hZero : u k = 0 := by simp only [u, toEnergy, weightedAmp, hSupport k hk, smul_zero]
      simp only [xWeight, weightedAmp, hZero, smul_zero]
  have h₀ := (weighted_amplitude_of_X (hu 0) hW hBound).2
  rw [hEq] at h₀
  exact ⟨C, hC, fun m => h₀.trans (mul_le_mul_of_nonneg_left ((lower_X (Nat.zero_le m) (hu m)).2) hC)⟩

/-- The signed backward endpoint bound and the signed pairings with the
installed forward readings transfer to the literal inverse. The stage
constants apply to both original quadratures and all the compact dates.
The bounds are relative to the input at each fixed order, and also give
a common absolute bound for the two finite lists. -/
theorem compact_inverse_prior_of_signed_uncut_paths
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ} (hK : IsCompact K)
    (backward : Amp → ℝ → Amp) (forward : ℝ → Amp → ℝ → Amp)
    (hBackward : ∀ a ∈ K, ∀ j : Fin (p.count n), ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
      SmoothEnergy (backward f (a - p.date)))
    (hEndpointBound : ∀ m, 6 ≤ m → ∃ G ≥ (0 : ℝ), ∀ a ∈ K,
      ∀ j : Fin (p.count n), ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
      xNorm m (backward f (a - p.date)) ≤ G * xNorm m (toEnergy units f))
    (hForwardReadings : ∀ a ∈ K, ∀ b, Annular b → X 0 (forward a b (p.date - a)) ∧
      ∀ c, Annular c → HasDerivAt
        (fun s => ell units c (A.flow a p.date (ray (A.y a) b s)))
        (2 * (pairAmp (toAmp units (forward a b (p.date - a))) c).im) 0)
    (hSignedPairing : ∀ a ∈ K, ∀ j : Fin (p.count n), ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
      ∀ b, Annular b →
      (pairAmp (toAmp units (backward f (a - p.date))) b).im =
        (pairAmp f (toAmp units (forward a b (p.date - a)))).im) :
    (∀ a ∈ K, ∀ j : Fin (p.count n),
      Amplitude ((A.tangent a p.date).inverse (p.e j)) ∧
      Amplitude ((A.tangent a p.date).inverse (Complex.I • p.e j)) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j)))) ∧
    ∀ m, ∃ E ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ E ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ E) ∧
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤
          C * xNorm m (toEnergy units (p.e j)) ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤
          C * xNorm m (toEnergy units (Complex.I • p.e j))) := by
  obtain ⟨T, hT, hCover⟩ := exists_prior_centred_slab p hK
  let I := Icc (p.date - T) (p.date + T)
  obtain ⟨_, _, _, _, _, _, C, _, _, _, _, _, _, _, _, hMotion⟩ := A.moves I isCompact_Icc
  have hpI : p.date ∈ I := ⟨sub_le_self _ hT, le_add_of_nonneg_right hT⟩
  have haI (a : ℝ) (ha : a ∈ K) : a ∈ I := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hCover a ha)
    exact ⟨by linarith, by linarith⟩
  have hAnnular (j : Fin (p.count n)) (f : Amp) (hf : f ∈ ({p.e j, Complex.I • p.e j} : Set Amp)) :
      Annular f := by
    rcases mem_insert_iff.mp hf with h | h
    · rw [h]
      exact p.modes.2 j
    · rw [mem_singleton_iff.mp h]
      exact annular_const_smul _ (p.modes.2 j)
  have hEach (a : ℝ) (ha : a ∈ K) (j : Fin (p.count n)) (f : Amp)
      (hf : f ∈ ({p.e j, Complex.I • p.e j} : Set Amp)) :
      let v := (A.tangent a p.date).inverse f
      Amplitude v ∧ SmoothEnergy (toEnergy units v) ∧
        backward f (a - p.date) =ᵐ[volume] toEnergy units v := by
    intro v
    have hy := hBackward a ha j f hf
    have hJets : QG.Canonical.BH.RegularFlow.Jets (A.y a) (A.flow a p.date) (A.tangent a p.date) C :=
      ((hMotion a (haI a ha)).2.2.1 p.date hpI)
    obtain ⟨he, hv⟩ := radial_inverse_eq_of_annular_energy_endpoints A p hJets (hAnnular j f hf).1 (hy 0)
      (fun b hb => ⟨forward a b (p.date - a), (hForwardReadings a ha b hb).1,
        (hForwardReadings a ha b hb).2, hSignedPairing a ha j f hf b hb⟩)
    have he₁ : toEnergy units (toAmp units (backward f (a - p.date))) =ᵐ[volume] toEnergy units v := by
      filter_upwards [he] with k hk
      exact congrArg (fun q : Component → ℂ => Real.sqrt (units.hbar * ‖k‖) • q) hk
    have he₂ := (energy_amp_ae (backward f (a - p.date))).symm.trans he₁
    exact ⟨(amplitude_congr he hv), fun m => x_of_ae (hy m) he₂, he₂⟩
  have hReal (j : Fin (p.count n)) : p.e j ∈ ({p.e j, Complex.I • p.e j} : Set Amp) :=
    mem_insert _ _
  have hImag (j : Fin (p.count n)) : Complex.I • p.e j ∈ ({p.e j, Complex.I • p.e j} : Set Amp) :=
    mem_insert_of_mem _ (mem_singleton _)
  refine ⟨fun a ha j => ⟨(hEach a ha j _ (hReal j)).1, (hEach a ha j _ (hImag j)).1,
    (hEach a ha j _ (hReal j)).2.1, (hEach a ha j _ (hImag j)).2.1⟩, fun m => ?_⟩
  choose D₁ hD₁ hSix₁ using fun j => annular_order_six_price (hAnnular j _ (hReal j))
  choose D₂ hD₂ hSix₂ using fun j => annular_order_six_price (hAnnular j _ (hImag j))
  let D := 1 + ∑ j, (D₁ j + D₂ j)
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => add_nonneg (hD₁ j) (hD₂ j))
  have hDJ (j : Fin (p.count n)) : D₁ j ≤ D ∧ D₂ j ≤ D := by
    have hJ := Finset.single_le_sum (f := fun i => D₁ i + D₂ i)
      (fun i _ => add_nonneg (hD₁ i) (hD₂ i)) (Finset.mem_univ j)
    have h' : D₁ j + D₂ j ≤ D := hJ.trans (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_add_of_nonneg_right (hD₂ j)).trans h', (le_add_of_nonneg_left (hD₁ j)).trans h'⟩
  have hEntrance (j : Fin (p.count n)) (f : Amp) (hf : f ∈ ({p.e j, Complex.I • p.e j} : Set Amp)) :
      xNorm (max m 6) (toEnergy units f) ≤ D * xNorm m (toEnergy units f) := by
    by_cases hm : 6 ≤ m
    · rw [max_eq_left hm]
      exact le_mul_of_one_le_left (xNorm_nonneg _ _) hD
    · rw [max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hm))]
      rcases mem_insert_iff.mp hf with h | h
      · rw [h]
        exact (hSix₁ j m).trans (mul_le_mul_of_nonneg_right (hDJ j).1 (xNorm_nonneg _ _))
      · rw [mem_singleton_iff.mp h]
        exact (hSix₂ j m).trans (mul_le_mul_of_nonneg_right (hDJ j).2 (xNorm_nonneg _ _))
  obtain ⟨G, hG, hPrice⟩ := hEndpointBound (max m 6) (le_max_right _ _)
  let H (j : Fin (p.count n)) :=
    xNorm m (toEnergy units (p.e j)) + xNorm m (toEnergy units (Complex.I • p.e j))
  let W := ∑ j, H j
  have hH (j : Fin (p.count n)) : 0 ≤ H j := add_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => hH j
  have hGD : 0 ≤ G * D := mul_nonneg hG (zero_le_one.trans hD)
  refine ⟨G * D * W, mul_nonneg hGD hW, G * D, hGD, fun a ha j => ?_⟩
  have hColumn (f : Amp) (hf : f ∈ ({p.e j, Complex.I • p.e j} : Set Amp)) :
      xNorm m (toEnergy units ((A.tangent a p.date).inverse f)) ≤ G * D * xNorm m (toEnergy units f) := by
    rw [← xNorm_eq_of_ae m (hEach a ha j f hf).2.2]
    calc
      _ ≤ xNorm (max m 6) (backward f (a-p.date)) :=
        (lower_X (le_max_left _ _) (hBackward a ha j f hf (max m 6))).2
      _ ≤ G * xNorm (max m 6) (toEnergy units f) := hPrice a ha j f hf
      _ ≤ G * (D * xNorm m (toEnergy units f)) := mul_le_mul_of_nonneg_left (hEntrance j f hf) hG
      _ = _ := (mul_assoc _ _ _).symm
  have hJ : H j ≤ W := Finset.single_le_sum (fun i _ => hH i) (Finset.mem_univ j)
  have hJ₁ : xNorm m (toEnergy units (p.e j)) ≤ W :=
    (le_add_of_nonneg_right (xNorm_nonneg _ (toEnergy units (Complex.I • p.e j)))).trans hJ
  have hJ₂ : xNorm m (toEnergy units (Complex.I • p.e j)) ≤ W :=
    (le_add_of_nonneg_left (xNorm_nonneg _ (toEnergy units (p.e j)))).trans hJ
  have h₁ := hColumn _ (hReal j)
  have h₂ := hColumn _ (hImag j)
  exact ⟨⟨h₁.trans (mul_le_mul_of_nonneg_left hJ₁ hGD),
    h₂.trans (mul_le_mul_of_nonneg_left hJ₂ hGD)⟩, h₁, h₂⟩

end QG.Scalar.Geometry.Dirichlet
