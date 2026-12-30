import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryIntegrable
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryForm
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCoreLimit

/-! Sum individual ordinary rest coefficients in the exact physical Wick form. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private spectatorActiveShell_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
open private eventually_norm_sub_sum_bound from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCoreLimit

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

private def ordinaryWickTerm (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n : ℕ)
    (u v : RestSum) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (P : Four) (z : SpectatorShells a b n) : ℂ :=
  conj (fixedTotalOccupationSumWave v (b+n) z.2 r) *
    fixedTotalOrdinaryCoeff A c S a b n i j k l r P z *
    fixedTotalOccupationSumWave u (a+n) z.1 l

private theorem ordinaryJacobian_cancel {P : Four} (hP : P ∈ futureCone) (a b n : ℕ) :
    ((invariantMass P ^ (2*(a+b+n)) : ℝ) : ℂ) *
      (((invariantMass P ^ (b+n))⁻¹ : ℝ) : ℂ) * (((invariantMass P ^ (a+n))⁻¹ : ℝ) : ℂ) =
        ((invariantMass P ^ (a+b) : ℝ) : ℂ) := by
  rw [show 2*(a+b+n) = (a+b)+(b+n)+(a+n) by omega]
  simp only [Complex.ofReal_inv, pow_add]
  have hm := Complex.ofReal_ne_zero.mpr (invariantMass_pos_of_future P hP).ne'
  field_simp [hm]
  push_cast
  ring

private theorem fixedTotalRestEntry_ordinary_expansion (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (u v : RestSum) (i : Spins (2+a)) (j : Spins (2+b))
    (z : SpectatorShells a b n) {P : Four} (hP : P ∈ futureCone) :
    ((invariantMass P ^ (2*(a+b+n)) : ℝ) : ℂ) *
      fixedTotalRestEntry (higherOrdinaryBlock A c S) P hP a b n u v i j z =
      ∑ k : Spins n, ∑ r : Spins (2+(b+n)), ∑ l : Spins (2+(a+n)),
        ordinaryWickTerm A c S a b n u v i j k l r P z := by
  let m := invariantMass P
  let jaco := ((m ^ (2*(a+b+n)) : ℝ) : ℂ)
  let U := (((m ^ (a+n))⁻¹ : ℝ) : ℂ)
  let V := (((m ^ (b+n))⁻¹ : ℝ) : ℂ)
  let scale := ((m ^ (a+b) : ℝ) : ℂ)
  have hcancel : jaco * V * U = scale := ordinaryJacobian_cancel hP a b n
  change jaco * fixedTotalRestEntry _ _ _ _ _ _ _ _ _ _ _ = _
  simp only [fixedTotalRestEntry, fixedTotalRestWave, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  let K := higherOrdinaryBlock A c S (2+a) (2+b)
    (shellAt (spectatorActiveShell a n z.1) m P) (shellAt (spectatorActiveShell b n z.2) m P) i j
  let fu (l : Spins (2+(a+n))) := fixedTotalSpinCoeff P z.1 l (appendSpins a n i k) *
    fixedTotalOccupationSumWave u (a+n) z.1 l
  let fv (r : Spins (2+(b+n))) := conj (fixedTotalSpinCoeff P z.2 r (appendSpins b n j k)) *
    conj (fixedTotalOccupationSumWave v (b+n) z.2 r)
  rw [fixedTotalShellEquiv_apply, fixedTotalShellEquiv_apply,
    spectatorActiveShell_shellAt, spectatorActiveShell_shellAt]
  simp only [transport, map_sum, map_mul]
  change jaco * (V * (∑ r, fv r) * K * (U * (∑ l, fu l))) = _
  calc
    _ = (jaco*V*U) * ((∑ r, fv r) * K * (∑ l, fu l)) := by ring
    _ = _ := by
      rw [hcancel, Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro l _
      unfold fv fu K scale m ordinaryWickTerm fixedTotalOrdinaryCoeff
      ring

private theorem measurable_higherOrdinaryBlock_entry (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) :
    Measurable (fun z : Shell (2+a) × Shell (2+b) =>
      higherOrdinaryBlock A c S (2+a) (2+b) z.1 z.2 i j) := by
  by_cases hd : 5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S
  · simpa only [higherOrdinaryBlock, ite_eq_left hd] using measurable_ordinaryBlock A c i j
  · simp [higherOrdinaryBlock, hd]

private def ordinaryWickFactor (a b n : ℕ) : ℂ :=
  ((Real.sqrt ((2+(a+n)).factorial * (2+(b+n)).factorial : ℝ) /
      (n.factorial * Real.sqrt ((2+a).factorial * (2+b).factorial : ℝ))) : ℝ)

private theorem fixedTotalLifted_ordinary_eq_restTerms (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (u v : RestSum) {P : Four} (hP : P ∈ futureCone)
    {D : ℝ} (hPD : P.1 ≤ D)
    (hbound : ∀ (i : Spins (2+a)) (j : Spins (2+b)), ∃ B ≥ (0 : ℝ),
      ∀ p q, total p = total q → (total p).1 ≤ D →
        ‖energyNormalizedOrdinary A c p q i j‖ * invariantMass (total p) ^ (a+b) ≤ B) :
    fixedTotalLifted (higherOrdinaryBlock A c S) P a b n
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) =
    ordinaryWickFactor a b n *
      ∑ i : Spins (2+a), ∑ j : Spins (2+b), ∑ k : Spins n,
        ∑ r : Spins (2+(b+n)), ∑ l : Spins (2+(a+n)),
          ∫ z, ordinaryWickTerm A c S a b n u v i j k l r P z ∂μ[a,b,n] := by
  rw [fixedTotalLifted_eq_restEntry (higherOrdinaryBlock A c S) P hP a b n u v
    (measurable_higherOrdinaryBlock_entry A c S a b)]
  let jaco := ((invariantMass P ^ (2*(a+b+n)) : ℝ) : ℂ)
  let d := ordinaryWickFactor a b n
  let F (i j) := fixedTotalRestEntry (higherOrdinaryBlock A c S) P hP a b n u v i j
  change jaco * d * (∑ i, ∑ j, ∫ z, F i j z ∂μ[a,b,n]) = _
  have hf (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
      (r : Spins (2+(b+n))) (l : Spins (2+(a+n))) :
      Integrable (ordinaryWickTerm A c S a b n u v i j k l r P) (μ[a,b,n]) := by
    obtain ⟨B,hB,hpoint⟩ := hbound i j
    exact integrable_fixedTotalOrdinaryCoeff A c S a b n i j k l r
      (u (a+n)) (v (b+n)) hB hpoint hP hPD
  calc
    _ = d * ∑ i, ∑ j, ∫ z, jaco * F i j z ∂μ[a,b,n] := by
      simp only [integral_const_mul, ← Finset.mul_sum]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have he : (∫ z, jaco * F i j z ∂μ[a,b,n]) =
          ∫ z, ∑ k, ∑ r, ∑ l, ordinaryWickTerm A c S a b n u v i j k l r P z ∂μ[a,b,n] :=
        integral_congr_ae (Eventually.of_forall fun z =>
          fixedTotalRestEntry_ordinary_expansion A c S a b n u v i j z hP)
      rw [he, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun l _ => hf i j k r l)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun l _ => hf i j k r l)]
      exact Finset.sum_congr rfl fun r _ => integral_finsetSum _ fun l _ => hf i j k r l

/-- The transported exact ordinary Wick block at fixed active arities and
spectator count converges uniformly against output tests of norm at most one. -/
theorem eventually_fixedTotalLifted_ordinary_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n : ℕ)
    {D : ℝ} (hbound : ∀ (i : Spins (2+a)) (j : Spins (2+b)), ∃ B ≥ (0 : ℝ),
      ∀ p q, total p = total q → (total p).1 ≤ D →
        ‖energyNormalizedOrdinary A c p q i j‖ * invariantMass (total p) ^ (a+b) ≤ B)
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (hQD : Q.1 < D) (u : RestSum) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in f, ∀ v : RestSum,
      ‖fixedTotalLifted (higherOrdinaryBlock A c S) (P x) a b n
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (P x) (hP x) u))
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (P x) (hP x) v)) -
        fixedTotalLifted (higherOrdinaryBlock A c S) Q a b n
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary Q hQ u))
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary Q hQ v))‖ ≤ η * ‖v‖ := by
  let d := ordinaryWickFactor a b n
  let J (R : Four) (v : RestSum) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
      (r : Spins (2+(b+n))) (l : Spins (2+(a+n))) :=
    ∫ z, ordinaryWickTerm A c S a b n u v i j k l r R z ∂μ[a,b,n]
  have hPt : ∀ᶠ x in f, (P x).1 ≤ D :=
    (((continuous_fst.tendsto Q).comp hPQ).eventually (Iio_mem_nhds hQD)).mono fun _ h => h.le
  have hi (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
      (r : Spins (2+(b+n))) (l : Spins (2+(a+n))) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ x in f, ∀ v : RestSum, ‖J (P x) v i j k r l - J Q v i j k r l‖ ≤ δ * ‖v‖ := by
    obtain ⟨B,hB,hpoint⟩ := hbound i j
    obtain ⟨e, he, hb⟩ := exists_fixedTotalOrdinaryCoeff_formError A c S a b n i j k l r
      hB hpoint hP hQ hPQ hQD (u (a+n))
    filter_upwards [hb, he.eventually (Iio_mem_nhds hδ), hPt] with x hx hex hPD
    intro v
    have hp : Integrable (ordinaryWickTerm A c S a b n u v i j k l r (P x)) (μ[a,b,n]) :=
      integrable_fixedTotalOrdinaryCoeff A c S a b n i j k l r
        (u (a+n)) (v (b+n)) hB hpoint (hP x) hPD
    have hq : Integrable (ordinaryWickTerm A c S a b n u v i j k l r Q) (μ[a,b,n]) :=
      integrable_fixedTotalOrdinaryCoeff A c S a b n i j k l r
        (u (a+n)) (v (b+n)) hB hpoint hQ hQD.le
    dsimp only [J]
    rw [← integral_sub hp hq]
    have h := hx.2 (v (b+n))
    simp only [mul_sub, sub_mul] at h
    simp only [ordinaryWickTerm, fixedTotalOccupationSumWave]
    exact h.trans ((mul_le_mul_of_nonneg_right hex.le (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v (b+n)) hδ.le))
  let δ := η / (‖d‖+1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hs : ∀ᶠ x in f, ∀ v : RestSum,
      ‖(∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J (P x) v i j k r l) -
        (∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J Q v i j k r l)‖ ≤ δ * ‖v‖ := by
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun i _ h₁ => ?_) norm_nonneg hδ
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun j _ h₂ => ?_) norm_nonneg h₁
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun k _ h₃ => ?_) norm_nonneg h₂
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun r _ h₄ => ?_) norm_nonneg h₃
    exact eventually_norm_sub_sum_bound _ norm _ _ (fun l _ h₅ => hi i j k r l h₅) norm_nonneg h₄
  filter_upwards [hs, hPt] with x hx hPD
  intro v
  rw [fixedTotalLifted_ordinary_eq_restTerms A c S a b n u v (hP x) hPD hbound,
    fixedTotalLifted_ordinary_eq_restTerms A c S a b n u v hQ hQD.le hbound]
  change ‖d * (∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J (P x) v i j k r l) -
    d * (∑ i, ∑ j, ∑ k, ∑ r, ∑ l, J Q v i j k r l)‖ ≤ η * ‖v‖
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (hx v) (norm_nonneg _)).trans ?_
  have hd : ‖d‖ * δ ≤ η := by
    calc
      _ ≤ (‖d‖+1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = η := by rw [mul_comm]; exact div_mul_cancel₀ η (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

end QG.Scalar.Scattering
