import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Flow.ScaleInterpolation
import QG.Scalar.Geometry.Dirichlet.VariationQuotient

/-! Uniform square-root Cauchy control of Hamiltonian difference quotients for curves of initial data. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

universe u
variable {c : Constants}

/-- The physical Cauchy rate of initial data quotients propagates uniformly
on a common solved interval, with uniform order-three and order-eight bounds. -/
theorem HamiltonianBranch.curve_quotient (H : HamiltonianBranch c) :
    ∃ r > 0, r ≤ H.radius ∧
      ∀ {ι : Type u} {T ρ L : ℝ} {S : Set ι} {x : ℝ → ι → Amp} {u : ℝ → ι → ℝ → Amp},
        0 ≤ T → 0 < ρ → 0 ≤ L →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → SmoothEnergy (x h i)) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → normAmp (x h i - x 0 i) ≤ L * |h|) →
        (∀ i ∈ S, ∀ a b : ℝ, a ≠ 0 → |a| ≤ ρ → b ≠ 0 → |b| ≤ ρ →
          normAmp (variationQuotient a (x a i) (x 0 i) -
            variationQuotient b (x b i) (x 0 i)) ≤ L * (Real.sqrt |a| + Real.sqrt |b|)) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → solves r H.gradient.grad (x h i) (u h i) T) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → ∀ t, |t| ≤ T →
          ∀ m ∈ ({3, 8} : Finset ℕ), xNorm m (u h i t) ≤ L) →
        ∃ C > 0, ∀ i ∈ S, ∀ a b : ℝ, a ≠ 0 → |a| ≤ ρ → b ≠ 0 → |b| ≤ ρ →
          ∀ t, |t| ≤ T →
            normAmp (variationQuotient a (u a i t) (u 0 i t) -
              variationQuotient b (u b i t) (u 0 i t)) ≤ C * (Real.sqrt |a| + Real.sqrt |b|) := by
  obtain ⟨s, hs, _, V, hV, hspeed⟩ := H.gradient.hamiltonian_speed
  obtain ⟨q, hq, _, hquotient⟩ := H.gradient.variation_quotient_bound
  let r := min H.radius (min s q)
  have hrH : r ≤ H.radius := min_le_left _ _
  have hrs : r ≤ s := (min_le_right H.radius (min s q)).trans (min_le_left s q)
  have hrq : r ≤ q := (min_le_right H.radius (min s q)).trans (min_le_right s q)
  refine ⟨r, lt_min H.positive (lt_min hs hq), hrH, ?_⟩
  intro ι T ρ L S x u hT hρ hL _ hdata hinit hsolves hbounded
  obtain ⟨K, hK, hstable⟩ := H.stable
  let D := 2 * L * Real.exp (K * L * T)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg zero_le_two hL) (Real.exp_pos _).le
  let B := Real.sqrt (D ^ 3 * (2 * L))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = D ^ 3 * (2 * L) :=
    Real.sq_sqrt (mul_nonneg (pow_nonneg hD _) (mul_nonneg zero_le_two hL))
  let A (h : ℝ) := Real.sqrt (B * |h| * Real.sqrt |h|)
  have hA (h : ℝ) : 0 ≤ A h := Real.sqrt_nonneg _
  have hAsq (h : ℝ) : A h ^ 2 = B * |h| * Real.sqrt |h| :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hB (abs_nonneg _)) (Real.sqrt_nonneg _))
  obtain ⟨C, hC, hbound⟩ := hquotient T (V * L) hT (mul_nonneg hV.le hL)
  refine ⟨C * (L + B) + 1, by positivity, ?_⟩
  intro i hi
  let U (h : ℝ) := u h i
  have hsolve (h : ℝ) (hh : |h| ≤ ρ) := hsolves i hi h hh
  have hboundAt (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T)
      (m : ℕ) (hm : m ∈ ({3, 8} : Finset ℕ)) := hbounded i hi h hh t ht m hm
  have hzero : |(0 : ℝ)| ≤ ρ := by simpa only [abs_zero] using hρ.le
  have h0 : solves r H.gradient.grad (x 0 i) (U 0) T := hsolve 0 hzero
  have h₃ (t : ℝ) (ht : |t| ≤ T) : xNorm 3 (U 0 t) ≤ L :=
    hboundAt 0 hzero t ht 3 (by simp)
  have hv (t : ℝ) (ht : |t| ≤ T) :
      ‖coordinates 2 (vectorField (H.gradient.grad (U 0 t)))‖ ≤ V * L := by
    obtain ⟨hball, hsmooth, _⟩ := h0.2 t (abs_le.mp ht)
    obtain ⟨hX, hnorm⟩ := hspeed (U 0 t) ⟨hball.1, hball.2.trans_le hrs⟩ hsmooth
    exact (coordinates_norm_le_xNorm hX).trans
      (hnorm.trans (mul_le_mul_of_nonneg_left (h₃ t ht) hV.le))
  have hweak (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T) :
      normAmp (U h t - U 0 t) ≤ D * |h| := by
    calc
      _ ≤ 2 * normAmp (x h i - x 0 i) * Real.exp (K * L * |t|) :=
        hstable hrH (hsolve h hh) h0 h₃ t ht
      _ ≤ 2 * (L * |h|) * Real.exp (K * L * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hdata i hi h hh) zero_le_two)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (mul_nonneg hK.le hL)))
          (Real.exp_pos _).le (mul_nonneg zero_le_two (mul_nonneg hL (abs_nonneg _)))
      _ = D * |h| := by dsimp only [D]; ring
  have hcoord (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T) :
      ‖coordinates 2 (U h t) - coordinates 2 (U 0 t)‖ ≤ A h := by
    have hSh := ((hsolve h hh).2 t (abs_le.mp ht)).2.1
    have hS₀ := (h0.2 t (abs_le.mp ht)).2.1
    have hS : SmoothEnergy (U h t - U 0 t) := fun m => x_sub (hSh m) (hS₀ m)
    have h₈ : xNorm 8 (U h t - U 0 t) ≤ 2 * L := by
      calc
        _ ≤ xNorm 8 (U h t) + xNorm 8 (U 0 t) := xNorm_sub_le_add (hSh 8) (hS₀ 8)
        _ ≤ L + L := add_le_add (hboundAt h hh t ht 8 (by simp))
          (hboundAt 0 hzero t ht 8 (by simp))
        _ = _ := (two_mul L).symm
    rw [← coordinates_sub (hSh 2) (hS₀ 2)]
    refine (coordinates_norm_le_xNorm (hS 2)).trans ?_
    have hfour : xNorm 2 (U h t - U 0 t) ^ 4 ≤ A h ^ 4 := by
      calc
        _ ≤ normAmp (U h t - U 0 t) ^ 3 * xNorm 8 (U h t - U 0 t) :=
          xNorm_interp_four (m := 2) hS
        _ ≤ (D * |h|) ^ 3 * (2 * L) :=
          mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hweak h hh t ht) 3) h₈
            (xNorm_nonneg _ _) (pow_nonneg (mul_nonneg hD (abs_nonneg _)) _)
        _ = A h ^ 4 := by
          rw [show A h ^ 4 = (A h ^ 2) ^ 2 by ring, hAsq]
          calc
            _ = (D ^ 3 * (2 * L)) * |h| ^ 2 * |h| := by ring
            _ = B ^ 2 * |h| ^ 2 * (Real.sqrt |h|) ^ 2 := by
              rw [hBsq, Real.sq_sqrt (abs_nonneg _)]
            _ = _ := by ring
    apply le_of_sq_le_sq _ (hA h)
    apply le_of_sq_le_sq _ (sq_nonneg (A h))
    simpa only [← pow_mul] using hfour
  have hratio (h : ℝ) (hh : h ≠ 0) : |h|⁻¹ * A h ^ 2 = B * Real.sqrt |h| := by
    rw [hAsq, ← mul_assoc, mul_left_comm |h|⁻¹ B, inv_mul_cancel₀ (abs_ne_zero.mpr hh), mul_one]
  intro a b ha hρa hb hρb t ht
  have h := hbound hrq h0 (hsolve a hρa) (hsolve b hρb) hv a b (A a) (A b)
    (hA a) (hA b) (fun τ hτ => ⟨hcoord a hρa τ hτ, hcoord b hρb τ hτ⟩) t ht
  rw [hratio a ha, hratio b hb] at h
  calc
    _ ≤ C * (normAmp (variationQuotient a (x a i) (x 0 i) -
        variationQuotient b (x b i) (x 0 i)) + B * Real.sqrt |a| + B * Real.sqrt |b|) := h
    _ ≤ C * (L * (Real.sqrt |a| + Real.sqrt |b|) + B * Real.sqrt |a| + B * Real.sqrt |b|) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hinit i hi a b ha hρa hb hρb) le_rfl) le_rfl) hC.le
    _ = C * (L + B) * (Real.sqrt |a| + Real.sqrt |b|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end QG.Scalar.Geometry
