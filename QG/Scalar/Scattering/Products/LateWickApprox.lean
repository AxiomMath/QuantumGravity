import QG.Scalar.Scattering.Products.LateProductChange
import QG.Scalar.Scattering.Products.LateWickProduct

/-! Pass to approximate inverses of the measured residues. Only the
trial inverse needs pointwise regularity. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private residue_norm_bounds from QG.Scalar.Scattering.Products.ResidueUndo

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H}
    {T : Op x.H} {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}

/-- The original end on an arbitrary bounded family of product labels
is approximated at the cost of the one-leg residue error and the joined
Wick terms. The same estimate holds for both signs of the date. -/
theorem OrderedColumns.late_wick_approx (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {δ D ε e t : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| * ε^24 → e ∈ Icc (0 : ℝ) 1 →
      ∀ (j : Fin n → MarkKind) (a g : Fin n → Amp),
      (∀ i, Amplitude (a i)) → (∀ i, normAmp (a i) ≤ K) →
      (∀ i, LateLeg (g i) δ D) → (∀ i, normAmp (a i - z.z (j i) (g i)) ≤ e) →
      ‖x.J.symm (M.C n j t (invariant c (productLabel a))) -
        fieldNormalized (x := x) S 2 (fun i => cutMark (lateShear c) S B (j i) (g i)) t‖ ≤
          C*(e+D*ε/δ^15) := by
  obtain ⟨A,hA,hchange⟩ := hm.late_product_change n (K+1) (by positivity)
  obtain ⟨C,hC,hWick⟩ := hm.late_wick_product hT B hx n (2*(K+1)) (by positivity)
  refine ⟨A+C,by positivity,?_⟩
  intro δ D ε e t hδ hD hε ht he j a g ha hK' hg hDiff
  let b := fun i => z.z (j i) (g i)
  have hb (i) : Amplitude (b i) := (z.positive _ _ (hg i).valid).1
  have hB (i) : normAmp (b i) ≤ K+1 := by
    have h := hDiff i
    rw [← single_norm p (amplitude_sub (ha i) (hb i)), single_sub p (ha i) (hb i)] at h
    rw [← single_norm p (hb i)]
    have h₁ := norm_sub_norm_le (p.single (b i)) (p.single (a i))
    rw [norm_sub_rev, single_norm p (ha i)] at h₁
    linarith only [h₁,h,he.2,hK' i]
  have hN (i) : normAmp (g i) ≤ 2*(K+1) :=
    (residue_norm_bounds z (j i) (hg i).valid).1.trans
      (mul_le_mul_of_nonneg_left (hB i) (by norm_num))
  have hcol := hchange j t a b ha hb
    (fun i => (hK' i).trans (le_add_of_nonneg_right zero_le_one)) hB e he.1 hDiff
  let U (v : Fin n → Amp) := x.J.symm (M.C n j t (invariant c (productLabel v)))
  have huv : ‖U a - U b‖ ≤ A*e := by
    rw [show U a - U b = _ from (map_sub x.J.symm _ _).symm, x.J.symm.norm_map]
    exact hcol
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U b) _).trans
    ((add_le_add huv (hWick hδ hD hε ht j g hg hN)).trans ?_)
  rw [show C/δ^15*D*ε = C*(D*ε/δ^15) by ring, mul_add (A+C)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) he.1)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA)
      (div_nonneg (mul_nonneg hD hε.1.le) (pow_nonneg hδ.1.le _)))

end QG.Scalar.Scattering
