import QG.Scalar.Scattering.Products.LateSumColumn
import QG.Scalar.Scattering.Trees.Expansion.DatedPathEnd

/-! Transfer finite product approximations to the marked energy correction. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical

/-- A marked correction inherits the Cartesian approximation error and
the coefficient-weighted errors of the individual flight corrections. -/
theorem OrderedColumns.late_sum_correction {c : Constants} {x : Realized c}
    {p : Packets x} {S : Sectors x.H} {T : Op x.H} {f : Factors x} {w : Field x}
    {z : Residues p f w} {M : Ends z} {A : CollisionData} (hm : OrderedColumns S T M)
    (R : RadialProduct.Data p A f) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (ι : Type) [Fintype ι] (b : ι → ℂ) (g : ι → Fin n → Amp),
      (∀ i l, Amplitude (g i l)) →
      ∀ (j : EndKind n) (t : ℝ) (u : Sector n), Ordered (cartesian c u) →
      ∀ (v : ι → x.H.E) (e : ℝ),
        (∀ i, ‖markedEnergyCorrection M j t (invariant c (productLabel (g i))) -
          datedLower R.low t (x.F.free (-t) (v i))‖ ≤ e) →
        ‖markedEnergyCorrection M j t u - datedLower R.low t (x.F.free (-t) (∑ i, b i • v i))‖ ≤
          B * normSector (cartesian c u - ∑ i, b i • productLabel (g i)) + (∑ i, ‖b i‖)*e := by
  obtain ⟨B, hB, hColumn⟩ := hm.late_sum_column n
  refine ⟨B+B, add_nonneg hB hB, ?_⟩
  intro ι _ b g hg j t u hu v e he
  let q (i : ι) := invariant c (productLabel (g i))
  let cor := markedEnergyCorrection M j t
  let low (y : x.H.E) := datedLower R.low t (x.F.free (-t) y)
  let K := normSector (cartesian c u - ∑ i, b i • productLabel (g i))
  let d (k : EndKind n) := datedEnergyColumn M k t u - ∑ i, b i • datedEnergyColumn M k t (q i)
  have hCorrection : ‖cor u - ∑ i, b i • cor (q i)‖ ≤ (B+B)*K := by
    have hDecompose : cor u - ∑ i, b i • cor (q i) = d j - d none := by
      simp only [cor, markedEnergyCorrection, smul_sub, Finset.sum_sub_distrib, d]
      abel
    rw [hDecompose, add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (hColumn ι b g hg j t u hu) (hColumn ι b g hg none t u hu))
  have hFlight : ‖(∑ i, b i • cor (q i)) - low (∑ i, b i • v i)‖ ≤ (∑ i, ‖b i‖)*e := by
    have hMap : low (∑ i, b i • v i) = ∑ i, b i • low (v i) := by
      simp only [low, Fock.free, map_sum, map_smul]
    rw [hMap, ← Finset.sum_sub_distrib]
    simp only [← smul_sub, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, b i • cor (q i)) _).trans
    (add_le_add hCorrection hFlight)

end QG.Scalar.Scattering
