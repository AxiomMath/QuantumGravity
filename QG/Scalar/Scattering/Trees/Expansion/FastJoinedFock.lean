import QG.Scalar.Scattering.Trees.Expansion.FastJoinedColumn
import QG.Scalar.Scattering.Clustering.FastShiftChannels
import Mathlib.Algebra.Order.Chebyshev

/-! Strong Fock decay for sharp joined waves with finitely many branches per spin. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- Branchwise joined oscillatory decay in Cartesian L² implies strong
Fock convergence at a fixed sharp occupation. -/
theorem fastJoined_fock {c : Constants} {x : Realized c} {m : ℕ}
    {ι : Type} [Fintype ι] (v : ℕ → x.H.E) (hn : ∀ j, x.F.number.P {(m : ℝ)} (v j) = v j)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (cocompact ℝ))
    (f : ι → Spins m → ℕ → Shell m × Space3 → ℂ)
    (a : ι → Spins m → ℕ → Shell m → ℝ) (P : ι → Spins m → Shell m → Space3)
    {M : ι → Spins m → Shell m × Space3 → ℝ}
    (hP : ∀ b i, Measurable (P b i)) (ha : ∀ b i j, Measurable (a b i j))
    (hf : ∀ b i j, AEMeasurable (f b i j) ((volume : Measure (Shell m)).prod volume))
    (hM : ∀ b i, Integrable (M b i) ((volume : Measure (Shell m)).prod volume))
    (hbound : ∀ b i j, ∀ᵐ z ∂(volume : Measure (Shell m)).prod volume, ‖f b i j z‖ ≤ M b i z)
    (hMarginal : ∀ b i, MemLp (fun l => ∫ k : Space3, M b i (l, k)) 2 volume)
    (hsub : ∀ b i (s : ℕ → ℕ), StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g : Shell m × Space3 → ℂ, ∀ᵐ z ∂(volume : Measure (Shell m)).prod volume,
        Tendsto (fun j => f b i (s (r j)) z) atTop (𝓝 (g z)))
    (hwave : ∀ j, ∀ᵐ l ∂volume, ∀ i, x.F.wave m (v j) l i =
      ∑ b, ∫ k : Space3, cis (t j * (‖k‖ + ‖P b i l - k‖) + a b i j l) * f b i j (l, k)) :
    Tendsto v atTop (𝓝 0) := by
  let B (b : ι) (i : Spins m) (j : ℕ) (l : Shell m) := ∫ k : Space3,
    cis (t j * (‖k‖ + ‖P b i l - k‖) + a b i j l) * f b i j (l, k)
  have hbranch (b : ι) (i : Spins m) :
      (∀ j, MemLp (B b i j) 2 volume) ∧
      Tendsto (fun j => ∫ l, ‖B b i j l‖^2) atTop (𝓝 0) :=
    fastJoined_L2 volume (hP b i) ht (ha b i) (hf b i) (hM b i) (hbound b i)
      (hMarginal b i) (hsub b i)
  have hdiagonal (j : ℕ) : ‖v j‖^2 = (sectorInner (x.F.wave m (v j)) (x.F.wave m (v j))).re := by
    apply (fock_sector_diagonal_hasSum x.F (v j)).unique
    apply hasSum_single m
    intro n hn'
    have hz := fastSharp_other (hn j) hn'
    rw [Boson.sectorInner_congr hz hz, sectorInner_diag_re]
    simp
  have hspin (i : Spins m) (j : ℕ) : (∫ l, ‖x.F.wave m (v j) l i‖^2) ≤
      (Fintype.card ι : ℝ) * ∑ b, ∫ l, ‖B b i j l‖^2 := by
    rw [← integral_finsetSum Finset.univ
      (fun b _ => ((hbranch b i).1 j).integrable_norm_pow (by decide)), ← integral_const_mul]
    refine integral_mono_ae (((x.F.valid m (v j)).1 i).integrable_norm_pow (by decide))
      ((integrable_finsetSum Finset.univ
        (fun b _ => ((hbranch b i).1 j).integrable_norm_pow (by decide))).const_mul _) ?_
    filter_upwards [hwave j] with l hl
    rw [hl i]
    calc
      ‖∑ b, B b i j l‖^2 ≤ (∑ b, ‖B b i j l‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := by
        simpa only [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖B b i j l‖)
  have hsq (j : ℕ) : ‖v j‖^2 ≤
      ∑ i : Spins m, (Fintype.card ι : ℝ) * ∑ b, ∫ l, ‖B b i j l‖^2 := by
    rw [hdiagonal j, sectorInner_diag_re, integral_finsetSum Finset.univ
      (fun i _ => ((x.F.valid m (v j)).1 i).integrable_norm_pow (by decide))]
    exact Finset.sum_le_sum fun i _ => hspin i j
  have hsum : Tendsto (fun j => ∑ i : Spins m, (Fintype.card ι : ℝ) *
      ∑ b, ∫ l, ‖B b i j l‖^2) atTop (𝓝 0) := by
    have hsumBranch (i : Spins m) : Tendsto (fun j => ∑ b, ∫ l, ‖B b i j l‖^2) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun b _ => (hbranch b i).2)
    simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => (hsumBranch i).const_mul (Fintype.card ι : ℝ))
  have hsqLim : Tendsto (fun j => ‖v j‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => sq_nonneg _) hsq
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqLim.sqrt

end QG.Scalar.Scattering
