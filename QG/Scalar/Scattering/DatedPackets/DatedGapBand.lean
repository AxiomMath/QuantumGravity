import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Scattering.DatedPackets.DatedGapScale
import QG.Scalar.Scattering.Products.OrderedProductMotion
import QG.Scalar.Scattering.PhaseSpace.SpectatorSupport

/-! A common spectral ceiling for Cartesian packets and the exact two-single join. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- A Cartesian packet supported where every momentum has norm at most `R`
lies in the free energy projection through `n * ℏ * R`. -/
theorem datedGap_inject_legBall {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} {u : Sector n} {R : ℝ}
    (hu : supported {k : Shell n | ∀ i, ‖k i‖ ≤ R} (cartesian c u)) :
    boundedEnergy x ((n : ℝ) * c.hbar * R) (p.inject n u) := by
  apply (boundedEnergy_iff _ _).mpr
  intro m
  by_cases hm : n = m
  · subst m
    filter_upwards [p.same n u hu.1, symmetrize_support hu] with k hk hs hHigh
    rw [hk]
    by_contra hne
    obtain ⟨σ, hσ⟩ := hs hne
    have hlegs : ∀ i, ‖k (σ i)‖ ≤ R := hσ
    apply (not_le_of_gt hHigh)
    calc
      (freeTotal c.hbar k).1 = ∑ i, c.hbar * ‖k i‖ := by
        change (AddMonoidHom.fst ℝ Space3) (∑ i, c.hbar • (‖k i‖, k i)) = _
        rw [map_sum]
        rfl
      _ = ∑ i, c.hbar * ‖k (σ i)‖ :=
        (Equiv.sum_comp σ (fun i => c.hbar * ‖k i‖)).symm
      _ ≤ ∑ _ : Fin n, c.hbar * R :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlegs i) c.quantum.le
      _ = (n : ℝ) * c.hbar * R := by simp [mul_assoc]
  · exact (p.others n u hu.1 m hm).mono fun _ hk _ => hk

/-- Distinct lower band edges are allowed. Only the common upper edge
enters the energy estimate for the invariant product packet. -/
theorem datedGap_product_band {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} {g : Fin n → Amp} {a : Fin n → ℝ} {R : ℝ}
    (hg : ∀ i, Amplitude (g i)) (hBand : ∀ i, inBand (a i) R (g i)) :
    boundedEnergy x ((n : ℝ) * c.hbar * R)
      (p.inject n (invariant c (productLabel g))) := by
  apply datedGap_inject_legBall p
  refine ⟨ordered_productPacket c hg, ?_⟩
  have hCoord (i : Fin n) : ∀ᵐ k : Shell n ∂volume,
      ‖k i‖ ∉ Set.Icc (a i) R → g i (k i) = 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Space3))
      (i := i)).eventually (hBand i)
  filter_upwards [ae_cartesian_invariant c (productLabel g), ae_all_iff.mpr hCoord]
    with k hk hLegs hout
  rw [hk]
  change ¬ (∀ i, ‖k i‖ ≤ R) at hout
  obtain ⟨i, hi⟩ := not_forall.mp hout
  have hzero := hLegs i (fun hmem => hi hmem.2)
  funext j
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero])

/-- The same spectral ceiling holds for the actual split adjoint of two
injected singles. The factorial normalization commutes with the projection. -/
theorem datedGap_double_band {c : Constants} {x : Realized c} (p : Packets x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f g : Amp} {a b R : ℝ}
    (hf : Amplitude f) (hg : Amplitude g) (hPf : inBand a R f) (hPg : inBand b R g) :
    boundedEnergy x (2 * c.hbar * R)
      ((orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))) := by
  have hAmp (i : Fin 2) : Amplitude ((![f, g] : Fin 2 → Amp) i) := by
    fin_cases i
    · exact hf
    · exact hg
  have hBand (i : Fin 2) : inBand ((![a, b] : Fin 2 → ℝ) i) R ((![f, g] : Fin 2 → Amp) i) := by
    fin_cases i
    · exact hPf
    · exact hPg
  have hPacket : boundedEnergy x (2 * c.hbar * R) (p.inject 2 (invariant c (productLabel ![f, g]))) :=
    datedGap_product_band p hAmp hBand
  rw [datedGap_double p S hF hf hg]
  unfold boundedEnergy at hPacket ⊢
  rw [map_smul, hPacket]

end QG.Scalar.Scattering
