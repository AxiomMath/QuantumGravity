import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandPairing
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlice
import QG.Scalar.Scattering.PhaseSpace.Spectator

/-! Exact square norm of slices with one fixed invariant spectator. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

private theorem softSliceSquare_diagonal (c : Constants) {n : ℕ} (v : Sector n) :
    (∫ k, onShell k * ∑ i, ‖v k i‖ ^ 2) = normSector (cartesian c v) ^ 2 ∧
      ((∀ i, MemLp (fun k => cartesian c v k i) 2 volume) →
        Integrable (fun k => onShell k * ∑ i, ‖v k i‖ ^ 2) volume) := by
  let g (k : Shell n) := onShell k * ∑ i, ‖v k i‖ ^ 2
  have hg (k : Shell n) :
      (onShell k : ℂ) * (∑ i, conj (v k i) * v k i) = (g k : ℂ) := by
    simp only [g, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
  obtain ⟨he, hi⟩ := softBand_pairing_exact c v v
  simp_rw [hg, integral_complex_ofReal] at he
  constructor
  · change (∫ k, g k) = _
    rw [normSector, Real.sq_sqrt (sectorInner_diag_nonneg _), ← he, Complex.ofReal_re]
  · intro hv
    have hI := hi hv hv
    simp_rw [hg] at hI
    simpa using hI.re

private theorem softSliceSquare_component (c : Constants) {u : Sector 3}
    (h : ∀ i, MemLp (fun k => cartesian c u k i) 2 volume) (i : Spins 3) :
    Integrable (fun k => onShell k * ‖u k i‖ ^ 2) volume := by
  let v : Sector 3 := fun k j => if j = i then u k j else 0
  have hv (j : Spins 3) : MemLp (fun k => cartesian c v k j) 2 volume := by
    by_cases hj : j = i
    · simpa [v, cartesian, hj] using h j
    · simp [v, cartesian, hj]
  simpa [v, apply_ite (fun z : ℂ => ‖z‖ ^ (2 : ℕ))] using
    (softSliceSquare_diagonal c v).2 hv

private theorem softSliceSquare_cartesian (c : Constants) (u : Sector 3)
    {k : Shell 1} (hk : ∀ i, k i ≠ 0) (q : Shell 2) (i : Spins 2) (j : Spins 1) :
    cartesian c (softSlice u k j) q i =
      (jac c k : ℂ) * cartesian c u (Fin.append q (c.hbar⁻¹ • k)) (Fin.append i j) := by
  have hS (s : ℝ) (r : Shell 2) (z : Shell 1) :
      s • Fin.append r z = Fin.append (s • r) (s • z) := by
    funext a
    exact Fin.addCases (motive := fun b =>
      (s • Fin.append r z) b = Fin.append (s • r) (s • z) b)
      (fun _ => by simp) (fun _ => by simp) a
  have hJ (r : Shell 2) (z : Shell 1) : jac c (Fin.append r z) = jac c r * jac c z := by
    simp only [jac, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hj : (jac c k : ℂ) ≠ 0 := by
    intro hz
    have hz' := onShell_mul_jac_sq c hk
    rw [Complex.ofReal_eq_zero] at hz
    simp [hz] at hz'
    exact (pow_ne_zero 3 c.quantum.ne') hz'.symm
  simp only [cartesian, softSlice, hS, smul_inv_smul₀ c.quantum.ne', hJ, Complex.ofReal_mul]
  rw [← div_div, ← mul_div_assoc, mul_comm (jac c k : ℂ)]
  exact (mul_div_cancel_right₀ _ hj).symm

/-- Fixing the last invariant momentum gives square-integrable active slices
almost everywhere and preserves the full Cartesian norm after integrating them. -/
theorem softSlice_square (c : Constants) {u : Sector 3}
    (h : ∀ i, MemLp (fun k => cartesian c u k i) 2 volume) :
    (∀ j : Spins 1, (∀ᵐ k : Shell 1 ∂volume,
        ∀ i, MemLp (fun q => cartesian c (softSlice u k j) q i) 2 volume) ∧
      Integrable (fun k : Shell 1 => onShell k * normSector (cartesian c (softSlice u k j)) ^ 2)
        volume) ∧
    (∑ j : Spins 1, ∫ k : Shell 1, onShell k * normSector (cartesian c (softSlice u k j)) ^ 2) =
      normSector (cartesian c u) ^ 2 := by
  let A (z : Shell 2 × Shell 1) := Fin.append z.1 z.2
  have hA : MeasurePreserving A ((volume : Measure (Shell 2)).prod volume) volume :=
    fin_append_volume_preserving 2 1
  have hSections (j : Spins 1) : ∀ᵐ k : Shell 1 ∂volume,
      ∀ i, MemLp (fun q => cartesian c (softSlice u k j) q i) 2 volume := by
    have hCart (i : Spins 2) : ∀ᵐ k : Shell 1 ∂volume,
        MemLp (fun q => cartesian c u (A (q, k)) (Fin.append i j)) 2 volume := by
      have hprod := (h (Fin.append i j)).comp_measurePreserving hA
      filter_upwards [hprod.aestronglyMeasurable.prodMk_right,
        (hprod.integrable_norm_pow (by decide : 2 ≠ 0)).prod_left_ae] with k hkMeas hkInt
      exact (memLp_two_iff_integrable_sq_norm hkMeas).mpr hkInt
    have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 1))
      (inv_ne_zero c.quantum.ne')
    filter_upwards [ae_shell_leg_ne_zero 1, hscale.ae (ae_all_iff.mpr hCart)] with k hk hSlice i
    simp_rw [softSliceSquare_cartesian c u hk]
    exact (hSlice i).const_mul _

  let G (j : Spins 1) (k : Shell 3) := onShell k * ∑ i : Spins 2, ‖u k (Fin.append i j)‖ ^ 2
  have hG (j : Spins 1) : Integrable (G j) volume := by
    simpa only [G, Finset.mul_sum] using
      (integrable_finsetSum Finset.univ fun i _ => softSliceSquare_component c h (Fin.append i j))
  let B (j : Spins 1) (z : Shell 2 × Shell 1) := G j (A z)
  have hB (j : Spins 1) : Integrable (B j) ((volume : Measure (Shell 2)).prod volume) :=
    hA.integrable_comp_of_integrable (hG j)
  have hOn (q : Shell 2) (k : Shell 1) : onShell (Fin.append q k) = onShell q * onShell k := by
    simp only [onShell, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hSlice (j : Spins 1) : (fun k => ∫ q, B j (q, k)) =
      fun k => onShell k * normSector (cartesian c (softSlice u k j)) ^ 2 := by
    funext k
    rw [← (softSliceSquare_diagonal c (softSlice u k j)).1, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by simp only [B, G, A, softSlice, hOn, mul_assoc, mul_left_comm]

  refine ⟨fun j => ⟨hSections j, ?_⟩, ?_⟩
  · rw [← hSlice j]
    exact (hB j).integral_prod_right
  calc
    _ = ∑ j, ∫ z, B j z ∂(volume : Measure (Shell 2)).prod volume := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hSlice j, integral_prod_symm _ (hB j)]
    _ = ∑ j, ∫ k, G j k := by
      apply Finset.sum_congr rfl
      intro j _
      change (∫ z, (G j ∘ A) z ∂(volume : Measure (Shell 2)).prod volume) = _
      have hm : AEStronglyMeasurable (G j) (((volume : Measure (Shell 2)).prod volume).map A) := by
        rw [hA.map_eq]
        exact (hG j).aestronglyMeasurable
      calc
        _ = ∫ k, G j k ∂((volume : Measure (Shell 2)).prod volume).map A :=
          (integral_map hA.measurable.aemeasurable hm).symm
        _ = _ := by rw [hA.map_eq]
    _ = ∫ k, onShell k * ∑ i, ‖u k i‖ ^ 2 := by
      rw [← integral_finsetSum _ (fun j _ => hG j)]
      apply integral_congr_ae
      apply ae_of_all
      intro k
      simp only [G, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact (((Fin.appendEquiv (α := Component) 2 1).sum_comp
        (fun i => ‖u k i‖ ^ 2)).symm.trans
        (Fintype.sum_prod_type (fun t : Spins 2 × Spins 1 =>
          ‖u k (Fin.append t.1 t.2)‖ ^ 2))).symm
    _ = _ := (softSliceSquare_diagonal c u).1

end QG.Scalar.Scattering
