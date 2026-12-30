import QG.Scalar.Scattering.DatedPackets.FastTensorBranch
import QG.Scalar.Scattering.Trees.Expansion.FastJoinedFock
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Sharp two-particle support and norm decay for the joined tensor branches. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

private theorem fastTensorFock_branch_energy (c : Constants) {δ R : ℝ} (hR : 0 < R)
    (b : Fin 2) (W : Space3 × Space3 → ℂ) (g : Sector 3) (i : Spins 3)
    (hsupport : ∀ p, g p i ≠ 0 → ∀ j, ‖p j‖ ∈ Set.Icc δ R)
    (q : Shell 2) (k : Space3) (hbranch : fastTensorBranch b W g i (q, k) ≠ 0) :
    (freeTotal c.hbar q).1 ≤ 4 * c.hbar * R := by
  let p : Shell 3 := ![k, q b - k, q (Fin.rev b)]
  have hg : g p i ≠ 0 := by
    intro hzero
    apply hbranch
    change W (k, q b - k) * g p i = 0
    rw [hzero, mul_zero]
  have h₀ : ‖k‖ ≤ R := (hsupport p hg 0).2
  have h₁ : ‖q b - k‖ ≤ R := (hsupport p hg 1).2
  have h₂ : ‖q (Fin.rev b)‖ ≤ R := (hsupport p hg 2).2
  have hb : ‖q b‖ ≤ 2 * R := by
    calc
      ‖q b‖ = ‖k + (q b - k)‖ := by rw [show k + (q b - k) = q b by abel]
      _ ≤ ‖k‖ + ‖q b - k‖ := norm_add_le _ _
      _ ≤ 2 * R := by linarith
  have hslot (j b' : Fin 2) : j = b' ∨ j = Fin.rev b' := by
    fin_cases j <;> fin_cases b' <;> decide
  have hq (j : Fin 2) : ‖q j‖ ≤ 2 * R := by
    rcases hslot j b with rfl | hj
    · exact hb
    · rw [hj]
      linarith
  rw [freeTotal_time, Fin.sum_univ_two, ← mul_add]
  calc
    _ ≤ c.hbar * (2 * R + 2 * R) :=
      mul_le_mul_of_nonneg_left (add_le_add (hq 0) (hq 1)) c.quantum.le
    _ = _ := by ring

/-- An oscillating sum of joined annular tensor branches is supported at bounded
energy and in tensor spins at occupation two, and converges strongly to zero. -/
theorem fastTensor_fock {c : Constants} (x : Realized c) (v : ℕ → x.H.E)
    (hn : ∀ l, x.F.number.P {2} (v l) = v l)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (cocompact ℝ))
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {ι : Type} [Fintype ι] (b : ι → Fin 2) (i : ι → Spins 2 → Spins 3)
    (a : ι → Spins 2 → ℕ → Shell 2 → ℝ) (ha : ∀ d s l, Measurable (a d s l))
    (W : ι → Spins 2 → ℕ → Space3 × Space3 → ℂ) (C : ι → Spins 2 → ℝ)
    (hC : ∀ d s, 0 ≤ C d s) (hW : ∀ d s l, Measurable (W d s l))
    (hprice : ∀ d s l (p : Space3 × Space3), ‖p.1‖ ∈ Set.Icc δ R → ‖p.2‖ ∈ Set.Icc δ R →
      p.1 + p.2 ≠ 0 → ‖W d s l p‖ ≤ C d s / Real.sqrt ‖p.1 + p.2‖)
    (hWlim : ∀ d s, ∃ V : Space3 × Space3 → ℂ,
      ∀ᵐ p ∂volume, Tendsto (fun l => W d s l p) atTop (𝓝 (V p)))
    (hspin : ∀ d s, (∃ j, s j = sc) → ∀ l p, W d s l p = 0)
    (g : ι → ℕ → Sector 3) (B : ι → ℝ) (hB : ∀ d, 0 < B d)
    (hg : ∀ d l j, Measurable (fun k => g d l k j))
    (hsize : ∀ d l k j, ‖g d l k j‖ ≤ B d)
    (hsupport : ∀ d l k j, g d l k j ≠ 0 → ∀ e, ‖k e‖ ∈ Set.Icc δ R)
    (hcompact : ∀ d (s : ℕ → ℕ), StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g' : Sector 3, ∀ k j, Tendsto (fun l => g d (s (r l)) k j) atTop (𝓝 (g' k j)))
    (hWave : ∀ l, ∀ᵐ q ∂volume, ∀ s, x.F.wave 2 (v l) q s =
      ∑ d, ∫ k : Space3, cis (t l * (‖k‖ + ‖q (b d) - k‖) + a d s l q) *
        fastTensorBranch (b d) (W d s l) (g d l) (i d s) (q, k)) :
    (∀ l, boundedEnergy x (4 * c.hbar * R) (v l)) ∧
      (∀ l, ∀ᵐ q ∂volume, ∀ s, x.F.wave 2 (v l) q s ≠ 0 → ∀ j, s j ≠ sc) ∧
      Tendsto v atTop (𝓝 0) := by
  classical
  let f (d : ι) (s : Spins 2) (l : ℕ) :=
    fastTensorBranch (b d) (W d s l) (g d l) (i d s)
  change ∀ l, ∀ᵐ q ∂volume, ∀ s, x.F.wave 2 (v l) q s =
    ∑ d, ∫ k : Space3, cis (t l * (‖k‖ + ‖q (b d) - k‖) + a d s l q) * f d s l (q, k)
    at hWave
  refine ⟨?_, ?_, ?_⟩
  · intro l
    let D := 4 * c.hbar * R
    have hOut (n : ℕ) :
        ∀ᵐ q ∂volume, D < (freeTotal c.hbar q).1 → x.F.wave n (v l) q = 0 := by
      rcases eq_or_ne n 2 with rfl | hn'
      · filter_upwards [hWave l] with q hq hhigh
        have hzero (d : ι) (s : Spins 2) (k : Space3) : f d s l (q, k) = 0 := by
          by_contra hz
          exact (not_le_of_gt hhigh) (fastTensorFock_branch_energy c hR (b d) (W d s l)
            (g d l) (i d s) (fun p hp => hsupport d l p (i d s) hp) q k hz)
        funext s
        rw [hq s]
        simp only [hzero, mul_zero, integral_zero, Finset.sum_const_zero, Pi.zero_apply]
      · exact (fastSharp_other (i := 2) (hn l) hn').mono fun _ hq _ => hq
    unfold boundedEnergy
    apply wave_extensionality x.F
    intro n
    filter_upwards [energy_wave x (measurableSet_Iic (a := D)) n (v l), hOut n] with q hq ho
    by_cases h : (freeTotal c.hbar q).1 ≤ D
    · simpa only [Set.mem_Iic, ite_eq_left h] using hq
    · simpa only [Set.mem_Iic, ite_eq_right h, ho (lt_of_not_ge h)] using hq
  · intro l
    filter_upwards [hWave l] with q hq
    intro s hqnonzero j hj
    apply hqnonzero
    rw [hq s]
    have hzero (d : ι) (k : Space3) : f d s l (q, k) = 0 := by
      simp only [f, fastTensorBranch, hspin d s ⟨j, hj⟩, zero_mul]
    simp only [hzero, mul_zero, integral_zero, Finset.sum_const_zero]
  · have hbranch (d : ι) (s : Spins 2) :=
      fastTensor_branch (b d) (i d s) hδ hR (hB d) (hC d s)
        (W d s) (hW d s) (hprice d s) (hWlim d s) (g d) (hg d) (hsize d) (hsupport d)
        (hcompact d)
    choose M hM hbound hMarginal hsub using fun d s => (hbranch d s).2
    exact fastJoined_fock v hn t ht f a (fun d _ q => q (b d)) (M := M)
      (fun d _ => measurable_pi_apply (b d)) ha (fun d s j => (hbranch d s).1 j)
      hM hbound hMarginal hsub hWave

end QG.Scalar.Scattering
