import QG.Scalar.Scattering.DatedPackets.DatedGapMatrix

/-! Eventual finite summation of the dated tensor matrices on hard daughters. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private cutDyad cutDyad_pos from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private theorem gapDyad_mono (first : ℕ) : Monotone (cutDyad first) :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h _)

private theorem gapFilter_prefix (cut : ShearCut) (D : RareGapCut) {r : ℝ}
    (hr : 0 < r) (N : ℕ) (hN : r⁻¹ ≤ cutDyad D.first N) (z : Space3 × Space3)
    (hz : r ≤ ‖z.1‖) :
    rareGapFilter cut D 1 z = ∑ n ∈ Finset.range N, rareReturn_gapShell cut D n z := by
  have hzero (n : ℕ) (hn : n ∉ Finset.range N) : rareReturn_gapShell cut D n z = 0 := by
    by_contra h
    have hNn : N ≤ n := Nat.le_of_not_gt fun hlt => hn (Finset.mem_range.mpr hlt)
    have hUpper : ‖z.1‖ < (cutDyad D.first n)⁻¹ :=
      ((rareReturn_gapShell_support cut D n z h).2.2.1 0).2
    have hBound : (cutDyad D.first n)⁻¹ ≤ r :=
      (inv_le_comm₀ (cutDyad_pos _ _) hr).mpr (hN.trans (gapDyad_mono _ hNn))
    exact (not_lt_of_ge (hBound.trans hz)) hUpper
  simpa only [rareGapFilter, inv_one, one_smul, rareReturn_gapShell] using tsum_eq_sum hzero

/-- The fixed hard daughter annulus meets only a finite prefix of the gap
schedule. The two ordered kernels of the full filter are integrable, and
every sufficiently long partial sum gives their exact matrix pairing. -/
theorem datedGap_filter {c : Constants} {x : Realized c} {S : Sectors x.H}
    (p : Packets x) (hF : x.F = S.fock c.hbar) (cut : ShearCut) (D : RareGapCut)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (hfTT : TensorOnly f) (hgTT : TensorOnly g)
    {r R : ℝ} (hr : 0 < r) (hfb : inBand r R f) (hgb : inBand r R g)
    (d : Axis × Axis) (h : Space3 → ℂ)
    (hu : Amplitude (fun k => h k • screenCoordinate (tt d.1 d.2) k)) :
    let u : Amp := fun k => h k • screenCoordinate (tt d.1 d.2) k
    let K (f g : Amp) (a b : Axis × Axis) (z : Space3 × Space3) :=
      (rareGapFilter cut D 1 z : ℂ) * conj (fastTensorGap c a b d z) *
        f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1+z.2))
    (∀ᶠ N : ℕ in atTop, (∑ n ∈ Finset.range N,
      ⟪datedGapDaughters p S cut D n (p.single u),
        (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ) =
      (c.hbar : ℂ)⁻¹ * ∑ a : Axis × Axis, ∑ b : Axis × Axis,
        ∫ z, (K f g a b z + K g f a b z)) ∧
      ∀ a b, Integrable (K f g a b) ∧ Integrable (K g f a b) := by
  intro u K
  let Kshell (n : ℕ) (f g : Amp) (a b : Axis × Axis) (z : Space3 × Space3) :=
    (rareReturn_gapShell cut D n z : ℂ) * conj (fastTensorGap c a b d z) *
      f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1+z.2))
  have hGrowth := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨M, hM⟩ := (hGrowth.eventually_ge_atTop r⁻¹).exists
  have hM' : r⁻¹ ≤ cutDyad D.first M :=
    hM.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have hInt (n : ℕ) (a b : Axis × Axis) :
      Integrable (Kshell n f g a b) ∧ Integrable (Kshell n g f a b) :=
    ⟨(datedGap_tensor c cut D n hf hg hfTT hgTT d h hu).2 a b,
      (datedGap_tensor c cut D n hg hf hgTT hfTT d h hu).2 a b⟩
  have hPrefix (N : ℕ) (hN : r⁻¹ ≤ cutDyad D.first N) {w v : Amp} (hw : inBand r R w)
      (a b : Axis × Axis) : K w v a b =ᵐ[volume]
        fun z => ∑ n ∈ Finset.range N, Kshell n w v a b z := by
    have hFirst : ∀ᵐ z : Space3 × Space3 ∂volume, ‖z.1‖ ∉ Set.Icc r R → w z.1 = 0 := by
      rw [Measure.volume_eq_prod]
      exact quasiMeasurePreserving_fst.ae hw
    filter_upwards [hFirst] with z hz
    by_cases hb : ‖z.1‖ ∈ Set.Icc r R
    · simp only [K, Kshell, gapFilter_prefix cut D hr N hN z hb.1,
        Complex.ofReal_sum, Finset.sum_mul]
    · have h₀ : w z.1 (tt a.1 a.2) = 0 := congrFun (hz hb) (tt a.1 a.2)
      simp only [K, Kshell, h₀, mul_zero, zero_mul, Finset.sum_const_zero]
  refine ⟨?_, fun a b => ⟨?_, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop M] with N hMN
    have hN : r⁻¹ ≤ cutDyad D.first N := hM'.trans (gapDyad_mono _ hMN)
    have hMatrix (n : ℕ) :
        ⟪datedGapDaughters p S cut D n (p.single u),
          (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ =
        (c.hbar : ℂ)⁻¹ * ∑ a : Axis × Axis, ∑ b : Axis × Axis,
          ∫ z, (Kshell n f g a b z + Kshell n g f a b z) :=
      datedGap_matrix p hF cut D n hf hg hfTT hgTT d h hu
    simp only [hMatrix, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← integral_finsetSum (f := fun n z => Kshell n f g a b z + Kshell n g f a b z) _
      (fun n _ => (hInt n a b).1.add (hInt n a b).2)]
    apply integral_congr_ae
    filter_upwards [hPrefix N hN (v := g) hfb a b, hPrefix N hN (v := f) hgb a b] with z hcfg hcgf
    simp only [hcfg, hcgf, Finset.sum_add_distrib]
  · exact (integrable_finsetSum _ fun n _ => (hInt n a b).1).congr (hPrefix M hM' hfb a b).symm
  · exact (integrable_finsetSum _ fun n _ => (hInt n a b).2).congr (hPrefix M hM' hgb a b).symm

end QG.Scalar.Scattering
