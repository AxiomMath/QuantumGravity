import QG.Scalar.Scattering.Trees.Vertices.FastFiveMargin
import QG.Scalar.Scattering.Radial.FastRadialSupport
import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.PhaseSpace.Invariance

/-! Uniform mass and outgoing energy support for the dilated smooth packets. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem fastFive_mem_of_smooth_ne_zero {n : ℕ} {c : Constants}
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsClosed P)
    (hF : SmoothPackets c F P) {u : Sector n} (hu : u ∈ F)
    {k : Shell n} {i : Spins n} (hne : u k i ≠ 0) : k ∈ P := by
  by_contra hk
  have hc : Continuous (fun p => u p i) := ((hF.1 u hu).2.2 i 0).continuous
  have hz : (fun p => u p i) =ᵐ[(volume : Measure (Shell n)).restrict Pᶜ]
      (fun _ => 0) := by
    apply (ae_restrict_iff' hP.isOpen_compl.measurableSet).2
    filter_upwards [(hF.1 u hu).1.2] with p hp hpP
    exact congrFun (hp hpP) i
  exact hne (Measure.eqOn_open_of_ae_eq hz hP.isOpen_compl
    hc.continuousOn continuousOn_const hk)

private theorem fastFive_rescaled_summand {n : ℕ} {a : ℝ} {u : Sector n}
    {k : Shell n} {i : Spins n} (hne : rescalePacket a (symmetrize u) k i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), u ((a⁻¹ • k) ∘ σ) (i ∘ σ) ≠ 0 := by
  classical
  by_contra! hz
  exact hne (by simp only [rescalePacket, symmetrize, hz, Finset.sum_const_zero, zero_div, mul_zero])

private theorem fastFive_mass_bdd {n : ℕ} {P : Set (Shell n)} (hP : IsCompact P) :
    ∃ B : ℝ, ∀ k ∈ P, invariantMass (total k) ≤ B := by
  have hc : Continuous (fun k : Shell n => invariantMass (total k)) := by
    unfold invariantMass total minkowski nullVec
    fun_prop
  obtain ⟨B, hB⟩ := hP.bddAbove_image hc.continuousOn
  exact ⟨B, fun k hk => hB ⟨k, hk, rfl⟩⟩

private theorem fastFive_rescaled_mass_le {n : ℕ} {a D : ℝ} (ha : 0 < a)
    {k : Shell n} (σ : Equiv.Perm (Fin n))
    (hD : invariantMass (total ((a⁻¹ • k) ∘ σ)) ≤ D) :
    invariantMass (total k) ≤ a * D := by
  rw [total_perm] at hD
  have hscale : a • (a⁻¹ • k) = k := by
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  calc
    invariantMass (total k) = invariantMass (total (a • (a⁻¹ • k))) := by rw [hscale]
    _ = a * invariantMass (total (a⁻¹ • k)) := by
      rw [total_smul a ha.le, invariantMass_smul a ha.le]
    _ ≤ a * D := mul_le_mul_of_nonneg_left hD ha.le

private theorem fastFive_fraction_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (k : Shell n)
    (j : Fin n) :
    -minkowski (total (a • k)) (nullVec ((a • k) j)) / invariantMass (total (a • k)) ^ 2 =
      -minkowski (total k) (nullVec (k j)) / invariantMass (total k) ^ 2 := by
  have hnull : nullVec ((a • k) j) = a • nullVec (k j) := by
    simp only [Pi.smul_apply, nullVec, Prod.smul_mk, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha.le, smul_eq_mul]
  have hbilinear (v w : Four) : minkowski (a • v) (a • w) = a ^ 2 * minkowski v w := by
    simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [total_smul a ha.le, invariantMass_smul a ha.le, hnull, hbilinear, ← mul_neg, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]

/-- Smooth scalar and tensor packets on compact hard sets retain their species
after symmetrization and positive dilation. One common ceiling bounds both
dilated masses, and the outgoing energy fractions retain a common floor. -/
theorem fastFive_smooth_support {c : Constants}
    {P : Set (Shell 2)} {Q : Set (Shell 3)}
    {F : Set (Sector 2)} {G : Set (Sector 3)}
    (h : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hs : ∀ u ∈ F, QG.Canonical.ScalarPair u)
    (ht : ∀ v ∈ G, QG.Canonical.TensorTriple v) :
    ∃ δ D : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < D ∧ ∀ a : ℝ, 0 < a →
      (∀ u ∈ F, let U := rescalePacket a (symmetrize u)
        QG.Canonical.ScalarPair U ∧
          ∀ k i, U k i ≠ 0 → invariantMass (total k) ≤ a * D) ∧
      (∀ v ∈ G, let V := rescalePacket a (symmetrize v)
        FastTensorTriple δ V ∧
          ∀ k i, V k i ≠ 0 → invariantMass (total k) ≤ a * D) := by
  obtain ⟨δ, hδ, hδhalf, hmargin⟩ := fastFive_hard_margin h
  obtain ⟨B, hB⟩ := fastFive_mass_bdd h.1
  obtain ⟨C, hC⟩ := fastFive_mass_bdd h.2.1
  let D := max 1 (max B C)
  have hBD : B ≤ D := (le_max_left B C).trans (le_max_right _ _)
  have hCD : C ≤ D := (le_max_right B C).trans (le_max_right _ _)
  refine ⟨δ, D, hδ, hδhalf, zero_lt_one.trans_le (le_max_left _ _), fun a ha => ⟨?_, ?_⟩⟩
  · intro u hu
    constructor
    · intro k i hi
      by_contra hn
      obtain ⟨σ, hσ⟩ := fastFive_rescaled_summand hn
      have hScalar : allScalar (i ∘ σ) := by
        by_contra hbad
        exact hσ (hs u hu _ _ hbad)
      apply hi
      intro j
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hScalar (σ.symm j)
    · intro k i hn
      obtain ⟨σ, hσ⟩ := fastFive_rescaled_summand hn
      have hp := fastFive_mem_of_smooth_ne_zero h.1.isClosed hF hu hσ
      exact fastFive_rescaled_mass_le ha σ ((hB _ hp).trans hBD)
  · intro v hv
    constructor
    · intro k i hn
      obtain ⟨σ, hσ⟩ := fastFive_rescaled_summand hn
      have hq := fastFive_mem_of_smooth_ne_zero h.2.1.isClosed hG hv hσ
      constructor
      · intro j hj
        apply hσ (ht v hv _ _ ⟨σ.symm j, ?_⟩)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj
      · intro j
        have hρ := hmargin _ hq (σ.symm j)
        simp only [total_perm, Function.comp_apply, Equiv.apply_symm_apply] at hρ
        rwa [fastFive_fraction_smul (inv_pos.mpr ha)] at hρ
    · intro k i hn
      obtain ⟨σ, hσ⟩ := fastFive_rescaled_summand hn
      have hq := fastFive_mem_of_smooth_ne_zero h.2.1.isClosed hG hv hσ
      exact fastFive_rescaled_mass_le ha σ ((hC _ hq).trans hCD)

end QG.Scalar.Scattering
