import QG.Scalar.Scattering.Delay.DelayFourierLp
import QG.Scalar.Scattering.Delay.DelayFockTransfer
import Mathlib.MeasureTheory.Integral.Pi

/-! The exact frozen Fock position coordinate on coherent products. -/

noncomputable section

open MeasureTheory Filter FourierTransform
open scoped Topology InnerProductSpace FourierTransform

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay

open private toShell toShell_preserving curry momentumCoord sectors positionCoord
  from QG.Canonical.RadialDelay

private def delayToShellEquiv (n : ℕ) : Position n ≃ᵐ Shell n :=
  ((MeasurableEquiv.toLp 2 (Fin n × Axis → ℝ)).symm.trans (curry n)).trans
    (MeasurableEquiv.piCongrRight fun _ : Fin n => MeasurableEquiv.toLp 2 (Axis → ℝ))

private theorem delayToShellEquiv_apply {n : ℕ} (z : Position n) :
    delayToShellEquiv n z = toShell z := rfl

theorem delayToShell_integral {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Shell n → E) :
    (∫ z : Position n, f (toShell z)) = ∫ k, f k :=
  (toShell_preserving n).integral_comp (delayToShellEquiv n).measurableEmbedding f

private theorem delayToShell_inner {n : ℕ} (z x : Position n) :
    ⟪z, x⟫_ℝ = ∑ i : Fin n, ⟪toShell z i, toShell x i⟫_ℝ := by
  simp only [PiLp.inner_apply, toShell]
  exact Fintype.sum_prod_type _

private theorem cis_sum_delay {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    cis (∑ j ∈ I, f j) = ∏ j ∈ I, cis (f j) := by
  simp only [cis, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

/-- The inverse Fourier integral on the exact flattened sector coordinates
factorizes into one inverse transform for each Cartesian leg. -/
theorem delaySectorFourier_product {n : ℕ} (f : Fin n → Space3 → ℂ) (x : Position n) :
    𝓕⁻ (fun z : Position n => ∏ i : Fin n, f i (toShell z i)) x =
      ∏ i : Fin n, (𝓕⁻ (f i)) (toShell x i) := by
  have hcis (v : ℝ) : Complex.exp ((v : ℂ) * Complex.I) = cis v := by
    rw [cis, mul_comm]
  simp_rw [Real.fourierInv_eq', smul_eq_mul, hcis]
  calc
    _ = ∫ z : Position n, ∏ i : Fin n,
        cis ((2 * Real.pi) * ⟪toShell z i, toShell x i⟫_ℝ) * f i (toShell z i) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change cis (2 * Real.pi * ⟪z, x⟫_ℝ) * (∏ i : Fin n, f i (toShell z i)) =
          ∏ i : Fin n, cis (2 * Real.pi * ⟪toShell z i, toShell x i⟫_ℝ) * f i (toShell z i)
        rw [delayToShell_inner, Finset.mul_sum, cis_sum_delay, ← Finset.prod_mul_distrib]
    _ = ∫ k : Shell n, ∏ i : Fin n,
        cis ((2 * Real.pi) * ⟪k i, toShell x i⟫_ℝ) * f i (k i) :=
      delayToShell_integral (fun k : Shell n => ∏ i : Fin n,
        cis (2 * Real.pi * ⟪k i, toShell x i⟫_ℝ) * f i (k i))
    _ = _ := integral_fintype_prod_volume_eq_prod (fun i k =>
      cis ((2 * Real.pi) * ⟪k, toShell x i⟫_ℝ) * f i k)

private theorem delaySectorMomentum_integrable {n : ℕ} {f : Fin n → Space3 → ℂ}
    (h : ∀ j, Integrable (f j)) :
    Integrable (fun z : Position n => ∏ i : Fin n, f i (toShell z i)) := by
  have hprod : Integrable (fun k : Shell n => ∏ i : Fin n, f i (k i)) :=
    Integrable.fintype_prod h
  exact (toShell_preserving n).integrable_comp_of_integrable hprod

private theorem delaySectorMomentum_memLp {n : ℕ} {f : Fin n → Space3 → ℂ}
    (h : ∀ j, MemLp (f j) 2 volume) :
    MemLp (fun z : Position n => ∏ i : Fin n, f i (toShell z i)) 2 volume := by
  let G (k : Shell n) := ∏ i : Fin n, f i (k i)
  have hJ (i : Fin n) : Integrable (fun k => ‖f i k‖ ^ 2) :=
    (h i).integrable_norm_pow (by norm_num)
  have hG : AEStronglyMeasurable G volume := by
    have hm (i : Fin n) : AEStronglyMeasurable (fun k : Shell n => f i (k i)) volume :=
      (h i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => volume) i)
    rw [show G = ∏ i : Fin n, (fun k : Shell n => f i (k i)) by
      funext k
      simp [G, Finset.prod_apply]]
    exact Finset.aestronglyMeasurable_prod Finset.univ fun i _ => hm i
  have hL : MemLp G 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hG).mpr ?_
    simpa only [G, norm_prod, ← Finset.prod_pow] using (show Integrable (fun k : Shell n => ∏ i, ‖f i (k i)‖ ^ 2) volume from
      Integrable.fintype_prod hJ)
  exact hL.comp_measurePreserving (toShell_preserving n)

private theorem delayForward_prod (c : Constants) (t : ℝ) {n : ℕ} (k : Shell n) :
    forward c.hbar t (freeTotal c.hbar k).1 = ∏ j : Fin n, cis (-(t * ‖k j‖)) := by
  have hs : (freeTotal c.hbar k).1 = c.hbar * ∑ j : Fin n, ‖k j‖ := by
    simp [freeTotal, Prod.fst_sum, ← Finset.mul_sum]
  rw [hs, forward, show t * (c.hbar * ∑ j : Fin n, ‖k j‖) / c.hbar =
      t * ∑ j : Fin n, ‖k j‖ by field_simp [c.quantum.ne']]
  have hc : Complex.exp (-Complex.I * (t * ∑ j : Fin n, ‖k j‖ : ℝ)) =
      cis (-(t * ∑ j : Fin n, ‖k j‖)) := by
    simp [cis]
  rw [hc, show -(t * ∑ j : Fin n, ‖k j‖) = ∑ j : Fin n, -(t * ‖k j‖)
    by simp [Finset.mul_sum]]
  exact cis_sum_delay Finset.univ _

/-- The exact free spin coordinate of a coherent vector is the product of
one-leg free inverse transforms with the canonical factorial coefficient. -/
theorem delayCoherentPosition_ae {c : Constants} (x : Realized c) {n : ℕ}
    (s : Spins n) {f : Amp} (hf : Amplitude f)
    (hL1 : ∀ a, Integrable (fun k => f k a)) (t : ℝ) :
    ⇑(delayPositionCoordinate x s (x.F.free t (x.F.expVec f))) =ᵐ[volume]
      fun z => (Real.sqrt n.factorial : ℂ)⁻¹ *
        ∏ i : Fin n, (𝓕⁻ (fun k => cis (-(t * ‖k‖)) * f k (s i))) (toShell z i) := by
  let u (i : Fin n) (k : Space3) := cis (-(t * ‖k‖)) * f k (s i)
  let F (z : Position n) := ∏ i : Fin n, u i (toShell z i)
  let r : ℂ := (Real.sqrt n.factorial : ℂ)⁻¹
  have hC : Measurable (fun k : Space3 => cis (-(t * ‖k‖))) := by
    unfold cis
    fun_prop
  have hnorm (k : Space3) : ‖cis (-(t * ‖k‖))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hU1 (i : Fin n) : Integrable (u i) :=
    (hL1 (s i)).mono (hC.aestronglyMeasurable.mul (hL1 (s i)).aestronglyMeasurable)
      (Eventually.of_forall fun k => by simp [u, hnorm])
  have hU2 (i : Fin n) : MemLp (u i) 2 volume :=
    bbTimes ⟨hC, 1, fun k => (hnorm k).le⟩ (hf.1 (s i))
  have hF1 : Integrable F := delaySectorMomentum_integrable hU1
  have hF2 : MemLp F 2 volume := delaySectorMomentum_memLp hU2
  let v := x.F.free t (x.F.expVec f)
  have hw : ⇑(momentumCoord x s v) =ᵐ[volume] fun k =>
      r * ∏ i : Fin n, u i (k i) := by
    have hcoord := (sectors x).coordinate_ae ⟨n, s⟩ v
    filter_upwards [hcoord,
      fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (x.F.expVec f),
      x.F.exponential f hf n] with k hcoord hfree hexp
    change x.F.wave n v k = _ at hfree
    change momentumCoord x s v k = x.F.wave n v k s at hcoord
    rw [hcoord, hfree, hexp, Pi.smul_apply, smul_eq_mul, delayForward_prod, exponentialSector,
      div_eq_mul_inv, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  have hco := Lp.coeFn_compMeasurePreserving (momentumCoord x s v) (toShell_preserving n)
  have hLp : (Lp.compMeasurePreserving toShell (toShell_preserving n) (momentumCoord x s v)) =
      (hF2.const_mul r).toLp (fun z => r * F z) := by
    apply Lp.ext
    filter_upwards [hco, (toShell_preserving n).quasiMeasurePreserving.ae hw,
      (hF2.const_mul r).coeFn_toLp] with z hc he hr
    exact hc.trans (he.trans hr.symm)
  change ((𝓕⁻ (Lp.compMeasurePreserving toShell (toShell_preserving n) (momentumCoord x s v)) :
    Lp ℂ 2 (volume : Measure (Position n))) : Position n → ℂ) =ᵐ[volume] _
  rw [hLp]
  refine (fourierInv_Lp_ae (hF1.const_mul r) (hF2.const_mul r)).trans ?_
  exact Eventually.of_forall fun z => by
    calc
      𝓕⁻ (fun x => r * F x) z = r * (𝓕⁻ F z) := by
        simp_rw [Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun _ => by ring
      _ = _ := by rw [show 𝓕⁻ F z = _ from delaySectorFourier_product u z]


end QG.Scalar.Scattering
