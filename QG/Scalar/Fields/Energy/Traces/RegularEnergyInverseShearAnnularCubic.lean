import QG.Boson.Shear

/-! The fixed Volume IV cubic with its exact three-leg annular restriction. -/

noncomputable section
open MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.WhiteSymbol

open private legScale spinProduct_white from QG.Boson.WhiteSymbol.Scaling
open private integral_diagonal_average from QG.Boson.WhiteSymbol

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2048

/-- Each of the three Fourier legs lies in the same fixed annulus. -/
def regularEnergyAnnularShell (lo hi : ℝ) : Set (Shell 3) :=
  {k | ∀ i, ‖k i‖ ∈ Icc lo hi}

private theorem regularEnergyAnnularShell_measurable (lo hi : ℝ) :
    MeasurableSet (regularEnergyAnnularShell lo hi) := by
  rw [show regularEnergyAnnularShell lo hi =
    ⋂ i : Fin 3, (fun k : Shell 3 => ‖k i‖) ⁻¹' Icc lo hi by
      ext k
      simp [regularEnergyAnnularShell]]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage
    (measurable_norm.comp (measurable_pi_apply i))

/-- The exact diagonal of the annular cubic in white momentum variables. -/
def regularEnergyAnnularCubicDensity (c : Constants) (lo hi : ℝ) (f : Amp)
    (p : Space3 × Space3) : ℂ :=
  (regularEnergyAnnularShell lo hi).indicator (cubicKernel c (white c.hbar f)) (planeTriple p)

/-- The bounded trilinear realization of the original cubic on the fixed
annulus, including a common one-leg multiplier and the actual diagonal. -/
structure RegularEnergyAnnularCubic (c : Constants) (lo hi : ℝ) where
  symbol : Shell 3 → Spins 3 → ℂ
  measurable : ∀ a, Measurable fun k => symbol k a
  support : ∀ k ∉ regularEnergyAnnularShell lo hi, ∀ a, symbol k a = 0
  majorant : Space3 → ℝ
  memLp : MemLp majorant 2 volume
  bound : ∀ k a i, ‖symbol k a‖ ≤ majorant (k i)
  form : WhiteTrilinear
  eval : ∀ u v w, form u v w = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => symbol k a) (frameRep u) (frameRep v) (frameRep w) p).re
  swap₁ : ∀ u v w, form u v w = form v u w
  swap₂ : ∀ u v w, form u v w = form u w v
  hs : ∀ (b : WhiteBasis) u,
    Summable (fun ij : ℕ × ℕ => form u (b ij.1) (b ij.2) ^ 2) ∧
      (∑' ij : ℕ × ℕ, form u (b ij.1) (b ij.2) ^ 2) ≤
        (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, majorant k ^ 2) * ‖u‖ ^ 2
  diagonal : ∀ u, form u u u =
    (∫ p, regularEnergyAnnularCubicDensity c lo hi (frameRep u) p).re

/-- Use the uncut plane-wave symbol with a sharp fixed annulus on every
entry. The contraction bound uses Cartesian Fourier Lebesgue measure. -/
private theorem regularEnergyAnnularCubic_and_integrable (c : Constants) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) : Nonempty (RegularEnergyAnnularCubic c lo hi) ∧
      ∀ f : Amp, Amplitude f → Integrable (regularEnergyAnnularCubicDensity c lo hi f) := by
  obtain ⟨T, C, hC, hTMeas, hT⟩ := cubic_symbol c
  let S := regularEnergyAnnularShell lo hi
  let G (k : Shell 3) (a : Spins 3) : ℂ :=
    S.indicator (fun k => (legScale c k : ℂ) * T k a) k
  let R := closedBall (0 : Space3) hi
  let D := Real.sqrt (c.hbar * hi / 2) ^ 3 * (C * (3 * hi) / lo ^ 3)
  let M : Space3 → ℝ := R.indicator fun _ => D
  have hhi₀ : 0 < hi := hlo.trans_le hhi
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : MemLp M 2 volume :=
    memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet D
      (Or.inr measure_closedBall_lt_top.ne)
  have hS : MeasurableSet S := regularEnergyAnnularShell_measurable _ _
  have hLeg : Measurable (legScale c) := by
    unfold legScale
    exact Finset.measurable_fun_prod _ fun i _ => Measurable.sqrt
      ((measurable_const.mul (measurable_norm.comp (measurable_pi_apply i))).div_const 2)
  have hG (a : Spins 3) : Measurable (fun k => G k a) :=
    (hLeg.complex_ofReal.mul (hTMeas a)).indicator hS
  have hS₀ {k : Shell 3} (hk : k ∈ S) (i : Fin 3) : k i ≠ 0 :=
    norm_pos_iff.mp (hlo.trans_le (hk i).1)
  have hGM (k : Shell 3) (a : Spins 3) (i : Fin 3) : ‖G k a‖ ≤ M (k i) := by
    by_cases hk : k ∈ S
    · have hki : k i ∈ R := by
        rw [mem_closedBall, dist_zero_right]
        exact (hk i).2
      have hLeg₀ : 0 ≤ legScale c k := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
      have hL : legScale c k ≤ Real.sqrt (c.hbar * hi / 2) ^ 3 := by
        unfold legScale
        calc
          _ ≤ ∏ _j : Fin 3, Real.sqrt (c.hbar * hi / 2) :=
            Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
              (fun j _ => Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hk j).2 c.quantum.le) (by norm_num)))
          _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hR : ∑ j, ‖k j‖ ≤ 3 * hi :=
        (Finset.sum_le_sum fun j _ => (hk j).2).trans_eq (by simp)
      have hP : lo ^ 3 ≤ ∏ j, ‖k j‖ := by
        have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 3)))
          (f := fun _ => lo) (g := fun j => ‖k j‖) (fun _ _ => hlo.le) (fun j _ => (hk j).1)
        simpa using h
      have hTBound := ((hT k (hS₀ hk)).2 a).trans
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hC.le)
          (hP.trans' (by positivity))).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hP))
      change ‖S.indicator (fun k => (legScale c k : ℂ) * T k a) k‖ ≤ R.indicator (fun _ => D) (k i)
      rw [indicator_of_mem hk, indicator_of_mem hki, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hLeg₀]
      exact mul_le_mul hL hTBound (norm_nonneg _) (by positivity)
    · simp only [G, indicator_of_notMem hk, norm_zero]
      exact indicator_nonneg (fun _ _ => hD) _
  have hG₀ (k : Shell 3) (hk : k ∉ S) (a : Spins 3) : WhiteSymbol.average G k a = 0 := by
    unfold WhiteSymbol.average
    have hz (σ : Equiv.Perm (Fin 3)) : rotate G σ k a = 0 := by
      have hn : k ∘ σ ∉ S := by
        intro h
        apply hk
        intro i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
      simp [rotate, G, indicator_of_notMem hn]
    simp [hz]
  have he (f : Amp) (p : Space3 × Space3) : regularEnergyAnnularCubicDensity c lo hi f p =
      ∑ a : Spins 3, spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p := by
    simp_rw [spinTriple_diagonal G]
    change S.indicator (cubicKernel c (white c.hbar f)) (planeTriple p) = _
    by_cases hp : planeTriple p ∈ S
    · rw [indicator_of_mem hp, (hT _ (hS₀ hp)).1]
      apply Finset.sum_congr rfl
      intro a _
      change T (planeTriple p) a * spinProduct (white c.hbar f) (planeTriple p) a = _
      rw [spinProduct_white, show G (planeTriple p) a =
        (legScale c (planeTriple p) : ℂ) * T (planeTriple p) a from indicator_of_mem hp _]
      ring
    · simp [G, indicator_of_notMem hp]
  have hI (f : Amp) (hf : Amplitude f) (a : Spins 3) :
      Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f) :=
    spinTriple_integrable (a 0) (a 1) (a 2) (hG a) hM (fun k => hGM k a 1) hf hf hf
  refine ⟨?_, fun f hf => ?_⟩
  swap
  · exact (integrable_finsetSum _ fun a _ => hI f hf a).congr
      (Filter.Eventually.of_forall fun p => (he f p).symm)
  obtain ⟨A, hA, hs₁, hs₂, hHS⟩ := spin_form (measurable_average hG)
    (average_invariant G) hM (average_bound hGM)
  refine ⟨⟨WhiteSymbol.average G, measurable_average hG, hG₀, M, hM, average_bound hGM,
    A, hA, hs₁, hs₂, hHS, fun u => ?_⟩⟩
  let f := frameRep u
  have hf := (frameRep_real u).1
  have hRot (σ : Equiv.Perm (Fin 3)) (a : Spins 3) :
      Integrable (spinTriple (a 0) (a 1) (a 2)
        (fun k => rotate G σ k a) f f f) :=
    spinTriple_integrable (a 0) (a 1) (a 2) (measurable_rotate hG σ a)
      hM (fun k => rotate_bound hGM σ k a 1) hf hf hf
  change trilinearApply A u u u = _
  rw [hA u u u, integral_diagonal_average G f (hI f hf) hRot]
  congr 1
  rw [show regularEnergyAnnularCubicDensity c lo hi f = _ from funext (he f),
    integral_finsetSum _ fun a _ => hI f hf a]

/-- The bounded trilinear form realizes the literal sharp annular cubic. -/
theorem regularEnergyAnnularCubic_exists (c : Constants) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) : Nonempty (RegularEnergyAnnularCubic c lo hi) :=
  (regularEnergyAnnularCubic_and_integrable c hlo hhi).1

/-- The literal diagonal of the fixed-annulus cubic is integrable on the
two independent Cartesian momentum legs for every ordinary amplitude. -/
theorem regularEnergyAnnularCubicDensity_integrable (c : Constants) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) {f : Amp} (hf : Amplitude f) :
    Integrable (regularEnergyAnnularCubicDensity c lo hi f) :=
  (regularEnergyAnnularCubic_and_integrable c hlo hhi).2 f hf

/-- Volume IV takes the three-leg annulus to be `[1/m,m]`. -/
theorem regularEnergyVolumeIVAnnularCubic_exists (c : Constants) {m : ℕ} (hm : 0 < m) :
    Nonempty (RegularEnergyAnnularCubic c (m : ℝ)⁻¹ m) := by
  have h : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  exact regularEnergyAnnularCubic_exists c (inv_pos.mpr (zero_lt_one.trans_le h))
    ((inv_le_one_of_one_le₀ h).trans h)

end QG.Scalar.Fields
