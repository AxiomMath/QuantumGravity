import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneFilter
import QG.Boson.Symbol
import QG.Boson.White

/-! A common majorant for cubic plane densities polarized at an annular amplitude. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ComplexConjugate Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private pulsePlaneWeight_nonneg from QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneFilter

set_option autoImplicit false

def pulsePlanePolar (D : Amp → Space3 × Space3 → ℂ) (a g : Amp) (p : Space3 × Space3) : ℂ :=
  (D (g+a) p + D (g-a) p - 2*D g p) / 2

def PulsePlaneExpansion (D : Amp → Space3 × Space3 → ℂ) : Prop :=
  ∃ (ι : Type) (finite : Fintype ι),
    letI := finite
    ∃ (C : ℝ) (K : ι → Space3 × Space3 → ℂ) (F : ι → Fin 3 → Space3 × Space3 → Amp → ℂ),
      0 ≤ C ∧ ∀ᵐ p ∂volume,
        (∀ u, D u p = ∑ b, K b p * ∏ i, F b i p u) ∧
        (∀ b, ‖K b p‖ ≤ C * (1+momentumRadius (planeTriple p))^2 /
          ∏ i, Real.sqrt ‖planeTriple p i‖) ∧
        (∀ b i u v, F b i p (u+v) = F b i p u + F b i p v ∧
          F b i p (u-v) = F b i p u - F b i p v) ∧
        (∀ b i u, ‖F b i p u‖ ≤ ‖u (planeTriple p i)‖ + ‖u (-planeTriple p i)‖)

private theorem pulsePlanePolar_triangle (p : Space3 × Space3) (i : Fin 3) :
    ‖planeTriple p i‖ ≤ ‖planeTriple p (i+1)‖ + ‖planeTriple p (i+2)‖ := by
  fin_cases i
  · change ‖p.1‖ ≤ ‖p.2‖ + ‖-p.1-p.2‖
    simpa only [show p.2 + (-p.1-p.2) = -p.1 by abel, norm_neg] using
      norm_add_le p.2 (-p.1-p.2)
  · change ‖p.2‖ ≤ ‖-p.1-p.2‖ + ‖p.1‖
    simpa only [show (-p.1-p.2) + p.1 = -p.2 by abel, norm_neg] using
      norm_add_le (-p.1-p.2) p.1
  · change ‖-p.1-p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    simpa only [norm_neg] using norm_sub_le (-p.1) p.2

private theorem pulsePlanePolar_sum_cycle (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ring
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ring

private theorem pulsePlanePolar_prod_cycle (f : Fin 3 → ℝ) (i : Fin 3) :
    ∏ j, f j = f i * f (i+1) * f (i+2) := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · rfl
  · change f 0 * f 1 * f 2 = f 1 * f 2 * f 0
    ring
  · change f 0 * f 1 * f 2 = f 2 * f 0 * f 1
    ring

private theorem pulsePlanePolar_annular_bound {a : Amp} (ha : Annular a) {r R : ℝ}
    (haSupp : ∀ k, ‖k‖ ∉ Icc r R → a k = 0) :
    ∃ B ≥ (0:ℝ), ∀ k, ‖a k‖ ≤ B := by
  have hCont : Continuous a := continuous_pi fun i => (ha.2.1 i 0).continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun k => ?_⟩
  by_cases hk : k ∈ closedBall (0 : Space3) R
  · exact (hB k hk).trans (le_max_left _ _)
  · rw [haSupp k (fun h => hk (mem_closedBall_zero_iff.mpr h.2)), norm_zero]
    exact le_max_right _ _

set_option maxHeartbeats 1200000 in
/-- Each polarized term has two annular entries. The sole remaining
infrared factor is on the probe leg. -/
theorem pulsePlanePolar_bound {D : Amp → Space3 × Space3 → ℂ} (hD : PulsePlaneExpansion D)
    {a : Amp} (ha : Annular a) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (haSupp : ∀ k, ‖k‖ ∉ Icc r R → a k = 0) :
    ∃ C ≥ (0:ℝ), ∀ᵐ p ∂volume, ∀ g : Amp,
      ‖pulsePlanePolar D a g p‖ ≤ C * pulsePlaneWeight (2*R) p * pulsePlaneProbe g p := by
  obtain ⟨ι, finite, C, K, F, hC, hExp⟩ := hD
  let _ : Fintype ι := finite
  obtain ⟨B,hB,hAmp⟩ := pulsePlanePolar_annular_bound ha haSupp
  let C₀ := C * (1+4*R)^2 * (2*B)^2 * ((Real.sqrt r)⁻¹)^2
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨(Fintype.card ι : ℝ) * 3 * C₀, by positivity, ?_⟩
  filter_upwards [hExp] with p hp
  intro g
  let k := planeTriple p
  let s (i : Fin 3) := Real.sqrt ‖k i‖
  let P (i : Fin 3) := ‖g (k i)‖ + ‖g (-k i)‖
  let M := pulsePlaneWeight (2*R) p
  let N := pulsePlaneProbe g p
  have hP₀ (i : Fin 3) : 0 ≤ P i := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hN₀ : 0 ≤ N := Finset.sum_nonneg fun i _ => hP₀ i
  have hM₀ : 0 ≤ M := pulsePlaneWeight_nonneg _ _
  have hLeg (b : ι) (i : Fin 3) : ‖F b i p a‖ ≤ 2*B :=
    (hp.2.2.2 b i a).trans ((add_le_add (hAmp _) (hAmp _)).trans_eq (by ring))
  have hSupp (b : ι) (i : Fin 3) (h : F b i p a ≠ 0) : ‖k i‖ ∈ Icc r R := by
    by_contra hn
    have hz : a (k i) = 0 := haSupp _ hn
    have hz' : a (-k i) = 0 := haSupp _ (by simpa only [norm_neg] using hn)
    apply h
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [k, hz, hz', norm_zero, add_zero] using hp.2.2.2 b i a
  have hTerm (b : ι) (i : Fin 3) :
      ‖K b p * (F b i p g * F b (i+1) p a * F b (i+2) p a)‖ ≤ C₀ * M * N := by
    by_cases hj : F b (i+1) p a = 0
    · simp only [hj, mul_zero, zero_mul, norm_zero]
      positivity
    by_cases hl : F b (i+2) p a = 0
    · simp only [hl, mul_zero, norm_zero]
      positivity
    have hj' := hSupp b (i+1) hj
    have hl' := hSupp b (i+2) hl
    have hki : ‖k i‖ ≤ 2*R := (pulsePlanePolar_triangle p i).trans (by linarith [hj'.2,hl'.2])
    have hR₀ : 0 ≤ R := hr.le.trans hR.le
    have hall (j : Fin 3) : ‖k j‖ ≤ 2*R := by
      have hjR : ‖k (i+1)‖ ≤ 2*R := hj'.2.trans (by linarith)
      have hlR : ‖k (i+2)‖ ≤ 2*R := hl'.2.trans (by linarith)
      fin_cases i <;> fin_cases j <;> first | exact hki | exact hjR | exact hlR
    have hpBall : p ∈ closedBall (0 : Space3 × Space3) (2*R) := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨hall 0, hall 1⟩
    have hRad : momentumRadius k ≤ 4*R := by
      rw [momentumRadius, pulsePlanePolar_sum_cycle (fun j => ‖k j‖) i]
      linarith [hj'.2,hl'.2]
    have hRad₀ : 0 ≤ momentumRadius k := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsj : (s (i+1))⁻¹ ≤ (Real.sqrt r)⁻¹ :=
      (inv_le_inv₀ (Real.sqrt_pos.mpr (hr.trans_le hj'.1)) (Real.sqrt_pos.mpr hr)).mpr
        (Real.sqrt_le_sqrt hj'.1)
    have hsl : (s (i+2))⁻¹ ≤ (Real.sqrt r)⁻¹ :=
      (inv_le_inv₀ (Real.sqrt_pos.mpr (hr.trans_le hl'.1)) (Real.sqrt_pos.mpr hr)).mpr
        (Real.sqrt_le_sqrt hl'.1)
    have hs₀ (j : Fin 3) : 0 ≤ (s j)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hMw : (s i)⁻¹ ≤ M := by
      dsimp only [M, pulsePlaneWeight]
      rw [indicator_of_mem hpBall]
      exact Finset.single_le_sum (fun j _ => hs₀ j) (Finset.mem_univ i)
    have hNp : P i ≤ N := Finset.single_le_sum (fun j _ => hP₀ j) (Finset.mem_univ i)
    have hK := hp.2.1 b
    change ‖K b p‖ ≤ C * (1+momentumRadius k)^2 / (∏ j, s j) at hK
    rw [pulsePlanePolar_prod_cycle s i] at hK
    calc
      _ ≤ (C * (1+momentumRadius k)^2 / (s i * s (i+1) * s (i+2))) * (P i * (2*B) * (2*B)) := by
        simp only [norm_mul]
        refine mul_le_mul hK (mul_le_mul ?_ (hLeg b _) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
        exact mul_le_mul (hp.2.2.2 b i g) (hLeg b _) (norm_nonneg _) (hP₀ _)
      _ = (C * (1+momentumRadius k)^2 * (2*B)^2 * ((s (i+1))⁻¹ * (s (i+2))⁻¹)) *
          ((s i)⁻¹ * P i) := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ C₀ * (M * N) := by
        dsimp only [C₀]
        refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity))
          (mul_le_mul hMw hNp (hP₀ _) hM₀) (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hRad) 2) hC) (sq_nonneg _)
        · simpa only [pow_two] using mul_le_mul hsj hsl (hs₀ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hPoly : pulsePlanePolar D a g p =
      ∑ b, ∑ i, K b p * (F b i p g * F b (i+1) p a * F b (i+2) p a) := by
    rw [pulsePlanePolar, hp.1, hp.1, hp.1, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, (hp.2.2.1 b _ g a).1, (hp.2.2.1 b _ g a).2,
      show (0:Fin 3)+1 = 1 from rfl, show (0:Fin 3)+2 = 2 from rfl,
      show (1:Fin 3)+1 = 2 from rfl, show (1:Fin 3)+2 = 0 from rfl,
      show (2:Fin 3)+1 = 0 from rfl, show (2:Fin 3)+2 = 1 from rfl]
    ring
  rw [hPoly]
  calc
    _ ≤ ∑ b, ∑ i, ‖K b p * (F b i p g * F b (i+1) p a * F b (i+2) p a)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ : ι, ∑ _ : Fin 3, C₀ * M * N :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => hTerm b i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem pulsePlanePolar_shift_norm (t : ℝ) (u : Amp) (k : Space3) (i : Component) :
    ‖shiftAmp (freeFlight t u) k i‖ ≤ ‖u k‖ + ‖u (-k)‖ := by
  have hn (p : Space3) : ‖rotateScalar (freeFlight t u) p i‖ = ‖u p i‖ := by
    by_cases hi : i = sc <;>
      simp [rotateScalar, signAmp, undoScalar, hi, freeFlight, Complex.norm_exp, Complex.mul_re]
  simp only [shiftAmp, Pi.smul_apply, Pi.sub_apply, norm_smul, norm_neg, Complex.norm_I, one_mul,
    realMate]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_conj, hn, hn]
  exact add_le_add (norm_le_pi_norm (u k) i) (norm_le_pi_norm (u (-k)) i)

set_option maxHeartbeats 1000000 in
/-- The unfiltered shear after a free flight has a three-leg expansion with
the white factors included in its coefficients. -/
theorem pulsePlaneExpansion_shear (c : Constants) (t : ℝ) :
    PulsePlaneExpansion (fun u p =>
      cubicKernel c (white c.hbar (shiftAmp (freeFlight t u))) (planeTriple p)) := by
  obtain ⟨T,C,hC,_,hSymbol⟩ := cubic_symbol c
  let B := Real.sqrt (c.hbar / 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let S (p : Space3 × Space3) := ∏ i, Real.sqrt ‖planeTriple p i‖
  let K (b : Spins 3) (p : Space3 × Space3) := T (planeTriple p) b * ((B^3*S p : ℝ) : ℂ)
  let F (b : Spins 3) (i : Fin 3) (p : Space3 × Space3) (u : Amp) :=
    shiftAmp (freeFlight t u) (planeTriple p i) (b i)
  refine ⟨Spins 3, inferInstance, C*B^3, K, F, by positivity, ?_⟩
  have hNZ : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i, planeTriple p i ≠ 0 :=
    (eventually_all.mpr fun i =>
      (plane_leg_quasiMeasurePreserving i).ae (Measure.ae_ne (volume : Measure Space3) 0))
  filter_upwards [hNZ] with p hp
  let k := planeTriple p
  have hSp : 0 < S p := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (norm_pos_iff.mpr (hp i))
  refine ⟨fun u => ?_, fun b => ?_, fun b i u v => ?_, fun b i u => pulsePlanePolar_shift_norm t u _ _⟩
  · rw [(hSymbol k hp).1]
    apply Finset.sum_congr rfl
    intro b _
    have hWhite (i : Fin 3) : white c.hbar (shiftAmp (freeFlight t u)) (k i) (b i) =
        ((B * Real.sqrt ‖k i‖ : ℝ) : ℂ) * F b i p u := by
      rw [white, show c.hbar * ‖k i‖ / 2 = (c.hbar / 2) * ‖k i‖ by ring,
        Real.sqrt_mul (div_nonneg c.quantum.le (by norm_num))]
    simp_rw [hWhite, Complex.ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.ofReal_prod]
    simp only [K, S, k, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · have hSq : (∏ i, ‖k i‖) = (S p)^2 := by
      dsimp only [S]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (norm_nonneg _)).symm
    have hk := (hSymbol k hp).2 b
    change ‖T k b‖ ≤ C * momentumRadius k / ∏ i, ‖k i‖ at hk
    rw [hSq] at hk
    have hMass : momentumRadius k ≤ (1+momentumRadius k)^2 := by
      nlinarith only [sq_nonneg (momentumRadius k), (momentumRadius_pos hp).le]
    change ‖K b p‖ ≤ C*B^3*(1+momentumRadius k)^2 / S p
    calc
      _ ≤ (C * momentumRadius k / (S p)^2) * (B^3*S p) := by
        dsimp only [K]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ B^3*S p)]
        exact mul_le_mul_of_nonneg_right hk (by positivity)
      _ = C*B^3*momentumRadius k / S p := by field_simp [hSp.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by positivity)) hSp.le
  · constructor <;> by_cases h : b i = sc <;>
      simp [F, shiftAmp, rotateScalar, signAmp, undoScalar, realMate, freeFlight, h, map_add, map_sub] <;> ring

theorem pulsePlanePolar_shear_bound (c : Constants) (t : ℝ) {a : Amp} (ha : Annular a)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (haSupp : ∀ k, ‖k‖ ∉ Icc r R → a k = 0) :
    ∃ C ≥ (0:ℝ), ∀ᵐ p ∂volume, ∀ g : Amp,
      ‖pulsePlanePolar (fun u p =>
        cubicKernel c (white c.hbar (shiftAmp (freeFlight t u))) (planeTriple p)) a g p‖ ≤
        C * pulsePlaneWeight (2*R) p * pulsePlaneProbe g p :=
  pulsePlanePolar_bound (pulsePlaneExpansion_shear c t) ha hr hR haSupp

/-- A measurable diagonal cubic density is integrable on an annular amplitude. -/
theorem pulsePlaneExpansion_integrable {D : Amp → Space3 × Space3 → ℂ} (hD : PulsePlaneExpansion D)
    {a : Amp} (ha : Annular a) (hM : AEStronglyMeasurable (D a) volume) : Integrable (D a) := by
  obtain ⟨r,R,hr,hR,hSupp⟩ := ha.2.2
  obtain ⟨C,_,hBound⟩ := pulsePlanePolar_bound hD ha hr hR hSupp
  let χ (L : ℝ) (_ : Space3 × Space3) : ℝ := if L = 0 then 0 else 1
  have hχ (L : ℝ) : Measurable (χ L) := measurable_const
  have hχB (L : ℝ) (z : Space3 × Space3) : ‖χ L z‖ ≤ 1 := by
    by_cases h : L = 0 <;> simp [χ, h]
  have hχLim (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
      ∀ᵐ z ∂volume, Tendsto (fun n => χ (L n) z) atTop (𝓝 1) := by
    refine .of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    simp [χ, ne_of_gt (zero_lt_one.trans_le hn)]
  obtain ⟨_,_,hMajor⟩ := pulsePlaneFilter (by linarith : 0 < 2*R) χ hχ hχB hχLim
  have hI : Integrable (fun p => pulsePlaneWeight (2*R) p * pulsePlaneProbe a p) := by
    simpa [χ] using ((hMajor 0).2 a ha.1).1
  obtain ⟨ι,finite,_,K,F,_,hExp⟩ := hD
  let _ : Fintype ι := finite
  have hDiag : ∀ᵐ p ∂volume, pulsePlanePolar D a a p = 3 * D a p := by
    filter_upwards [hExp] with p hp
    have h₂ : D (a+a) p = 8 * D a p := by
      rw [hp.1 (a+a), hp.1 a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Fin.prod_univ_three, (hp.2.2.1 b _ a a).1]
      ring
    have h₀ : D (a-a) p = 0 := by
      rw [hp.1 (a-a)]
      apply Finset.sum_eq_zero
      intro b _
      have hF₀ : F b 0 p 0 = 0 := by simpa only [sub_self] using (hp.2.2.1 b 0 a a).2
      simp only [Fin.prod_univ_three, sub_self, hF₀, zero_mul, mul_zero]
    rw [pulsePlanePolar, h₂, h₀]
    ring
  apply (hI.const_mul (C/3)).mono' hM
  filter_upwards [hDiag,hBound] with p hp hP
  have h := hP a
  rw [hp, norm_mul, show ‖(3:ℂ)‖ = 3 by norm_num] at h
  linarith only [h]

end QG.Scalar.Dynamics.Radiation
