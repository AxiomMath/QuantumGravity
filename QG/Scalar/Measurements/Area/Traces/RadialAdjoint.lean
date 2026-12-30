import QG.Scalar.Measurements.Area.Traces.RadialGram

/-! Full-line duality of the incoming and outgoing radial Cayley factors. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace QG.Scalar.Measurements.Area.Cone

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private profileKernel profileResolvent profileCayley profileKernel_integrable
  profileCayley_continuous profileCayley_integrable from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private profile_bound from QG.Scalar.Measurements.Area.Traces.RadialGram

private def raiseKernel (k : ℕ) (g : ℝ → ℂ) (s r : ℝ) : ℂ :=
  (Real.exp (-s - s/(k : ℝ)) : ℂ) * g (Real.exp (-(s/(k : ℝ))) * r)

private def raiseResolvent (k : ℕ) (g : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ s, raiseKernel k g s r ∂positiveTime

/-- The radial operator adjoint to one degree-lowering factor under the
ordinary line integral against a bounded complex test. -/
def raise (k : ℕ) (g : ℝ → ℂ) (r : ℝ) : ℂ := g r - 2 * raiseResolvent k g r

/-- Starting from the ordinary outgoing wave, install the increasing degrees. -/
def raiseAll : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, g => g
  | k + 1, g => raise (k + 1) (raiseAll k g)

private theorem raiseWeight_integrable (k : ℕ) (hk : 0 < k) :
    Integrable (fun s : ℝ => Real.exp (-s-s/(k : ℝ))) positiveTime := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : (fun s : ℝ => Real.exp (-s-s/(k : ℝ))) =
      fun s : ℝ => Real.exp ((-1-1/(k : ℝ))*s) := by
    funext s
    congr 1
    ring
  rw [he]
  exact integrableOn_exp_mul_Ioi (by linarith [one_div_pos.mpr hk']) 0

private theorem raiseKernel_bound (k : ℕ) {g : ℝ → ℂ} {M : ℝ}
    (hM : ∀ r, ‖g r‖ ≤ M) (s r : ℝ) :
    ‖raiseKernel k g s r‖ ≤ Real.exp (-s-s/(k : ℝ)) * M := by
  rw [raiseKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le

private theorem raise_data (k : ℕ) (hk : 0 < k) {g : ℝ → ℂ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ r, ‖g r‖ ≤ M) :
    Continuous (raise k g) ∧ ∃ N : ℝ, ∀ r, ‖raise k g r‖ ≤ N := by
  have hD := (raiseWeight_integrable k hk).mul_const M
  have he : Continuous (raiseResolvent k g) := by
    unfold raiseResolvent
    apply continuous_of_dominated (bound := fun s => Real.exp (-s-s/(k : ℝ)) * M)
    · intro r
      exact (show Continuous (fun s => raiseKernel k g s r) by
        unfold raiseKernel
        fun_prop).aestronglyMeasurable
    · exact fun r => ae_of_all _ fun s => raiseKernel_bound k hM s r
    · exact hD
    · exact ae_of_all _ fun s => (show Continuous (raiseKernel k g s) by
        unfold raiseKernel
        fun_prop)
  refine ⟨hg.sub (continuous_const.mul he), M+2*(∫ s, Real.exp (-s-s/(k : ℝ))*M ∂positiveTime), ?_⟩
  intro r
  have hb := norm_integral_le_of_norm_le (f := fun s => raiseKernel k g s r) hD
    (ae_of_all _ fun s => raiseKernel_bound k hM s r)
  calc
    ‖raise k g r‖ ≤ ‖g r‖ + ‖(2 : ℂ) * raiseResolvent k g r‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_mul, Complex.norm_ofNat]; exact add_le_add (hM r) (mul_le_mul_of_nonneg_left hb (by norm_num))

private theorem lowerKernel_dilation (k : ℕ) (f : ℝ → ℝ) (g : ℝ → ℂ) (s : ℝ) :
    (∫ r, (profileKernel (k : ℝ) f s r : ℂ) * g r) =
      ∫ r, (f r : ℂ) * raiseKernel k g s r := by
  let A (r : ℝ) := (f r : ℂ) * g (Real.exp (-(s/(k : ℝ))) * r)
  have hscale : Real.exp (-(s/(k : ℝ))) * Real.exp (s/(k : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ = (Real.exp (-s) : ℂ) * ∫ r, A (Real.exp (s/(k : ℝ)) * r) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        dsimp only [profileKernel, A]
        rw [← mul_assoc (Real.exp (-(s/(k : ℝ)))) (Real.exp (s/(k : ℝ))) r, hscale, one_mul,
          Complex.ofReal_mul]
        ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left, ← Real.exp_neg, abs_of_pos (Real.exp_pos _),
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show -s + -(s/(k : ℝ)) = -s-s/(k : ℝ) by ring, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      unfold A raiseKernel
      ring

private theorem lowerResolvent_pair (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (hfi : Integrable f) (hg : Continuous g)
    {M : ℝ} (hM : ∀ r, ‖g r‖ ≤ M) :
    (∫ r, (profileResolvent (k : ℝ) f r : ℂ) * g r) =
      ∫ r, (f r : ℂ) * raiseResolvent k g r := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hCore := profileKernel_integrable hk' hf hfi
  let X (s r : ℝ) := (profileKernel (k : ℝ) f s r : ℂ) * g r
  have hX : Integrable (Function.uncurry X) (positiveTime.prod volume) := by
    refine (hCore.norm.mul_const M).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((Complex.ofRealCLM.integrable_comp hCore).aestronglyMeasurable.mul
        (hg.comp continuous_snd).aestronglyMeasurable)
    · change ‖X p.1 p.2‖ ≤ _
      dsimp only [X]
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  let Z (s r : ℝ) := (f r : ℂ) * raiseKernel k g s r
  have hZ : Integrable (Function.uncurry Z) (positiveTime.prod volume) := by
    have hCont : Continuous (Function.uncurry Z) := by unfold Z raiseKernel Function.uncurry; fun_prop
    refine ((raiseWeight_integrable k hk).mul_prod (hfi.norm.mul_const M)).mono'
      hCont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖Z p.1 p.2‖ ≤ Real.exp (-p.1-p.1/(k : ℝ)) * (‖f p.2‖*M)
    dsimp only [Z]
    rw [norm_mul, Complex.norm_real]
    calc
      _ ≤ ‖f p.2‖ * (Real.exp (-p.1-p.1/(k : ℝ)) * M) :=
        mul_le_mul_of_nonneg_left (raiseKernel_bound k hM p.1 p.2) (norm_nonneg _)
      _ = _ := by ring
  calc
    _ = ∫ r, ∫ s, X s r ∂positiveTime := by
      apply integral_congr_ae
      filter_upwards [hCore.prod_left_ae] with r hr
      have he := Complex.ofRealCLM.integral_comp_comm hr
      change (∫ s, (profileKernel (k : ℝ) f s r : ℂ) ∂positiveTime) =
        (profileResolvent (k : ℝ) f r : ℂ) at he
      rw [← he, ← integral_mul_const]
    _ = ∫ s, (∫ r, X s r) ∂positiveTime := (integral_integral_swap hX).symm
    _ = ∫ s, (∫ r, Z s r) ∂positiveTime :=
      integral_congr_ae (ae_of_all _ (lowerKernel_dilation k f g))
    _ = ∫ r, ∫ s, Z s r ∂positiveTime := integral_integral_swap hZ
    _ = _ := by simp only [Z, integral_const_mul, raiseResolvent]

private theorem lower_pair (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (hfi : Integrable f) (hg : Continuous g)
    {M : ℝ} (hM : ∀ r, ‖g r‖ ≤ M) :
    (∫ r, (lower k f r : ℂ) * g r) = ∫ r, (f r : ℂ) * raise k g r := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hi {u : ℝ → ℝ} (hu : Integrable u) : Integrable (fun r => (u r : ℂ) * g r) := by
    have hfC := Complex.ofRealCLM.integrable_comp hu
    refine (hu.norm.mul_const M).mono' (hfC.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun r => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hR : Integrable (profileResolvent (k : ℝ) f) :=
    (profileKernel_integrable hk' hf hfi).integral_prod_right
  obtain ⟨hcont, N, hN⟩ := raise_data k hk hg hM
  have hRes (r : ℝ) : raiseResolvent k g r = (g r - raise k g r)/2 := by unfold raise; ring
  have hZi : Integrable (fun r => (f r : ℂ) * raiseResolvent k g r) := by
    simp_rw [hRes, ← mul_div_assoc, mul_sub]
    apply ((hi hfi).sub ?_).div_const
    refine (hfi.norm.mul_const N).mono'
      ((Complex.ofRealCLM.integrable_comp hfi).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (ae_of_all _ fun r => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _)
  have hL (r : ℝ) : (lower k f r : ℂ) * g r =
      (f r : ℂ) * g r - 2 * ((profileResolvent (k : ℝ) f r : ℂ) * g r) := by
    unfold lower profileCayley
    push_cast
    ring
  have hG (r : ℝ) : (f r : ℂ) * raise k g r =
      (f r : ℂ) * g r - 2 * ((f r : ℂ) * raiseResolvent k g r) := by unfold raise; ring
  simp_rw [hL, hG]
  rw [integral_sub (hi hfi) ((hi hR).const_mul 2), integral_sub (hi hfi) (hZi.const_mul 2),
    integral_const_mul, integral_const_mul, lowerResolvent_pair k hk hf hfi hg hM]

theorem raiseAll_data (l : ℕ) {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ} (hM : ∀ r, ‖g r‖ ≤ M) :
    Continuous (raiseAll l g) ∧ ∃ N : ℝ, ∀ r, ‖raiseAll l g r‖ ≤ N := by
  induction l with
  | zero => exact ⟨hg, M, hM⟩
  | succ k ih =>
    obtain ⟨hc, _, hb⟩ := ih
    exact raise_data (k+1) (Nat.succ_pos k) hc hb

/-- Adjoint identity for the iterated radial degree change, with Lebesgue
measure and no cutoff on the original profile. -/
theorem lowerAll_pair (l : ℕ) {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (hfi : Integrable f) {A : ℝ} (hA : ∀ r, ‖f r‖ ≤ A)
    (hg : Continuous g) {M : ℝ} (hM : ∀ r, ‖g r‖ ≤ M) :
    (∫ r, (lowerAll l f r : ℂ) * g r) = ∫ r, (f r : ℂ) * raiseAll l g r := by
  induction l generalizing f A with
  | zero => rfl
  | succ k ih =>
    have hk := Nat.succ_pos k
    have hk' : 0 < ((k+1 : ℕ) : ℝ) := by exact_mod_cast hk
    have hC := profileCayley_continuous ((k+1 : ℕ) : ℝ) hf A hA
    have hI := profileCayley_integrable hk' hf hfi
    obtain ⟨hg', _, hM'⟩ := raiseAll_data k hg hM
    change (∫ r, (lowerAll k (lower (k+1) f) r : ℂ) * g r) =
      ∫ r, (f r : ℂ) * raise (k+1) (raiseAll k g) r
    calc
      _ = ∫ r, (lower (k+1) f r : ℂ) * raiseAll k g r :=
        ih hC hI (fun r => profile_bound ((k+1 : ℕ) : ℝ) hA r)
      _ = _ := lower_pair (k+1) hk hf hfi hg' hM'

end QG.Scalar.Measurements.Area.Cone
