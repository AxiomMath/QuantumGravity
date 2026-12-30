import QG.Scalar.BlackHoles.Binding.PrivateRegisters.EnergySeparation
import QG.Spectral.Core
import QG.Recognition.Uniform

/-! Spectral separation for the two unbounded generators in Volume V (`sp:V:gap`). The
bounded window estimate extends by strong convergence of the spectral projections. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Scalar.Binding
open ScalarModel Recognition QG.Spectral

variable {H K : Hilbert}

private theorem realMultiplier_integrable (S : Spectrum H) {f : ℝ → ℝ}
    (hf : IsBoundedBorel (fun x => (f x : ℂ))) (v : H.E) :
    Integrable f (S.law v) := by
  let := S.finite v
  obtain ⟨C, hC⟩ := hf.2
  refine (integrable_const C).mono' (Complex.measurable_re.comp hf.1).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simpa only [Complex.norm_real] using hC x

private theorem realMultiplier_selfAdjoint (S : Spectrum H) {f : ℝ → ℝ}
    (hf : IsBoundedBorel (fun x => (f x : ℂ))) :
    IsSelfAdjoint (S.bounded fun x => (f x : ℂ)) := by
  change (S.bounded _).adjoint = S.bounded _
  rw [boundedAdj S hf]
  congr 1
  ext x
  simp [Pi.star_apply]

private theorem realMultiplier_le (S : Spectrum H) {f g : ℝ → ℝ}
    (hf : IsBoundedBorel (fun x => (f x : ℂ)))
    (hg : IsBoundedBorel (fun x => (g x : ℂ))) (hle : ∀ x, f x ≤ g x) :
    S.bounded (fun x => (f x : ℂ)) ≤ S.bounded (fun x => (g x : ℂ)) := by
  rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
  intro v
  have h : ⟪(S.bounded (fun x => (g x : ℂ)) - S.bounded (fun x => (f x : ℂ))) v, v⟫_ℂ =
      ((∫ x, g x ∂S.law v) - (∫ x, f x ∂S.law v) : ℝ) := by
    rw [← inner_conj_symm, sub_apply, inner_sub_right, boundedDiag S hg v, boundedDiag S hf v,
      integral_complex_ofReal, integral_complex_ofReal]
    simp
  rw [h, RCLike.re_to_complex]
  exact ⟨rfl, sub_nonneg.mpr (integral_mono
    (realMultiplier_integrable S hf v) (realMultiplier_integrable S hg v) hle)⟩

private theorem realMultiplier_const (S : Spectrum H) (c : ℝ) :
    S.bounded (fun _ => (c : ℂ)) = c • (1 : Op H) := by
  ext v
  simpa only [smul_apply, one_apply_eq_self, Complex.coe_smul] using
    graphUnique (graphBounded S (bbConst (c : ℂ)) v) (graphConst S v c)

/-- The energy on the window, extended by the endpoint outside the window. -/
private def windowEnergy (s : Set ℝ) (c x : ℝ) : ℝ := by
  classical
  exact s.piecewise id (fun _ => c) x

private theorem windowEnergy_bounded {s : Set ℝ} {n : ℕ} (hs : MeasurableSet s)
    (hband : s ⊆ band freq n) (c : ℝ) :
    IsBoundedBorel (fun x => (windowEnergy s c x : ℂ)) := by
  classical
  refine ⟨Complex.measurable_ofReal.comp (measurable_id.piecewise hs measurable_const),
    max (n : ℝ) ‖c‖, fun x => ?_⟩
  by_cases hx : x ∈ s
  · simpa [windowEnergy, hx, freq] using
      (show ‖freq x‖ ≤ (n : ℝ) from hband hx).trans (le_max_left (n : ℝ) ‖c‖)
  · simp [windowEnergy, hx]

private theorem windowEnergy_graph (S : Spectrum H) {s : Set ℝ} (hs : MeasurableSet s)
    (c : ℝ) (hc : IsBoundedBorel (fun x => (windowEnergy s c x : ℂ))) (v : H.E) :
    Graph S.operator (S.P s v) (S.bounded (fun x => (windowEnergy s c x : ℂ)) (S.P s v)) := by
  have he : freq * ind s = (fun x => (windowEnergy s c x : ℂ)) * ind s := by
    ext x
    by_cases hx : x ∈ s <;> simp [windowEnergy, freq, ind, hx]
  rw [Spectrum.operator, ← boundedInd S hs]
  apply (graphProduct (indBB hs).1 freqMeas (graphBounded S (indBB hs) v)).mpr
  rw [he, boundedMul S hc (indBB hs)]
  exact graphBounded S (bbMul hc (indBB hs)) v

private theorem projection_opNorm_le_one (S : Spectrum H) {s : Set ℝ} (hs : MeasurableSet s) :
    ‖S.P s‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact (fromSpectral S).toEvents.contract hs v

private theorem bounded_window_separation (A : Spectrum K) (B : Spectrum H) (J D : Between H K)
    (defect : ∀ v w, Graph B.operator v w → Graph A.operator (J v) (J w + D v))
    {a b : ℝ} (hab : b < a) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsa : s ⊆ Ici a) (htb : t ⊆ Iic b)
    {n : ℕ} (hsn : s ⊆ band freq n) (htn : t ⊆ band freq n) :
    ‖(A.P s).comp (J.comp (B.P t))‖ ≤ ‖D‖ / (a - b) := by
  let A₀ := A.bounded (fun x => (windowEnergy s a x : ℂ))
  let B₀ := B.bounded (fun x => (windowEnergy t b x : ℂ))
  let J₀ := (A.P s).comp (J.comp (B.P t))
  have hAs := windowEnergy_bounded hs hsn a
  have hBt := windowEnergy_bounded ht htn b
  have hlo : a • (1 : Op K) ≤ A₀ := by
    rw [← realMultiplier_const A a]
    exact realMultiplier_le A (bbConst _) hAs fun x => by
      by_cases hx : x ∈ s
      · simpa [windowEnergy, hx] using hsa hx
      · simp [windowEnergy, hx]
  have hhi : B₀ ≤ b • (1 : Op H) := by
    rw [← realMultiplier_const B b]
    exact realMultiplier_le B hBt (bbConst _) fun x => by
      by_cases hx : x ∈ t
      · simpa [windowEnergy, hx] using htb hx
      · simp [windowEnergy, hx]
  have he : A₀.comp J₀ - J₀.comp B₀ = (A.P s).comp (D.comp (B.P t)) := by
    ext v
    have hB := windowEnergy_graph B ht b hBt v
    have hAB := projectionGraph hs freqMeas (defect _ _ hB)
    have hA := windowEnergy_graph A hs a hAs (J (B.P t v))
    have h := graphUnique hA hAB
    change A₀ (A.P s (J (B.P t v))) = A.P s (J (B₀ (B.P t v)) + D (B.P t v)) at h
    have hcomm : B₀ (B.P t v) = B.P t (B₀ v) := by
      dsimp [B₀]
      rw [← boundedInd B ht, boundedMul B hBt (indBB ht), boundedMul B (indBB ht) hBt,
        mul_comm]
    simp only [J₀, sub_apply, comp_apply, h, hcomm, map_add, add_sub_cancel_left]
  refine (energy_separation_of_order A₀ B₀ J₀ (realMultiplier_selfAdjoint A hAs)
    (realMultiplier_selfAdjoint B hBt) hlo hhi (sub_pos.mpr hab) (by linarith)).trans ?_
  rw [he]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  calc
    ‖(A.P s).comp (D.comp (B.P t))‖ ≤ ‖A.P s‖ * ‖D.comp (B.P t)‖ :=
      (A.P s).opNorm_comp_le _
    _ ≤ ‖D.comp (B.P t)‖ := mul_le_of_le_one_left (norm_nonneg _) (projection_opNorm_le_one A hs)
    _ ≤ ‖D‖ * ‖B.P t‖ := D.opNorm_comp_le _
    _ ≤ ‖D‖ := mul_le_of_le_one_right (norm_nonneg _) (projection_opNorm_le_one B ht)

private theorem windowProjection_tendsto (S : Spectrum H) {s : Set ℝ} (hs : MeasurableSet s)
    (v : H.E) : Tendsto (fun n => S.P (s ∩ band freq n) v) atTop (𝓝 (S.P s v)) := by
  simpa only [inter_comm s, S.inter _ _ (bandMeas freqMeas _) hs, mul_apply_eq_comp, comp_apply]
    using bandLimit S freqMeas (S.P s v)

/-- A bounded graph defect controls transfer from energies at most `b` to
energies at least `a` by the reciprocal gap, for the maximal spectral
multiplication graphs on the two Hilbert spaces. -/
theorem spectral_separation (A : Spectrum K) (B : Spectrum H) (J D : Between H K)
    (defect : ∀ v w, Graph B.operator v w → Graph A.operator (J v) (J w + D v))
    {a b : ℝ} (hab : b < a) :
    ‖(A.P (Ici a)).comp (J.comp (B.P (Iic b)))‖ ≤ ‖D‖ / (a - b) := by
  let s (n : ℕ) := Ici a ∩ band freq n
  let t (n : ℕ) := Iic b ∩ band freq n
  have hs n : MeasurableSet (s n) := measurableSet_Ici.inter (bandMeas freqMeas n)
  have ht n : MeasurableSet (t n) := measurableSet_Iic.inter (bandMeas freqMeas n)
  apply opNorm_le_bound _ (div_nonneg (norm_nonneg _) (sub_nonneg.mpr hab.le))
  intro v
  have hv : Tendsto (fun n => A.P (s n) (J (B.P (t n) v))) atTop
      (𝓝 (A.P (Ici a) (J (B.P (Iic b) v)))) :=
    movingInput (fun n => projection_opNorm_le_one A (hs n))
      (windowProjection_tendsto A measurableSet_Ici)
      ((J.continuous.tendsto _).comp (windowProjection_tendsto B measurableSet_Iic v))
  apply le_of_tendsto' hv.norm
  intro n
  have hn := bounded_window_separation A B J D defect hab (hs n) (ht n)
    inter_subset_left inter_subset_left inter_subset_right inter_subset_right
  exact (((A.P (s n)).comp (J.comp (B.P (t n)))).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg v))

end QG.Scalar.Binding
