import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkRay
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkMasked
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDilation
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOscillation

/-! Norm decay of a crossed or sum contraction on a fixed soft slice.
The incident factor may contain an arbitrary bounded angular phase.
Only the remaining profile needs a convergent subsequence. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private softMarkInput_dilate from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDilation
open private softMarkOscillation_phase_diff from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOscillation
open private split_conj_phase from QG.Scalar.Scattering.Clustering.FieldSplitSector

def softMarkResponse (cross : Bool) (K : Shell 2 → Space3 → ℂ)
    (r s : ℝ) (f : Shell 2 → ℂ) (q : Shell 2) : ℂ :=
  ∫ p, cis (softMarkAngle cross r s q p) * (K q p * f (softMarkInput cross q p))

private def arg (cross : Bool) (i : Fin 4) (k : Shell 4) : Shell 2 :=
  softMarkInput cross ![k 0,k 1] (k i)

private def both (cross : Bool) (f : Shell 2 → ℂ) (k : Shell 4) : ℂ :=
  f (arg cross 2 k) * conj (f (arg cross 3 k))

private def pulse (cross : Bool) (r s : ℝ) (k : Shell 4) : ℂ :=
  cis (softMarkPhase cross r s ![k 0,k 1] (k 2) - softMarkPhase cross r s ![k 0,k 1] (k 3))

private theorem pulse_norm (cross : Bool) (r s : ℝ) (k : Shell 4) :
    ‖pulse cross r s k‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem pulse_measurable (cross : Bool) (r s : ℝ) : Measurable (pulse cross r s) := by
  apply Continuous.measurable
  unfold pulse
  cases cross <;> simp [softMarkPhase,cis] <;> fun_prop

private theorem both_measurable (cross : Bool) {f : Shell 2 → ℂ} (h : Measurable f) :
    Measurable (both cross f) :=
  (h.comp (softMark_input_pull cross 2 (.inl rfl)).measurable).mul
    (Complex.continuous_conj.measurable.comp
      (h.comp (softMark_input_pull cross 3 (.inr rfl)).measurable))

private theorem both_bound (cross : Bool) {B : ℝ} {f : Shell 2 → ℂ}
    (h : ∀ x, ‖f x‖ ≤ B) (k : Shell 4) : ‖both cross f k‖ ≤ B^2 := by
  rw [both,norm_mul,Complex.norm_conj,pow_two]
  exact mul_le_mul (h _) (h _) (norm_nonneg _) ((norm_nonneg _).trans (h 0))

private theorem response_square (cross : Bool) (r s : ℝ)
    {K : Shell 2 → Space3 → ℂ} (hK : AEMeasurable (softMarkSquare K) volume)
    {M : Shell 4 → ℝ} (hM : Integrable M) (h : ∀ᵐ k ∂volume, ‖softMarkSquare K k‖ ≤ M k)
    {f : Shell 2 → ℂ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    let A := fun k => pulse cross r s k * (both cross f k * softMarkSquare K k)
    Integrable A ∧ (∫ k, A k) = ((∫ q, ‖softMarkResponse cross K r s f q‖^2 : ℝ) : ℂ) ∧
      (∫ q, ‖softMarkResponse cross K r s f q‖^2) ≤ ∫ k, C^2 * M k := by
  intro A
  have hbound : ∀ᵐ k ∂volume, ‖A k‖ ≤ C^2 * M k := by
    filter_upwards [h] with k hk
    dsimp only [A]
    rw [norm_mul,pulse_norm,one_mul,norm_mul]
    exact mul_le_mul (both_bound cross hb k) hk (norm_nonneg _) (sq_nonneg _)
  have hi := hM.const_mul (C^2)
  have hA : Integrable A := hi.mono' ((pulse_measurable cross r s).aemeasurable.mul
    ((both_measurable cross hf).aemeasurable.mul hK)).aestronglyMeasurable hbound
  let G := fun q p => cis (softMarkAngle cross r s q p) * (K q p * f (softMarkInput cross q p))
  have he : A = softMarkSquare G := by
    funext k
    simp only [A,pulse,both,arg,G,softMarkSquare,map_mul,
      ← softMarkOscillation_phase_diff,← split_conj_phase]
    ring
  have hs : (∫ k, A k) = ((∫ q, ‖softMarkResponse cross K r s f q‖^2 : ℝ) : ℂ) := by
    rw [he]
    exact (softMark_square (f := G) (he ▸ hA)).2
  refine ⟨hA,hs,?_⟩
  have hn := (norm_integral_le_integral_norm A).trans (integral_mono_ae hA.norm hi hbound)
  rwa [hs,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hn

theorem softMark_response_bound (cross : Bool)
    {K : Shell 2 → Space3 → ℂ} (hK : AEMeasurable (softMarkSquare K) volume)
    {M : Shell 4 → ℝ} (hM : Integrable M) (h : ∀ᵐ k ∂volume, ‖softMarkSquare K k‖ ≤ M k)
    (r s : ℝ) {f : Shell 2 → ℂ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ q, ‖softMarkResponse cross K r s f q‖^2) ≤ ∫ k, C^2 * M k :=
  (response_square cross r s hK hM h hf hb).2.2

private theorem both_error (cross : Bool) {f g : ℕ → Shell 2 → ℂ}
    {C B : ℝ} (hf : ∀ᶠ j in atTop, ∀ q, ‖f j q‖ ≤ C) (hg : ∀ j q, ‖g j q‖ ≤ B)
    (he : ∀ᵐ q ∂volume, Tendsto (fun j => f j q - g j q) atTop (𝓝 0)) :
    ∀ᵐ k ∂volume, Tendsto (fun j => both cross (f j) k - both cross (g j) k) atTop (𝓝 0) := by
  filter_upwards [(softMark_input_pull cross 2 (.inl rfl)).ae he,
    (softMark_input_pull cross 3 (.inr rfl)).ae he] with k hk hl
  let q := arg cross 2 k
  let p := arg cross 3 k
  have h₁ : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖conj (f j p)‖) :=
    ⟨C,show ∀ᶠ j in atTop, ‖conj (f j p)‖ ≤ C from hf.mono fun _ h => by
      rw [Complex.norm_conj]; exact h p⟩
  have h₂ : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖g j q‖) :=
    ⟨B,show ∀ᶠ j in atTop, ‖g j q‖ ≤ B from .of_forall fun j => hg j q⟩
  have h₃ : Tendsto (fun j => conj (f j p - g j p)) atTop (𝓝 0) := by
    have ht := (Complex.continuous_conj.tendsto 0).comp hl
    rw [map_zero] at ht
    exact ht
  have h := (hk.zero_mul_isBoundedUnder_le h₁).add (isBoundedUnder_le_mul_tendsto_zero h₂ h₃)
  rw [add_zero] at h
  refine h.congr fun j => ?_
  change (f j q - g j q) * conj (f j p) + g j q * conj (f j p - g j p) =
    f j q * conj (f j p) - g j q * conj (g j p)
  rw [map_sub]
  ring

/-- A uniform error in the formation multiplier is unnecessary. A bounded,
a.e. vanishing error is enough for the squared response at a fixed mark. -/
theorem softMark_response (cross : Bool)
    {K : ℕ → Shell 2 → Space3 → ℂ} (hK : FastTreeMoving fun j => softMarkSquare (K j))
    {M : Shell 4 → ℝ} (hM : Integrable M)
    (h : ∀ j, ∀ᵐ k ∂volume, ‖softMarkSquare (K j) k‖ ≤ M k)
    (r s : ℕ → ℝ) (hr : Tendsto (fun j => |r j|) atTop atTop)
    {f : ℕ → Shell 2 → ℂ} (hf : ∀ j, Measurable (f j))
    {C : ℝ} (hc : ∀ᶠ j in atTop, ∀ q, ‖f j q‖ ≤ C)
    (u g : ℕ → Shell 2 → ℂ) (hu : ∀ j, Measurable (u j)) (hu₁ : ∀ j q, ‖u j q‖ ≤ 1)
    (hu₀ : ∀ j (b : ℝ), 0 < b → ∀ q, u j (b • q) = u j q)
    (hg : ∀ j, Measurable (g j)) {B : ℝ} (hb : ∀ j q, ‖g j q‖ ≤ B)
    (hs : ∀ v : ℕ → ℕ, StrictMono v → ∃ w : ℕ → ℕ, StrictMono w ∧
      ∃ G : Shell 2 → ℂ, ∀ q, Tendsto (fun j => g (v (w j)) q) atTop (𝓝 (G q)))
    (he : ∀ᵐ q ∂volume, Tendsto (fun j => f j q - u j q * g j q) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ q, ‖softMarkResponse cross (K j) (r j) (s j) (f j) q‖^2)
      atTop (𝓝 0) := by
  let Z := fun j => softMarkSquare (K j)
  let A (j : ℕ) (k : Shell 4) (w : Shell 2 → ℂ) :=
    pulse cross (r j) (s j) k * (both cross w k * Z j k)
  let F (j : ℕ) (k : Shell 4) := A j k (f j)
  let v j q := u j q * g j q
  let H (j : ℕ) (k : Shell 4) := A j k (v j)
  have hv (j) : Measurable (v j) := (hu j).mul (hg j)
  have hvb (j q) : ‖v j q‖ ≤ B := by
    rw [show v j q = u j q * g j q from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu₁ j q)).trans (hb j q)
  have hG : FastTreeMoving (fun j => both cross (g j)) := by
    refine ⟨fun j => (both_measurable cross (hg j)).aemeasurable,?_⟩
    intro l hl
    obtain ⟨w,hw,G,hG⟩ := hs l hl
    refine ⟨w,hw,both cross G,.of_forall fun k => ?_⟩
    exact (hG _).mul ((Complex.continuous_conj.tendsto _).comp (hG _))
  have hH : Tendsto (fun j => ∫ k, H j k) atTop (𝓝 0) := by
    have hBnd (j) : ∀ᵐ k ∂volume, ‖both cross (g j) k * Z j k‖ ≤ B^2 * M k := by
      filter_upwards [h j] with k hk
      rw [norm_mul]
      exact mul_le_mul (both_bound cross (hb j) k) hk (norm_nonneg _) (sq_nonneg _)
    have hRay (j) (b : ℝ) (hp : 0 < b) (k : Shell 4) :
        both cross (u j) (b • k) = both cross (u j) k := by
      have harg (i) : arg cross i (b • k) = b • arg cross i k := by
        have hq : ![(b • k) 0,(b • k) 1] = b • (![k 0,k 1] : Shell 2) := by
          funext l; fin_cases l <;> rfl
        rw [arg,hq,Pi.smul_apply,softMarkInput_dilate]
        rfl
      simp only [both,harg,hu₀ j b hp]
    have hu' (j k) : ‖both cross (u j) k‖ ≤ 1 := by
      simpa only [one_pow] using both_bound cross (hu₁ j) k
    refine (softMark_ray_phase cross r s hr _ (hG.mul hK) (hM.const_mul (B^2)) hBnd
      (fun j => both cross (u j)) (fun j => both_measurable cross (hu j)) hRay hu').congr
        fun j => integral_congr_ae (.of_forall fun k => ?_)
    simp only [H,A,pulse,both,v,map_mul,Z]
    ring
  have hI (j) := (response_square cross (r j) (s j) (hK.measurable j)
    hM (h j) (hv j) (hvb j)).1
  have hE : Tendsto (fun j => ∫ k, F j k - H j k) atTop (𝓝 0) := by
    rw [← integral_zero (Shell 4) ℂ]
    refine tendsto_integral_filter_of_dominated_convergence (fun k => (C^2 + B^2) * M k)
      ?_ ?_ (hM.const_mul _) ?_
    · filter_upwards [hc] with j hj
      exact ((response_square cross (r j) (s j) (hK.measurable j) hM (h j) (hf j) hj).1.sub
        (hI j)).aestronglyMeasurable
    · filter_upwards [hc] with j hj
      filter_upwards [h j] with k hk
      dsimp only [F,H,A]
      rw [← mul_sub,← sub_mul,norm_mul,pulse_norm,one_mul,norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (both_bound cross hj k)
        (both_bound cross (hvb j) k))) hk (norm_nonneg _) (by positivity)
    · filter_upwards [both_error cross hc hvb he,ae_all_iff.mpr h] with k hk hZ
      have hz := isBoundedUnder_le_mul_tendsto_zero
        (f := fun j => pulse cross (r j) (s j) k * Z j k)
        (show IsBoundedUnder (· ≤ ·) atTop (fun j => ‖pulse cross (r j) (s j) k * Z j k‖) from
          ⟨M k,show ∀ᶠ j in atTop, ‖pulse cross (r j) (s j) k * Z j k‖ ≤ M k from by
            exact .of_forall fun j => by rw [norm_mul,pulse_norm,one_mul]; exact hZ j⟩) hk
      refine hz.congr fun j => ?_
      dsimp only [F,H,A]
      ring
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_zero]
  have hlim := hE.add hH
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [hc] with j hj
  obtain ⟨hi,heq,_⟩ := response_square cross (r j) (s j) (hK.measurable j) hM (h j) (hf j) hj
  exact (congrArg (· + ∫ k, H j k)
    (integral_sub (μ := volume) (f := F j) (g := H j) hi (hI j))).trans
      ((sub_add_cancel _ _).trans heq)

end QG.Scalar.Scattering
