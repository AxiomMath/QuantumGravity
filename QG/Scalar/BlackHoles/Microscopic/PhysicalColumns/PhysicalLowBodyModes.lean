import QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarTensorMarkedWave
import QG.ScalarModel.BlackHoles.Stationary

/-! The two positive-frequency TT bands of Volume V, using the original radial bump
construction and the same five odd degree-two angular rows. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Boson QG.Scalar.Binding
open scoped Classical ContDiff ComplexConjugate Topology

namespace QG.Scalar.Microscopic.PhysicalLowBodyModes

open private digitEndpoint digitEndpoint_strictMono normalizedBump normalizedBump_tsupport
  from QG.Scalar.BlackHoles.Binding.Vacancies.Reserve
open private reservedMode_pair_zero from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
open private angularEntry from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarTensorMarkedWave

def radiusScale (s : IdleLaw.Setting) : ℝ := r s.1 ^ (1/5:ℝ)

theorem radiusScale_pos (s : IdleLaw.Setting) : 0 < radiusScale s := by
  unfold radiusScale r
  positivity

def band (s : IdleLaw.Setting) (upper : Bool) : Set ℝ :=
  {ν | ν / radiusScale s ∈ Ioo (if upper then 2 else 1) (if upper then 2.1 else 1.1)}

theorem bands_disjoint (s : IdleLaw.Setting) : Disjoint (band s false) (band s true) := by
  apply Set.disjoint_left.mpr
  intro ν h₁ h₂
  have h₁' : ν / radiusScale s < 1.1 := h₁.2
  have h₂' : 2 < ν / radiusScale s := h₂.1
  linarith

variable {H : Harmonics} (a : Body.Reserve H) (c : Constants) (s : IdleLaw.Setting)

private def dilation (upper : Bool) : ℝ :=
  a.δ 0 / (radiusScale s * (if upper then 41/20 else 21/20))

private theorem dilation_pos (upper : Bool) : 0 < dilation a s upper := by
  have hd := (a.small 0).1.1
  have hs := radiusScale_pos s
  cases upper <;> unfold dilation <;> positivity

/-- Consecutive reserve bumps sufficiently near the upper endpoint are
dilated into the two disjoint normalized bands. -/
def modeIn (upper : Bool) (j : ℕ) (m : Fin 5) : Amp :=
  dilate (dilation a s upper) (ReservedRegister.reservedMode a c 0 (j + 40) m)

theorem modeIn_valid (upper : Bool) (j : ℕ) (m : Fin 5) :
    Amplitude (modeIn a c s upper j m) :=
  dilate_valid (dilation_pos a s upper) (ReservedRegister.reservedMode_amplitude a c 0 (j + 40) m)

theorem modeIn_real (H : Harmonics) (upper : Bool) (j : ℕ) (m : Fin 5)
    (k : Space3) (σ : Component) :
    conj (modeIn (reserve H) c s upper j m k σ) = modeIn (reserve H) c s upper j m k σ := by
  simp [modeIn, dilate, ReservedRegister.reservedMode, QG.ScalarModel.BH.mode,
    reserve, reserveOfWidths, normalizedBump]

private theorem reserve_tail_lower (H : Harmonics) (j : ℕ) {ρ : ℝ}
    (h : ρ ∈ tsupport ((reserve H).g 0 (j + 40))) :
    (41/42 : ℝ) * (reserve H).δ 0 < ρ := by
  let a := reserve H
  have hd : 0 < a.δ 0 := (a.small 0).1.1
  have h₁ : digitEndpoint (a.δ 0) (j + 40) < ρ := by
    have e := normalizedBump_tsupport
      (digitEndpoint_strictMono hd (Nat.lt_succ_self (j + 40))) h
    exact e.1
  have h₂ := (digitEndpoint_strictMono hd).monotone (show 40 ≤ j + 40 by omega)
  have h₃ : digitEndpoint (a.δ 0) 40 = (41/42 : ℝ) * a.δ 0 := by
    unfold digitEndpoint
    norm_num
    ring
  exact (h₃.symm.le.trans h₂).trans_lt h₁

theorem modeIn_support (H : Harmonics) (upper : Bool) (j : ℕ) (m : Fin 5)
    {k : Space3} {σ : Component} (h : modeIn (reserve H) c s upper j m k σ ≠ 0) :
    frequency c k ∈ band s upper ∧ σ ≠ sc := by
  let a := reserve H
  let D := dilation a s upper
  have hD : 0 < D := dilation_pos a s upper
  have hs := radiusScale_pos s
  have hd := (a.small 0).1.1
  have hm : ReservedRegister.reservedMode a c 0 (j + 40) m (D • k) σ ≠ 0 := by
    intro hz
    apply h
    change ((D ^ (3/2:ℝ) : ℝ) : ℂ) * ReservedRegister.reservedMode a c 0 (j + 40) m (D • k) σ = 0
    rw [hz, mul_zero]
  obtain ⟨hρ,hσ⟩ := ReservedRegister.reservedMode_support a c 0 (j + 40) m (D • k) σ hm
  have hl := reserve_tail_lower H j hρ
  have hu := ((a.profiles 0 (j + 40)).2.1 hρ).2
  have he : frequency c (D • k) = a.δ 0 *
      (frequency c k / radiusScale s) / (if upper then 41/20 else 21/20) := by
    rw [frequency, norm_smul, Real.norm_eq_abs, abs_of_pos hD]
    unfold D dilation frequency
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  rw [he] at hl hu
  refine ⟨?_, hσ⟩
  change frequency c k / radiusScale s ∈ Ioo _ _
  cases upper
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true] at hl hu ⊢
    have hl' := (lt_div_iff₀ (by norm_num)).mp hl
    have hu' := (div_lt_iff₀ (by norm_num)).mp hu
    rw [show (reserve H).δ 0 = a.δ 0 from rfl, mul_comm (41/42 : ℝ), mul_assoc] at hl'
    have hl'' := lt_of_mul_lt_mul_left hl' hd.le
    have hu'' := lt_of_mul_lt_mul_left hu' hd.le
    constructor <;> linarith

theorem modeIn_pair_same (upper : Bool) (j i : ℕ) (m l : Fin 5) :
    pairAmp (modeIn a c s upper j m) (modeIn a c s upper i l) =
      if j = i ∧ m = l then 1 else 0 := by
  rw [modeIn, modeIn, dilate_pair (dilation_pos a s upper)]
  by_cases h : j = i
  · subst i
    simpa only [true_and] using ReservedRegister.reservedMode_orthonormal a c 0 (j+40) m l
  · rw [reservedMode_pair_zero a c (show (0, j+40) ≠ (0, i+40) from by
      intro he
      exact h (Nat.add_right_cancel (congrArg Prod.snd he))) m l]
    simp [h]

theorem modeIn_pair_cross (H : Harmonics) (j i : ℕ) (m l : Fin 5) :
    pairAmp (modeIn (reserve H) c s false j m) (modeIn (reserve H) c s true i l) = 0 := by
  unfold pairAmp
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro k
  apply Finset.sum_eq_zero
  intro σ _
  by_cases h : modeIn (reserve H) c s false j m k σ = 0
  · simp [h]
  · have h' : modeIn (reserve H) c s true i l k σ = 0 := by
      by_contra h'
      exact (Set.disjoint_left.mp (bands_disjoint s))
        (modeIn_support c s H false j m h).1 (modeIn_support c s H true i l h').1
    simp [h']

private theorem baseMode_smooth (j : ℕ) (m : Fin 5) (σ : Component) :
    ContDiff ℝ ∞ (fun k => QG.ScalarModel.BH.mode H (angularIndex m) (a.g 0 j) k σ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    have hδ : 0 < a.δ 0 / 2 := by have := (a.small 0).1.1; positivity
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) hδ] with k hk
    have hk' : ‖k‖ < a.δ 0 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hk
    have hzero : a.g 0 j ‖k‖ = 0 := by
      by_contra h
      exact (not_lt_of_ge hk'.le) ((a.profiles 0 j).2.1 (subset_tsupport _ h)).1
    simp [QG.ScalarModel.BH.mode, hzero]
  · have hk' := norm_ne_zero_iff.mpr hk
    have hn := contDiffAt_norm (𝕜 := ℝ) (n := ∞) hk
    have hup := smul_ne_zero (inv_ne_zero hk') hk
    have hnorm : ContDiffAt ℝ ∞ (fun k : Space3 => ‖k‖⁻¹ • k) k :=
      (hn.inv hk').smul contDiffAt_id
    have hrad : ContDiffAt ℝ ∞ (fun p : Space3 => a.g 0 j ‖p‖) k :=
      (contDiff_infty.mpr (a.profiles 0 j).1).contDiffAt.comp k hn
    have hden : ContDiffAt ℝ ∞ (fun p : Space3 => (‖p‖ : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k hn
    rcases σ with ⟨u,v⟩ | ⟨⟩
    · have hang := (ReceiptFarTensorMarkedWave.angularEntry_smooth H (angularIndex m) (u,v) hup).comp
        (f := fun p : Space3 => ‖p‖⁻¹ • p) k hnorm
      have hC : ContDiffAt ℝ ∞ (fun p : Space3 =>
          (angularEntry H (angularIndex m) (u,v) (‖p‖⁻¹ • p) : ℂ)) k :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp k hang
      change ContDiffAt ℝ ∞ (fun p : Space3 => a.g 0 j ‖p‖ *
        (angularEntry H (angularIndex m) (u,v) (‖p‖⁻¹ • p) : ℂ) / (‖p‖ : ℂ)) k
      simp only [div_eq_mul_inv]
      exact (hrad.mul hC).mul (hden.inv (Complex.ofReal_ne_zero.mpr hk'))
    · change ContDiffAt ℝ ∞ (fun _ : Space3 => _ * (0 : ℂ) / _) k
      simp only [mul_zero, zero_div]
      exact contDiffAt_const

theorem modeIn_smooth (upper : Bool) (j : ℕ) (m : Fin 5) (σ : Component) :
    ContDiff ℝ ∞ (fun k => modeIn a c s upper j m k σ) := by
  let D := dilation a s upper
  have hscale (L : ℝ) : ContDiff ℝ ∞ (fun k : Space3 => L • k) :=
    (L • ContinuousLinearMap.id ℝ Space3).contDiff
  change ContDiff ℝ ∞ (fun k => (D ^ (3/2:ℝ) : ℝ) *
    ((c.length ^ (3/2:ℝ) : ℝ) * QG.ScalarModel.BH.mode H (angularIndex m) (a.g 0 (j+40))
      (c.length • (D • k)) σ))
  exact contDiff_const.mul (contDiff_const.mul ((baseMode_smooth a (j+40) m σ).comp
    ((hscale c.length).comp (hscale D))))

end QG.Scalar.Microscopic.PhysicalLowBodyModes
