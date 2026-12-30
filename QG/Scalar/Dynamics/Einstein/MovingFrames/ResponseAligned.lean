import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAgreement
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseOverlapPrice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseStepsOverlap
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseStepsRapid

/-! The reference overlap removes the unknown scalar action before
taking the signed differences. The reference vector is fixed at the
moving central strength, also for the two neighbouring observations. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale} {k : ℕ}
    {U V W A B C : ℕ → Unitary H H} {o : H.E} {y v : ℕ → H.E}

/-- Remove an arbitrary unit phase on each actual turn. -/
theorem ResponseAgreement.phase (h : ResponseAgreement E s U V)
    (hA : ∀ᶠ n in atTop, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ u, U n u = z • A n u) :
    ResponseAgreement E s A V := by
  obtain ⟨ω,hω,he⟩ := h
  have hZ (n : ℕ) : ∃ z : ℂ, ‖z‖ = 1 ∧
      ((∃ a : ℂ, ‖a‖ = 1 ∧ ∀ u, U n u = a • A n u) → ∀ u, U n u = z • A n u) := by
    by_cases ha : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ u, U n u = a • A n u
    · exact ⟨_,ha.choose_spec.1,fun _ => ha.choose_spec.2⟩
    · exact ⟨1,norm_one,fun h => (ha h).elim⟩
  choose z hz hEq using hZ
  refine ⟨fun n => conj (z n) * ω n,fun n => by rw [norm_mul,Complex.norm_conj,hz,hω,one_mul],
    fun {v} hv p hp => ?_⟩
  filter_upwards [he hv p hp,hA] with n hn ha
  have hF := hEq n ha
  have hInv : z n • (U n).symm (v n) = (A n).symm (v n) := by
    apply (A n).injective
    rw [map_smul,← hF,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  have hOne : conj (z n) * z n = 1 := by rw [Complex.conj_mul',hz,Complex.ofReal_one,one_pow]
  constructor
  · have hN := hn.1
    rw [← one_mul ‖_ - _‖,← hz n,← Complex.norm_conj (z n),← norm_smul,hF,smul_sub,
      smul_smul,hOne,one_smul,smul_smul] at hN
    exact hN
  · have hN := hn.2
    rw [← one_mul ‖_ - _‖,← hz n,← norm_smul,smul_sub,hInv,smul_smul] at hN
    rwa [map_mul,starRingEnd_self_apply]

theorem ResponseAgreement.overlap (h : ResponseAgreement E s U V)
    (ho : ‖o‖ = 1) (hc : ScaleColumn E s 1 (fun _ => o)) (hy : ∀ n, ‖y n‖ = 1)
    (hv : ScaleColumn E s 1 v) (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let a := ⟪U n o,y n⟫_ℂ
      let b := ⟪V n o,y n⟫_ℂ
      ‖a • U n (v n) - b • V n (v n)‖ ≤ s.L n^(-p) ∧
      ‖conj a • (U n).symm (v n) - conj b • (V n).symm (v n)‖ ≤ s.L n^(-p) := by
  obtain ⟨ω,hω,hb⟩ := h
  have hp' : 0 < p+2 := by positivity
  filter_upwards [hb hc _ hp',hb hv _ hp',hv.norm one_pos,s.large.eventually_ge_atTop 2]
    with n h₀ h₁ hN hl
  have hl₀ : 0 < s.L n := by linarith
  have h := response_overlap_price (U := U n) (V := V n) ho (hy n) (hω n) h₀.1 h₁.1 h₁.2
  have hCost : s.L n^(-(p+2)) * (1+‖v n‖) ≤ s.L n^(-p) := by
    simp only [Real.rpow_one,Pi.one_apply,mul_one] at hN
    calc
      _ ≤ s.L n^(-(p+2)) * (s.L n)^2 := mul_le_mul_of_nonneg_left
        (by nlinarith only [hN,hl]) (Real.rpow_nonneg hl₀.le _)
      _ = _ := by
        rw [← Real.rpow_natCast (s.L n) 2, ← Real.rpow_add hl₀]
        congr 1
        push_cast
        ring
  exact ⟨h.1.trans hCost,h.2.trans hCost⟩

theorem response_step_window (s : ResponseScale) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, 0 ≤ ((s.L n)^k)⁻¹ ∧ |((s.L n)^k)⁻¹| ≤ (s.L n)⁻¹ := by
  filter_upwards [s.large.eventually_ge_atTop 1] with n hl
  have hL := zero_lt_one.trans_le hl
  have ha := inv_nonneg.mpr (pow_nonneg hL.le k)
  exact ⟨ha,(abs_of_nonneg ha).trans_le ((inv_le_inv₀ (pow_pos hL k) hL).mpr
    (le_self_pow₀ hl (Nat.ne_of_gt hk)))⟩

/-- The comparison propagators in the three experiments. -/
def ResponseComparedSteps (E : Spectrum H) (s : ResponseScale) (k : ℕ)
    (U V W : ℕ → Unitary H H) : Prop :=
  ∃ A B C, ResponseAgreement E s U A ∧ ResponseAgreement E s V B ∧ ResponseAgreement E s W C ∧
    ∀ {v}, ScaleColumn E s 1 v →
      ResponseSteps s k (fun n => A n (v n)) (fun n => B n (v n)) (fun n => C n (v n)) ∧
      ResponseSteps s k (fun n => (A n).symm (v n))
        (fun n => (B n).symm (v n)) (fun n => (C n).symm (v n))

theorem ResponseComparedSteps.aligned (h : ResponseComparedSteps E s k U V W)
    (ho : ‖o‖ = 1) (hc : ScaleColumn E s 1 (fun _ => o)) (hy : ∀ n, ‖y n‖ = 1)
    (hv : ScaleColumn E s 1 v)
    (hA : ∀ᶠ n in atTop, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ u, U n u = z • A n u)
    (hB : ∀ᶠ n in atTop, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ u, V n u = z • B n u)
    (hC : ∀ᶠ n in atTop, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ u, W n u = z • C n u) :
    let z := fun (T : ℕ → Unitary H H) n => ⟪T n o,y n⟫_ℂ
    let F := fun T n => z T n • T n (v n)
    let G := fun T n => conj (z T n) • (T n).symm (v n)
    ResponseSteps s k (F A) (F B) (F C) ∧ ResponseSteps s k (G A) (G B) (G C) := by
  obtain ⟨P,Q,R,hP,hQ,hR,hDiff⟩ := h
  have hSize (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ‖v n‖ ≤ s.L n^ε := by
    simpa only [Pi.one_apply,mul_one] using hv.norm hε
  obtain ⟨hF,hG⟩ := response_steps_overlap (U := P) (V := Q) (W := R)
    ho hy hSize (hDiff hc).1 (hDiff hv).1 (hDiff hv).2
  have h₀ := (hP.phase hA).overlap ho hc hy hv
  have h₁ := (hQ.phase hB).overlap ho hc hy hv
  have h₂ := (hR.phase hC).overlap ho hc hy hv
  exact ⟨hF.of_rapid (fun p hp => (h₀ p hp).mono fun _ hn => hn.1)
    (fun p hp => (h₁ p hp).mono fun _ hn => hn.1)
    (fun p hp => (h₂ p hp).mono fun _ hn => hn.1),
    hG.of_rapid (fun p hp => (h₀ p hp).mono fun _ hn => hn.2)
      (fun p hp => (h₁ p hp).mono fun _ hn => hn.2)
      (fun p hp => (h₂ p hp).mono fun _ hn => hn.2)⟩

end QG.Scalar.Dynamics.Einstein
