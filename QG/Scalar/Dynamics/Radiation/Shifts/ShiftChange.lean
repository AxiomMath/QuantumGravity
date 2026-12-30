import QG.Scalar.Dynamics.Radiation.Shifts.ShiftSuffix
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces

/-! Alternating a change of representation and an ordinary block. The
identity term keeps the original columns and fuses the neighboring ordinary
blocks. Only the full difference is extracted and lowered. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace ShiftRows

variable {c : Constants} {R : ShiftRows c}
    {X : Unitary completedHilbert completedHilbert}
    {U W : ℝ → ℝ → Unitary completedHilbert completedHilbert}

/-- One step of the induction. The price of the column used for the
difference may exceed the original one by a small power. Its norm is
controlled on the whole sum before the change. -/
private theorem change_pass (hX : R.Change X) (hW : R.Suffix W) (hU : ShiftBlock R U)
    (δ N : ℝ) (hδ : 0 < δ) (hN : 0 < N) :
    ∀ᶠ L : ℝ in atTop, ∀ {t A T : ℝ}, |t| ≤ 1 → 1+L*t^2 ≤ A → 1 ≤ T →
    ∀ (v z : completedHilbert.E) (B : ℝ), ‖v‖ ≤ B → ‖z‖ ≤ 2*B →
    ShiftCap c A v ∨ R.Retained A v →
    ShiftCap c ((L*T)^(δ/4)*A) z ∨ R.Clear ((L*T)^(δ/4)*A) z →
    ‖U L t v-z‖ ≤ (L*T)^(-(N+1))*B →
    ShiftApprox c (((L*T)^δ*A)^(5/3:ℝ)) ((L*T)^(-N)*B) (W L t (X (U L t v))) := by
  obtain ⟨K,hK,hX⟩ := hX
  have hN' : 0 < N+1 := by positivity
  filter_upwards [eventually_ge_atTop (11:ℝ),
    (tendsto_rpow_atTop (show 0 < δ/4 by positivity)).eventually_ge_atTop K,
    hW U hU δ (N+1) hδ hN', hW.finishes (δ/2) (N+1) (half_pos hδ) hN']
    with L hL hK' hKeep hNext t A T ht hA hT v z B hv hz hIn hZ herr
  let F := L*T
  let e := F^(-(N+1))
  let D := (F^δ*A)^(5/3:ℝ)
  have hl : 0 < L := by linarith
  have hLF : L ≤ F := le_mul_of_one_le_right hl.le hT
  have hF : 1 ≤ F := (by linarith : 1 ≤ L).trans hLF
  have hf := zero_lt_one.trans_le hF
  have hA₁ := (le_add_of_nonneg_right (show 0 ≤ L*t^2 by positivity)).trans hA
  have hA₀ := zero_le_one.trans hA₁
  have he : 0 ≤ e := Real.rpow_nonneg hf.le _
  have hQuarter : A ≤ F^(δ/4)*A :=
    le_mul_of_one_le_left hA₀ (Real.one_le_rpow hF (by positivity))
  have hHalf : A ≤ F^(δ/2)*A :=
    le_mul_of_one_le_left hA₀ (Real.one_le_rpow hF (half_pos hδ).le)
  have hFactor : K ≤ F^(δ/4) := hK'.trans (Real.rpow_le_rpow hl.le hLF (by positivity))
  have hPrice : K*(F^(δ/4)*A) ≤ F^(δ/2)*A := by
    calc
      _ ≤ F^(δ/4)*(F^(δ/4)*A) := mul_le_mul_of_nonneg_right hFactor (by positivity)
      _ = _ := by rw [← mul_assoc,← Real.rpow_add hf,show δ/4+δ/4 = δ/2 by ring]
  obtain ⟨p,q,hpq,hp,hq,hpN,hqN⟩ := hX (hA₁.trans hQuarter) z hZ
  have hKeep' : ShiftApprox c D (e*B) (W L t (U L t v)) :=
    (hKeep ht hA hT v hIn).mono le_rfl (mul_le_mul_of_nonneg_left hv he)
  have hApply (y : completedHilbert.E) (hy : ShiftCap c (F^(δ/2)*A) y ∨
      R.Retained (F^(δ/2)*A) y) (hyN : ‖y‖ ≤ 2*‖z‖) :
      ShiftApprox c D (e*(4*B)) (W L t y) := by
    have h := hNext ht (hA.trans hHalf) hT y hy
    rw [shift_double_cap hF] at h
    exact h.mono le_rfl (mul_le_mul_of_nonneg_left (by linarith) he)
  have hThree := hKeep'.add ((hApply p (Or.inl (hp.mono hPrice)) hpN).add
    (hApply q (Or.inr (hq.mono hPrice)) hqN))
  have hDiff : ‖W L t (X (U L t v)) - (W L t (U L t v)+(W L t p + W L t q))‖ ≤ 2*(e*B) := by
    rw [← map_add, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map, ← hpq,
      show X (U L t v) - (U L t v + (X z - z)) = X (U L t v-z) - (U L t v-z) by
        rw [map_sub]; abel]
    apply (norm_sub_le _ _).trans
    rw [X.norm_map, two_mul]
    exact add_le_add herr herr
  refine (hThree.move hDiff).mono le_rfl ?_
  have hB := (norm_nonneg v).trans hv
  calc
    _ = 11*(e*B) := by ring
    _ ≤ F*(e*B) := mul_le_mul_of_nonneg_right (hL.trans hLF) (by positivity)
    _ = _ := by
      dsimp only [e,F] at *
      rw [← mul_assoc, mul_comm (L*T), ← Real.rpow_add_one hf.ne', show -(N+1)+1 = -N by ring]

/-- The three possible price increases, their lowerings and all the
complementary projections enter the induction by their exact differences. -/
theorem Change.letter (hx : R.Change X) (h : ∀ U, ShiftBlock R U → R.Cross U) :
    R.Letter (fun _ _ => X) := by
  intro W hW U hU
  let V := fun L t => (U L t).trans (X.trans (W L t))
  have hOrd : ShiftExitCost (base c) V := by
    intro δ N hδ hN
    filter_upwards [change_pass hx hW hU δ N hδ hN,
      hU.1 (δ/4) (N+1) (by positivity) (by positivity)]
      with L hPass hOrd t A T ht hA hT v hv
    obtain ⟨z,hz,hzN,herr⟩ := hOrd ht hA hT v hv
    exact hPass ht hA hT v z ‖v‖ le_rfl (hzN.trans (by linarith [norm_nonneg v]))
      (Or.inl hv) (Or.inl hz) herr
  apply finishes_of_low hOrd
  intro δ N hδ hN
  filter_upwards [change_pass hx hW hU δ N hδ hN,
    (h U hU).split (δ/4) (N+1) (by positivity) (by positivity),eventually_ge_atTop (1:ℝ)]
    with L hPass hSplit hL t A T ht hA hT v hv
  obtain ⟨u,w,z,he,hu,hw,hwR,huC,_,hz,hzN,herr⟩ := hSplit ht hA hT v hv
  have hA₀ : 0 ≤ A := (show 0 ≤ 1+L*t^2 by positivity [zero_le_one.trans hL]).trans hA
  have hRaise : (L*T)^(δ/4)*A ≤ (L*T)^δ*A :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le hL hT) (by linarith)) hA₀
  exact ⟨u,w,he,hu,huC.mono hRaise,hPass ht hA hT w z ‖v‖ hw hzN (Or.inr hwR) (Or.inr hz) herr⟩

theorem Faces.letter (hx : R.Faces X) (h : ∀ U, ShiftBlock R U → R.Cross U) :
    R.Letter (fun _ _ => X) := hx.change.letter h

end ShiftRows

end QG.Scalar.Dynamics.Radiation
