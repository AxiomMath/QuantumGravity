import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBlock
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftExit

/-! The final synthesis and the low-dyad branch of the shifted induction.
At a fixed cap one may leave a genuinely ordinary summand for a separate pass. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A B e f : ℝ} {v w : completedHilbert.E}

/-- Approximation in Hilbert norm by a vector on the exact physical energy cap. -/
def ShiftApprox (c : Constants) (A e : ℝ) (v : completedHilbert.E) : Prop :=
  ∃ y, ShiftCap c A y ∧ ‖v-y‖ ≤ e

theorem ShiftApprox.mono (h : ShiftApprox c A e v) (hAB : A ≤ B) (hef : e ≤ f) :
    ShiftApprox c B f v := by
  obtain ⟨y,hy,herr⟩ := h
  exact ⟨y,hy.mono hAB,herr.trans hef⟩

theorem ShiftApprox.add (h : ShiftApprox c A e v) (g : ShiftApprox c A f w) :
    ShiftApprox c A (e+f) (v+w) := by
  obtain ⟨y,hy,herr⟩ := h
  obtain ⟨z,hz,herr'⟩ := g
  refine ⟨y+z,?_,?_⟩
  · change ((base c).F.energy.P (Iic A) : Op completedHilbert) (y+z) = _
    erw [map_add]
    exact congrArg₂ (· + ·) hy hz
  · rw [show v+w-(y+z) = v-y+(w-z) by abel]
    exact (norm_add_le _ _).trans (add_le_add herr herr')

theorem ShiftApprox.move (h : ShiftApprox c A e v) (hw : ‖w-v‖ ≤ f) :
    ShiftApprox c A (f+e) w := by
  obtain ⟨y,hy,herr⟩ := h
  exact ⟨y,hy,(norm_sub_le_norm_sub_add_norm_sub w v y).trans (add_le_add hw herr)⟩

theorem shift_error_budget {F N : ℝ} (hF : 1 ≤ F) {k : ℝ} (hk : k ≤ F) :
    k * (F^(-(N+1))*‖v‖) ≤ F^(-N)*‖v‖ := by
  have hf := zero_lt_one.trans_le hF
  calc
    _ ≤ F*(F^(-(N+1))*‖v‖) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by
      rw [← mul_assoc,mul_comm F,← Real.rpow_add_one hf.ne', show -(N+1)+1 = -N by ring]

theorem shift_double_cap {F δ : ℝ} (hF : 1 ≤ F) :
    F^(δ/2)*(F^(δ/2)*A) = F^δ*A := by
  rw [← mul_assoc,← Real.rpow_add (zero_lt_one.trans_le hF),add_halves]

namespace ShiftRows

variable {R : ShiftRows c} {U V W : ℝ → ℝ → Unitary completedHilbert completedHilbert}

/-- The ordinary and retained columns have the same terminal cap. -/
def Finishes (R : ShiftRows c) (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ δ N : ℝ, 0 < δ → 0 < N → ∀ᶠ L : ℝ in atTop, ∀ {t A T : ℝ},
    |t| ≤ 1 → 1+L*t^2 ≤ A → 1 ≤ T → ∀ v, ShiftCap c A v ∨ R.Retained A v →
    ShiftApprox c (((L*T)^δ*A)^(5/3:ℝ)) ((L*T)^(-N)*‖v‖) (U L t v)

/-- A small dyad goes back through the ordinary estimate on this same word. -/
theorem finishes_of_low (hOrd : ShiftExitCost (base c) U)
    (hHigh : ∀ δ N : ℝ, 0 < δ → 0 < N → ∀ᶠ L : ℝ in atTop, ∀ {t A T : ℝ},
      |t| ≤ 1 → 1+L*t^2 ≤ A → 1 ≤ T → ∀ v, R.Retained A v →
      ∃ u w, v = u+w ∧ ‖u‖ ≤ ‖v‖ ∧ ShiftCap c ((L*T)^δ*A) u ∧
        ShiftApprox c (((L*T)^δ*A)^(5/3:ℝ)) ((L*T)^(-N)*‖v‖) (U L t w)) :
    R.Finishes U := by
  intro δ N hδ hN
  have hN' : 0 < N+1 := by positivity
  filter_upwards [hOrd δ N hδ hN,hOrd (δ/2) (N+1) (half_pos hδ) hN',
    hHigh (δ/2) (N+1) (half_pos hδ) hN',eventually_ge_atTop (2:ℝ)]
    with L hDirect hLow hHigh hL t A T ht hA hT v hv
  rcases hv with hv | hv
  · exact hDirect ht hA hT v hv
  have hl : 0 ≤ L := by linarith
  have hF₂ := hL.trans (le_mul_of_one_le_right hl hT)
  have hF : 1 ≤ L*T := by linarith
  have hA₀ : 0 ≤ A := (show 0 ≤ 1+L*t^2 by positivity).trans hA
  have hRaise := le_mul_of_one_le_left hA₀ (Real.one_le_rpow hF (half_pos hδ).le)
  obtain ⟨u,w,hv,huN,hu,hw⟩ := hHigh ht hA hT v hv
  have hLow' : ShiftApprox c (((L*T)^δ*A)^(5/3:ℝ)) ((L*T)^(-(N+1))*‖u‖) (U L t u) := by
    have h := hLow ht (hA.trans hRaise) hT u hu
    rw [shift_double_cap hF] at h
    exact h
  have hW := hw.mono (Real.rpow_le_rpow (by positivity)
    (show (L*T)^(δ/2)*A ≤ (L*T)^δ*A from mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hF (by linarith)) hA₀)
    (by norm_num : (0:ℝ) ≤ 5/3)) le_rfl
  rw [show U L t v = U L t u+U L t w by rw [hv,map_add]]
  apply (hLow'.add hW).mono le_rfl
  have hNorm := mul_le_mul_of_nonneg_left huN (Real.rpow_nonneg (zero_le_one.trans hF) (-(N+1)))
  exact (add_le_add hNorm le_rfl).trans ((two_mul _).ge.trans (shift_error_budget hF hF₂))

/-- A suffix includes every possible ordinary block immediately before it.
This permits keeping the identity term of an exceptional change intact. -/
def Suffix (R : ShiftRows c) (W : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ U, ShiftBlock R U → R.Finishes (fun L t => (U L t).trans (W L t))

theorem Suffix.finishes (h : R.Suffix W) : R.Finishes W := by
  have hF := h _ (ShiftBlock.refl R)
  rwa [shift_refl_trans W] at hF

theorem Suffix.empty (h : ∀ U, ShiftBlock R U → R.Cross U) :
    R.Suffix (fun _ _ => LinearIsometryEquiv.refl ℂ completedHilbert.E) := by
  intro U hU
  rw [shift_trans_refl U]
  apply finishes_of_low hU.1.exit
  intro δ N hδ hN
  filter_upwards [(h U hU).split δ N hδ hN] with L ht t A T hp hA hT v hv
  obtain ⟨u,w,z,he,hu,_,_,hc,hz,_,_,hErr⟩ := ht hp hA hT v hv
  exact ⟨u,w,he,hu,hc,z,hz,hErr⟩

/-- A letter is used under all already-priced suffixes. -/
def Letter (R : ShiftRows c) (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ W, R.Suffix W → R.Suffix (fun L t => (U L t).trans (W L t))

theorem Letter.trans (h : R.Letter U) (g : R.Letter V) :
    R.Letter (fun L t => (U L t).trans (V L t)) :=
  by
    intro W hW
    rw [shift_trans_assoc U V W]
    exact h _ (g W hW)

theorem Letter.block (h : ShiftBlock R U) : R.Letter U := by
  intro W hW V hV
  rw [← shift_trans_assoc V U W]
  exact hW _ (hV.trans h)

theorem Letter.exit (h : R.Letter U) (hg : ∀ W, ShiftBlock R W → R.Cross W) :
    ShiftExitCost (base c) U := by
  have hh := (h _ (Suffix.empty hg)).finishes
  intro δ N hδ hN
  filter_upwards [hh δ N hδ hN] with L he t A T ht hA hT v hv
  exact he ht hA hT v (Or.inl hv)

end ShiftRows

end QG.Scalar.Dynamics.Radiation
