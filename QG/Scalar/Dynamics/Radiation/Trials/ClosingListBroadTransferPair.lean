import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTraceVacuum

/-! Two transfers from one entrance frame give nearby outgoing columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- A common transfer and entrance frame give bounded-energy columns in
both outgoing frames with a controlled laboratory distance. -/
theorem broad_transfer_pair {c : Constants} {L : ℕ → ℝ} {x y a : ℕ → Amp}
    {U : ℕ → Unitary completedHilbert completedHilbert}
    (hL : Tendsto L atTop atTop) (hx : ∀ n, Amplitude (x n)) (hy : ∀ n, Amplitude (y n))
    (h₁ : BroadTransfer (base c) completedSectors L a (broadFrameLabel c L x) U)
    (h₂ : BroadTransfer (base c) completedSectors L a (broadFrameLabel c L y) U) :
    ∀ᶠ n in atTop, ∃ v w : completedHilbert.E,
      boundedEnergy (base c) (L n^(1/2:ℝ)) v ∧ boundedEnergy (base c) (L n^(1/2:ℝ)) w ∧
      ‖v‖ ≤ 2 ∧ 3/4 ≤ ‖w‖ ∧
      ‖completedSectors.scaling (L n) (completedSectors.displacement (L n • x n) v) -
        completedSectors.scaling (L n) (completedSectors.displacement (L n • y n) w)‖ ≤ 1/2 := by
  let V (n : ℕ) : Unitary completedHilbert completedHilbert :=
    ((pulseLabFrame (base c) completedSectors (L n) 0).symm.trans
      (pulseLabFrame (base c) completedSectors (L n) (a n))).trans (U n)
  have hVacuum {g : ℕ → Amp} (h : BroadTransfer (base c) completedSectors L a g U) :
      BroadTransfer (base c) completedSectors L 0 g V := by
    obtain ⟨W, hW⟩ := h
    refine ⟨W, hW.congr ?_ (Eventually.of_forall fun _ _ => rfl)⟩
    exact Eventually.of_forall fun n v => by
      let F₀ := pulseLabFrame (base c) completedSectors (L n) 0
      let Fₐ := pulseLabFrame (base c) completedSectors (L n) (a n)
      let G := pulseLabFrame (base c) completedSectors (L n) (g n)
      change G.symm (U n (Fₐ v)) = G.symm (U n (Fₐ (F₀.symm (F₀ v))))
      rw [F₀.symm_apply_apply]
  filter_upwards [broad_trace_vacuum hL hx (hVacuum h₁), broad_trace_vacuum hL hy (hVacuum h₂)]
    with n hX hY
  obtain ⟨v, hvEnergy, _, hvUpper, hvNear⟩ := hX
  obtain ⟨w, hwEnergy, hwLower, _, hwNear⟩ := hY
  refine ⟨v, w, hvEnergy, hwEnergy, hvUpper, hwLower, ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V n completedSectors.vac) _).trans ?_
  rw [norm_sub_rev _ (V n completedSectors.vac)]
  exact (add_le_add hvNear hwNear).trans (by norm_num)

end QG.Scalar.Dynamics.Radiation
