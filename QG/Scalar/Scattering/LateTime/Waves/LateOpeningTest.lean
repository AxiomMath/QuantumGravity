import QG.Scalar.Scattering.LateTime.Waves.LateShearJet
import QG.Scalar.Scattering.LateTime.Waves.LateShearEntry
import QG.Scalar.Scattering.LateTime.Waves.LateOpeningRegular
import QG.Scalar.Scattering.LateTime.Waves.LateKernelTest

/-! A time-uniform estimate for the two-particle opening of a physical
marked field. The loss at the lower edge of the input annulus is
independent of the date and the input's Lipschitz constant. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

/-- Regularity of a single physical leg before residue normalization. -/
structure LateLeg (g : Amp) (δ D : ℝ) : Prop where
  valid : Amplitude g
  regular : ∀ d, (∀ k, ‖g k d‖ ≤ D) ∧
    (∀ k l, ‖g k d - g l d‖ ≤ D*‖k-l‖) ∧ (∀ k, ‖k‖ < δ → g k d = 0)

private theorem late_opening_window {t ε L : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (ht : 1 ≤ |t| * ε^24) (hL : 0 ≤ L)
    {F : Space3 × Space3 → ℂ}
    (hF : (∀ p, ‖F p‖ ≤ L) ∧ (∀ p q, ‖F p - F q‖ ≤ L*‖p-q‖) ∧
      (∀ p, 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ → F p = 0)) :
    LateKernelWindow F (ε^4) (1/(|t| * ε^8)) L := by
  have hLip : LipschitzWith ⟨L,hL⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, dist_eq_norm]
    exact hF.2.1 p q
  refine ⟨hLip.continuous.measurable,hF.1,hF.2.2,?_⟩
  intro x y u hu
  have hε' := hε.1
  have ht' : 0 < |t| := pos_of_mul_pos_left (zero_lt_one.trans_le ht) (pow_nonneg hε'.le _)
  have hsmall : 1/(|t| * ε^8) ≤ ε^4 := by
    apply (div_le_iff₀ (by positivity : 0 < |t| * ε^8)).mpr
    exact ht.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hε'.le hε.2 (by decide : 12 ≤ 24)) ht'.le).trans_eq (by ring))
  refine (hF.2.1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  simpa [Prod.norm_def, max_eq_right (norm_nonneg u)] using hu.trans hsmall

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {T : Op x.H}

/-- At either date, the freely modulated two-body sector paired against
arbitrary unit axes gains a power of the time scale. -/
theorem late_opening_test (p : Packets x) {A : Shear c} (hT : OrderedVertex S A T)
    (hF : x.F = S.fock c.hbar) (hfirst : 300 ≤ A.cut.first) :
    ∃ C ≥ (0 : ℝ), ∀ {δ D ε t : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| * ε^24 →
      ∀ (j : MarkKind) {g : Amp}, LateLeg g δ D →
      ∀ u v : realFrameSpace, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ‖sectorInner (addSlot (oneBody (configuration u)) (oneBody (configuration v)))
          (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ •
            S.wave 2 (T (markComplex j (orderedShift S) g)) k)‖ ≤ C/δ^15*D*ε := by
  obtain ⟨B,hB,hK⟩ := late_shear_entry_of_jet c A.cut hfirst (late_shear_jet c)
  obtain ⟨C,hC,hTest⟩ := late_configuration_test
  let N : ℝ := 8 * (Fintype.card Component : ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨C*N*B,by positivity,?_⟩
  intro δ D ε t hδ hD hε ht j g hg u v hu hv
  have hb := div_nonneg hB (pow_nonneg hδ.1.le 15)
  have hL : 0 ≤ N*(B/δ^15)*D := by positivity
  refine (hTest c hε ht hL (S.valid 2 (T (markComplex j (orderedShift S) g))).1
    (fun i => ⟨_,late_opening_rep p hT hF j hg.valid i,
      late_opening_window hε ht hL
        (late_opening_regular c A.cut hb hD (hK δ hδ) j g hg.regular i)⟩) u v hu hv).trans_eq ?_
  ring

end QG.Scalar.Scattering
