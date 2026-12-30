import QG.Scalar.Scattering.Products.OrderedPower
import QG.Scalar.Scattering.Products.MarkComplex
import QG.Scalar.Scattering.Products.SingleOperator
import QG.Scalar.Scattering.Products.PoleVacuumSingle

/-! The first configuration power and the complexified shift on physical singles. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private single_coherent_pair from QG.Scalar.Scattering.Products.PoleVacuumSingle

/-- The one-particle vector associated to the real shift of an amplitude. -/
def orderedShift {H : Hilbert} (S : Sectors H) (g : Amp) : H.E :=
  orderedPower S 1 (shift g)

private theorem orderedPower_one_norm {H : Hilbert} (S : Sectors H) (u : realFrameSpace) :
    ‖orderedPower S 1 u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := orderedPower_inner S 1 u u
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar)

include hF in
theorem orderedPower_single (u : realFrameSpace) :
    orderedPower S 1 u = p.single (configuration u) := by
  apply S.ext
  intro n
  by_cases hn : n = 1
  · subst n
    have hOne : exponentialSector (configuration u) 1 = oneBody (configuration u) := by
      funext k a
      simp [exponentialSector, oneBody]
    refine ((orderedCount_wave_same S 1 _).trans (S.exponential (config_valid u) 1)).trans ?_
    rw [hOne]
    symm
    change (S.fock c.hbar).wave 1 (p.single (configuration u)) =ᵐ[volume] _
    rw [← hF]
    exact single_wave p (config_valid u)
  · refine (orderedCount_wave_other S hn _).trans ?_
    symm
    change (S.fock c.hbar).wave n (p.single (configuration u)) =ᵐ[volume] 0
    rw [← hF]
    exact single_wave_others p (config_valid u) n hn

include hF in
theorem orderedPower_single_pair (u : realFrameSpace) {g : Amp} (hg : Amplitude g) :
    ⟪orderedPower S 1 u, p.single g⟫_ℂ = pairAmp (configuration u) g := by
  have hCount := (single_range p (p.single g)).mpr ⟨g, hg, rfl⟩
  rw [hF] at hCount
  have hFix : orderedCount S 1 (p.single g) = p.single g := by
    simpa only [orderedCount, Nat.cast_one, Sectors.fock] using hCount
  rw [orderedPower, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, hFix]
  exact single_coherent_pair p S hF hg (config_valid u)

include hF in
theorem exists_orderedShift (j : MarkKind) :
    ∃ T : Op x.H, ‖T‖ ≤ 4 ∧
      (∀ g, Amplitude g → T (p.single g) = markComplex j (orderedShift S) g) ∧
      (∀ v, T (x.F.number.P {1} v) = T v) := by
  have hReal (g h : Amp) (hg : Amplitude g) (hh : Amplitude h) (a : ℝ) :
      orderedShift S (a • g + h) = a • orderedShift S g + orderedShift S h := by
    have hShift : shift (a • g + h) = a • shift g + shift h := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
        shift_add (amplitude_smul _ hg) hh, shift_smul a hg]
    simp only [orderedShift, hShift, orderedPower_single p S hF]
    have hConfig : configuration (a • shift g + shift h) =ᵐ[volume]
        (a : ℂ) • configuration (shift g) + configuration (shift h) :=
      (config_add _ _).trans ((config_smul a _).add EventuallyEq.rfl)
    have hg' := config_valid (shift g)
    have hh' := config_valid (shift h)
    rw [(single_eq_iff p (config_valid _) (amplitude_add (amplitude_smul _ hg') hh')).mpr hConfig,
      single_linear p hg' hh']
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have hBound (g : Amp) (hg : Amplitude g) : ‖orderedShift S g‖ ≤ 2 * normAmp g := by
    rw [orderedShift, orderedPower_one_norm]
    exact shift_bound hg
  refine exists_singleOperator p (markComplex j (orderedShift S))
    (fun f g hf hg a => markComplex_linear _ hReal j hf hg a) (by norm_num) ?_
  intro g hg
  have h := markComplex_sub_le (orderedShift S) (fun _ => (0 : x.H.E))
    (fun f hf => by simpa only [sub_zero] using hBound f hf) (by norm_num : (0 : ℝ) ≤ 2) j hg
  have hZero : markComplex j (fun _ => (0 : x.H.E)) g = 0 := by
    cases j <;> simp [markComplex, markComponent]
  simpa only [hZero, sub_zero, show (2 : ℝ) * 2 = 4 by norm_num] using h

end QG.Scalar.Scattering
