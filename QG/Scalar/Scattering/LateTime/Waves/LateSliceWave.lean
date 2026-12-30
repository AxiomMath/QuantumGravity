import QG.Scalar.Scattering.LateTime.Waves.LateSlice
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceOutput
import QG.Scalar.Scattering.SoftLimits.Packets.FastTrialCut

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

open private fastRadial_lab_phase fastRadial_lab_wave from QG.Scalar.Scattering.Radial.FastRadialFixed
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private ae_wave_append_dilate from QG.Scalar.Scattering.PhaseSpace.Spectator
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private forward_energy_add from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
open private symmetrize_pointwise_perm from QG.Scalar.Scattering.Radial.OccupationRadialValid

/-- The free trial sliced at the dilated Cartesian spectator momentum is
the timed physical slice multiplied by its spectator weight. -/
theorem late_slice_wave {c : Constants} {x : Realized c} (p : Packets x)
    {r n : ℕ} {u : Sector (r+n)} (hu : Ordered (cartesian c u))
    {a : ℝ} (ha : 0 < a) (t : ℝ) (j : Spins n) :
    ∀ᵐ z : Shell n ∂volume,
      spectator (r := r) x (x.F.free t (p.trial a u)) ((c.hbar⁻¹*a) • z) j =ᵐ[volume]
        lateSliceWeight c a t z • lateTimed c a t (lateSlice (symmetrize u) z j) := by
  have hCommute : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
    funext fun k => funext (symmetrize_rescalePacket a u k)
  have hInitial : x.F.wave (r+n) (p.trial a u) =ᵐ[volume]
      cartesian c (rescalePacket a (symmetrize u)) := by
    rw [← hCommute, fastTimed_cartesian_symmetrize]
    exact p.same (r+n) _ (ordered_rescale c a ha u hu)
  have hFree := fastRadial_lab_wave hInitial (t / c.hbar)
  rw [mul_comm c.hbar, div_mul_cancel₀ _ c.quantum.ne'] at hFree
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (mul_ne_zero (inv_ne_zero c.quantum.ne') ha.ne')
  filter_upwards [hScale.ae (ae_wave_append_dilate c (r := r) (n := n) hFree),
    ae_shell_leg_ne_zero n] with z hz hzLeg
  filter_upwards [hz, ae_shell_leg_ne_zero r] with q hq hqLeg
  have hMomentum : c.hbar • Fin.append (c.hbar⁻¹ • q) ((c.hbar⁻¹*a) • z) =
      Fin.append q (a • z) := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · simp only [Pi.smul_apply, Fin.append_left, smul_inv_smul₀ c.quantum.ne']
    · simp only [Pi.smul_apply, Fin.append_right, mul_smul, smul_inv_smul₀ c.quantum.ne']
  have hUndo : a⁻¹ • Fin.append q (a • z) = Fin.append (a⁻¹ • q) z := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · simp only [Pi.smul_apply, Fin.append_left]
    · simp only [Pi.smul_apply, Fin.append_right, inv_smul_smul₀ ha.ne']
  have hPhase (E : ℝ) : cis (-(t / c.hbar * E)) = forward c.hbar t E := by
    rw [← fastRadial_lab_phase c, mul_comm c.hbar, div_mul_cancel₀ _ c.quantum.ne']
  have hSplit : cis (-(t / c.hbar * (total (Fin.append q (a • z))).1)) =
      forward c.hbar t (total (a • z)).1 * cis (-(t / c.hbar * (total q).1)) := by
    rw [total_append, Prod.fst_add, hPhase, hPhase, forward_energy_add, mul_comm]
  have hJac : jac c (Fin.append q (a • z)) = jac c q * jac c (a • z) := by
    simp only [jac, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hJacQ : (jac c q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hqLeg).ne'
  have hJacZ : (jac c (a • z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (jac_pos_of_legs c (fun l => smul_ne_zero ha.ne' (hzLeg l))).ne'
  funext i
  simp only [spectator, invariant, hq, cartesian, hMomentum, labTimedSector, lateSliceWeight,
    lateTimed, lateSlice, rescalePacket, Pi.smul_apply, smul_eq_mul, hSplit, hJac, hUndo, pow_add,
    Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hJacQ, hJacZ]

/-- A fixed spectator slice of a Bose-symmetrized packet is already
symmetric in the remaining momenta and spins. -/
theorem late_slice_symmetrize {r n : ℕ} (u : Sector (r+n)) (z : Shell n) (j : Spins n) :
    symmetrize (lateSlice (symmetrize u) z j) = lateSlice (symmetrize u) z j := by
  let v := lateSlice (symmetrize u) z j
  have hPerm (q : Shell r) (i : Spins r) (σ : Equiv.Perm (Fin r)) :
      v (q ∘ σ) (i ∘ σ) = v q i := by
    let e : Fin r ⊕ Fin n ≃ Fin (r+n) := finSumFinEquiv
    let τ := e.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin n)))
    have hAppend {α : Type} (w : Fin r → α) (k : Fin n → α) :
        Fin.append w k ∘ τ = Fin.append (w ∘ σ) k := by
      funext l
      obtain ⟨l, rfl⟩ := e.surjective l
      cases l <;> simp [τ, e, Equiv.permCongr_apply]
    change symmetrize u (Fin.append (q ∘ σ) z) (Fin.append (i ∘ σ) j) =
      symmetrize u (Fin.append q z) (Fin.append i j)
    rw [← hAppend, ← hAppend]
    exact symmetrize_pointwise_perm u τ (Fin.append q z) (Fin.append i j)
  change symmetrize v = v
  funext q i
  simp only [symmetrize, hPerm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero r)

end QG.Scalar.Scattering
