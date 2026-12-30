import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryPower
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! Exact transport and graph prices on unprojected finite products. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Scattering

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

theorem RetainedShiftPowerBound.trans {s m M N : ℝ} {U V : Unitary x.H x.H}
    (hU : RetainedShiftPowerBound s m U M) (hV : RetainedShiftPowerBound s m V N)
    (hN : 0 ≤ N) : RetainedShiftPowerBound s m (U.trans V) (N*M) := by
  intro v y hy
  obtain ⟨u,hu,huN⟩ := hU v y hy
  obtain ⟨z,hz,hzN⟩ := hV (U v) u hu
  exact ⟨z,hz, (hzN.trans (mul_le_mul_of_nonneg_left huN hN)).trans_eq (mul_assoc _ _ _).symm⟩

/-- The free Fock phase preserves both truth values and every shifted
power graph exactly, for any signed time. -/
theorem sharp_retained_free (t B s m : ℝ) :
    let U := QG.Oscillator.waitUnitary c.hbar x.F.energy t
    RetainedTTTransport B U ∧ RetainedShiftPowerBound s m U 1 := by
  intro U
  constructor
  · intro I _ _ p v hv n
    filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v, hv n] with k hfree hIn
    intro σ hσ
    apply hIn σ
    intro hZero
    apply hσ
    change x.F.wave n (x.F.energy.bounded (forward c.hbar t) v) k σ = 0
    rw [hfree]
    simp [hZero]
  · intro v y hy
    refine ⟨U y, (impulseShiftedEnergy_graph _ _ _ _ _).mpr ?_, by rw [U.norm_map, one_mul]⟩
    exact boundedPreserves ((powerMeas m).comp (by fun_prop)) (forwardBB c.hbar t)
      ((impulseShiftedEnergy_graph _ _ _ _ _).mp hy)

/-- Compose arbitrary signed factors and their graph prices on the original
carrier. The common exterior threshold is tested once at the final readout. -/
theorem sharp_retained_unitary_word {B s m : ℝ} (factors : List (Unitary x.H x.H × ℝ))
    (h : ∀ f ∈ factors, 0 ≤ f.2 ∧ RetainedTTTransport B f.1 ∧ RetainedShiftPowerBound s m f.1 f.2) :
    let U := factors.foldr (fun f V => f.1.trans V) (LinearIsometryEquiv.refl ℂ x.H.E)
    let M := (factors.map Prod.snd).prod
    0 ≤ M ∧ RetainedTTTransport B U ∧ RetainedShiftPowerBound s m U M := by
  induction factors with
  | nil =>
    exact ⟨zero_le_one, fun _ _ _ _ _ hv => hv, fun _ y hy => ⟨y,hy,by simp⟩⟩
  | cons f fs ih =>
    obtain ⟨hF,hT,hP⟩ := h f (List.mem_cons_self ..)
    obtain ⟨hM,hTs,hPs⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    exact ⟨mul_nonneg hF hM, hT.trans hTs, by simpa only [List.foldr_cons, List.map_cons, List.prod_cons, mul_comm] using hP.trans hPs hM⟩

/-- One retained projection at the exit of a chronological finite product.
All factors act on the full carrier between the entrance and the exit. -/
theorem sharp_shift_retained_unitary_word (S : Sectors x.H) (C : ℝ)
    (hF : x.F = S.fock c.hbar) (hC : 1 ≤ C) {q : ℝ} (hq : 0 ≤ q) (B : ℝ) :
    ∃ R₁ ≥ Real.exp 1, ∃ K ≥ (1 : ℝ), ∀ Rmin ≥ R₁,
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop))
        (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)
        (factors : List (Unitary x.H x.H × ℝ)) {s : ℝ}, 0 ≤ s →
        (∀ f ∈ factors, 0 ≤ f.2 ∧ RetainedTTTransport B f.1 ∧
          RetainedShiftPowerBound s (3/5*q) f.1 f.2) → ∀ v : x.H.E,
        let col := responseRetainedVector S C Rmin patch top order
        let w := fun i : ResponseRetainedRow => (r i.2.1+s)^q
        Summable (fun i => (w i)^2 * ‖col v i‖^2) →
          let z := ∑' i, col v i
          let U := factors.foldr (fun f V => f.1.trans V) (LinearIsometryEquiv.refl ℂ x.H.E)
          let M := (factors.map Prod.snd).prod
          let g := fun i => (w i)^2 * ‖col (U z) i‖^2
          Summable g ∧ (∑' i, g i) ≤ K*(1+M^2) * ∑' i, (w i)^2 * ‖col v i‖^2 := by
  obtain ⟨R₁,hR₁,K,hK,hRet⟩ := sharp_shift_retained_unitary_of_shifted_power S C hF hC hq B
  refine ⟨R₁,hR₁,K,hK,?_⟩
  intro Rmin hRmin patch top order factors s hs hFactors v col w hPrice z U M g
  obtain ⟨hM,hTT,hPower⟩ := sharp_retained_unitary_word factors hFactors
  exact hRet Rmin hRmin patch top order U hTT hs hM hPower v hPrice

end QG.Scalar.Dynamics.Radiation
