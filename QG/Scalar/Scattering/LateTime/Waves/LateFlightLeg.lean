import QG.Scalar.Scattering.LateTime.Waves.LateFlightFree
import QG.Scalar.Scattering.LateTime.Waves.LateOpeningTest

/-! A one-particle grouped flight supplies a physical regular incident amplitude. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

theorem late_flight_leg {c : Constants} {x : Realized c} {S : Sectors x.H}
    (p : Packets x) (hF : x.F = S.fock c.hbar) {a b δ η D : ℝ} {v : ℝ → x.H.E}
    (h : LateTreeFlight 1 a b δ η (fun t => S.wave 1 (v t)) D) (ha : 0 < a) (hη : 0 ≤ η) :
    ∃ g : Amp, LateLeg g a D ∧ (∀ q, g q ≠ 0 → ‖q‖ ∈ Icc a b) ∧
      orderedCount S 1 (v 0) = p.single g := by
  obtain ⟨u, hu, hb, hDates⟩ := h.free c ha hη
  obtain ⟨e, _, hZero, hEq⟩ := hDates 0 (Or.inr le_rfl)
  have hWave : S.wave 1 (v 0) =ᵐ[volume] u := by
    simpa only [hZero le_rfl, forward, zero_mul, zero_div, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, Pi.zero_apply, add_zero] using hEq
  let g (q : Space3) (j : Component) := u (fun _ => q) (fun _ => j)
  let point := (MeasurableEquiv.funUnique (Fin 1) Space3).symm
  have hPoint : MeasurePreserving point volume volume :=
    (volume_preserving_funUnique (Fin 1) Space3).symm _
  have hValid : Amplitude g := by
    have hSector := S.valid 1 (v 0)
    refine ⟨fun j => ?_, ?_⟩
    · have hLp : MemLp (fun k => u k (fun _ => j)) 2 volume :=
        (memLp_congr_ae (hWave.mono fun _ h => congrFun h _)).mp (hSector.1 _)
      exact hLp.comp_measurePreserving hPoint
    · have hScreen : ∀ᵐ k ∂volume, ∀ i j,
          Screen (k j) fun d => u k (Function.update i j d) := by
        filter_upwards [hSector.2.2, hWave] with k hS hk
        rw [← hk]
        exact hS
      filter_upwards [hPoint.quasiMeasurePreserving.ae hScreen] with q hq
      have hUpdate (d : Component) : Function.update (fun _ : Fin 1 => sc) 0 d = fun _ => d := by
        funext j
        rw [Subsingleton.elim j 0, Function.update_self]
      have hPointApply : point q = fun _ : Fin 1 => q := rfl
      simpa only [g, hPointApply, hUpdate] using hq (fun _ => sc) 0
  have hSupport (q : Space3) (j : Component) (hne : g q j ≠ 0) : ‖q‖ ∈ Icc a b :=
    hb (fun _ => q) (fun _ => j) hne 0
  refine ⟨g, ⟨hValid, ?_⟩, ?_, ?_⟩
  · intro j
    refine ⟨fun q => hu.size (fun _ => q) (fun _ => j), ?_, ?_⟩
    · intro q r
      have hNorm : ‖((fun _ : Fin 1 => q) : Shell 1) - (fun _ => r)‖ ≤ ‖q-r‖ :=
        (pi_norm_le_iff_of_nonempty _).mpr fun _ => le_rfl
      exact (hu.lip (fun _ => q) (fun _ => r) (fun _ => j)).trans
        (mul_le_mul_of_nonneg_left hNorm h.nonneg)
    · intro q hq
      exact not_ne_iff.mp fun hne => hq.not_ge (hSupport q j hne).1
  · intro q hne
    by_contra hOut
    apply hne
    funext j
    exact not_ne_iff.mp fun hj => hOut (hSupport q j hj)
  · have hOneBody : oneBody g = u := by
      funext k i
      have hk : (fun _ : Fin 1 => k 0) = k := funext fun j => congrArg k (Subsingleton.elim _ _)
      have hi : (fun _ : Fin 1 => i 0) = i := funext fun j => congrArg i (Subsingleton.elim _ _)
      simp only [oneBody, g, hk, hi]
    apply wave_extensionality x.F
    intro m
    rw [hF]
    by_cases hm : m = 1
    · subst m
      have hSingle := single_wave p hValid
      rw [hF, hOneBody] at hSingle
      exact (orderedCount_wave_same S 1 (v 0)).trans (hWave.trans hSingle.symm)
    · have hSingle := single_wave_others p hValid m hm
      rw [hF] at hSingle
      exact (orderedCount_wave_other S hm (v 0)).trans hSingle.symm

end QG.Scalar.Scattering
