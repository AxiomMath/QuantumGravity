import QG.Scalar.Scattering.LateTime.Waves.LateFlightTime
import QG.Scalar.Scattering.LateTime.Groups.LateGroupLeading
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Scattering.Gram

/-! Use the qualitative group action only at a fixed input scale. The
pure count-n term of the chronological expansion is independent of the
date after free inversion. One comparison at an arbitrarily late date
therefore identifies this term at every allowed date of either sign. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

theorem FieldGroupAction.late_flight_leading {c : Constants} {x : Realized c}
    {S : Sectors x.H} {n : ℕ} {Z : Unitary x.H x.H}
    (h : FieldGroupAction (x := x) S n true Z) (p : Packets x) (hF : x.F = S.fock c.hbar)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {a b δ η D ε : ℝ}, 0 < a → 0 < η → ε ∈ Ioc (0 : ℝ) 1 →
      ∀ (r : ℕ) (v : Fin n → x.H.E) (g : Fin n → Amp),
      (∀ i, v i ∈ orderedLow S r) → (∀ i, orderedCount S 0 (v i) = 0) →
      (∀ i, Amplitude (g i)) → (∀ i, ‖p.single (g i)‖ ≤ K) →
      (∀ i, ‖orderedCount S 1 (Z (v i)) - p.single (g i)‖ ≤ ε) →
      ∀ (y : ℝ → x.H.E), LateTreeFlight n a b δ η (fun t => S.wave n (y t)) D →
      (∀ s, ‖Z (fieldNormalized (x := x) S r v s) - y s‖ ≤ ε) →
      ∀ t, 1 ≤ |t| * η^6 →
        ‖x.F.free (-t) (orderedCount S n (y t)) - p.inject n (invariant c (productLabel g))‖ ≤
          C*(D*η+ε) := by
  obtain ⟨A,hA,hQual⟩ := h.late_leading p hF hK
  obtain ⟨B,hB,hChange⟩ := late_flight_time hF n n le_rfl
  refine ⟨B+(1+A), by positivity, ?_⟩
  intro a b δ η D ε ha hη hε r v g hv h₀ hg hgK hOne y hy hClose t ht
  have hEventually : ∀ᶠ s : ℝ in atTop,
      ‖orderedCount S n (Z (fieldNormalized (x := x) S r v s)) -
        x.F.free s (p.inject n (invariant c (productLabel g)))‖ ≤ A * ε :=
    hQual r v g ε hε.1 hv h₀ hg hgK hOne hε.2
  obtain ⟨s,hs,hLarge⟩ := (hEventually.and (eventually_ge_atTop (1/η^6))).exists
  have hs' : 1 ≤ |s| * η^6 := (div_le_iff₀ (by positivity : 0 < η^6)).mp
    (hLarge.trans (le_abs_self _))
  let u := p.inject n (invariant c (productLabel g))
  let w := Z (fieldNormalized (x := x) S r v s)
  have hproj : ‖orderedCount S n (y s) - orderedCount S n w‖ ≤ ε := by
    rw [norm_sub_rev,← map_sub]
    exact ((fromSpectral (S.fock c.hbar).number).toEvents.contract
      (measurableSet_singleton _) _).trans (hClose s)
  have hmain : ‖x.F.free (-s) (orderedCount S n (y s)) - u‖ ≤ ε + A*ε := by
    rw [← free_norm (x := x) s, map_sub,delay_free_cancel]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (orderedCount S n w) _).trans
      (add_le_add hproj hs)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x.F.free (-s) (orderedCount S n (y s))) _).trans
    ((add_le_add (hChange hy ha hη.le t s ht hs').1 hmain).trans ?_)
  rw [mul_assoc B, ← one_add_mul, mul_add (B+(1+A))]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mul_nonneg hy.nonneg hη.le))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hε.1.le)

end QG.Scalar.Scattering
