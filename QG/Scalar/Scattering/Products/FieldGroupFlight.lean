import QG.Scalar.Scattering.Products.FieldMarkPhase
import QG.Scalar.Scattering.Products.FieldPhaseSum
import QG.Scalar.Scattering.Products.OrderedProductMotion
import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Radial.RadialSingleWaves

/-! All legs descended from a single label share one clock, even
when the corresponding Fock vector occupies several number sectors. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private orderedCount_wave orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest
open private low_phase nullPhase from QG.Scalar.Scattering.Radial.RadialSingleWaves
open private config_total from QG.Boson.Removal.Extension

variable {c : Constants} {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
  {n : ℕ}

def fieldFlight (x : Realized c) (t : ℝ) : Op x.H :=
  x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖)

theorem fieldFlight_wave (x : Realized c) (n : ℕ) (v : x.H.E) (t : ℝ) :
    ∀ᵐ k ∂volume, x.F.wave n (fieldFlight x t v) k =
      forward c.hbar t ‖(freeTotal c.hbar k).2‖ • x.F.wave n v k :=
  fock_charge_bounded_wave x.F
    (bb_comp (g := fun P : Four => ‖P.2‖) (forwardBB c.hbar t) measurable_snd.norm) v n

include hF in
theorem fieldFlight_count (n : ℕ) (v : x.H.E) (t : ℝ) :
    orderedCount S n (fieldFlight x t v) = fieldFlight x t (orderedCount S n v) := by
  have hw (m : ℕ) (u : x.H.E) :
      ∀ᵐ k ∂volume, S.wave m (fieldFlight x t u) k =
        forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave m u k := by
    have h := fieldFlight_wave x m u t
    rw [hF] at h
    exact h
  apply S.ext
  intro m
  filter_upwards [orderedCount_wave S n m (fieldFlight x t v), orderedCount_wave S n m v,
    hw m v, hw m (orderedCount S n v)] with k hk hl ha hb
  rw [hk, hb, ha, hl]
  split <;> simp

include hF in
theorem fieldFlight_low (t : ℝ) {v : x.H.E} (hv : v ∈ orderedLow S n) :
    fieldFlight x t v ∈ orderedLow S n := by
  intro k hk
  rw [fieldFlight_count S hF, hv k hk, map_zero]

include hF in
theorem fieldFlight_single (p : Packets x) (t : ℝ) {g : Amp} (hg : Amplitude g) :
    fieldFlight x t (p.single g) = p.single (freeFlight t g) := by
  have h := ordered_free_product p S hF (g := fun _ : Fin 1 => g) (fun _ => hg) t
  rw [show productLabel (fun _ : Fin 1 => g) = oneBody g from by
    funext k i; simp [productLabel, oneBody],
    show productLabel (fun _ : Fin 1 => freeFlight t g) = oneBody (freeFlight t g) from by
    funext k i; simp [productLabel, oneBody]] at h
  exact (low_phase (single_count p hg) t).symm.trans h

include hF in
theorem field_count_wave (n : ℕ) {v : x.H.E} :
    orderedCount S n v = 0 ↔ x.F.wave n v =ᵐ[volume] 0 := by
  rw [hF]
  change orderedCount S n v = 0 ↔ S.wave n v =ᵐ[volume] 0
  constructor
  · intro he
    refine (orderedCount_wave_same S n v).symm.trans ?_
    rw [he]
    exact Fields.wave_zero S n
  · intro he
    apply S.ext
    intro m
    refine EventuallyEq.trans ?_ (Fields.wave_zero S m).symm
    by_cases hm : m = n
    · subst m
      exact (orderedCount_wave_same S n v).trans he
    · filter_upwards [orderedCount_wave S n m v] with k hk
      exact hk.trans (ite_eq_right hm)

include hF in
theorem field_count_iff {v : x.H.E} : v ∈ orderedLow S n ↔ finiteCount x n v := by
  rw [finiteCount_iff]
  exact forall_congr' fun k => forall_congr' fun _ => field_count_wave S hF k

theorem field_count_test {H : Hilbert} (S : Sectors H) (n : ℕ) (v : H.E)
    (u : realFrameSpace) :
    ⟪S.expVec (configuration u), orderedCount S n v⟫_ℂ = ⟪orderedPower S n u, v⟫_ℂ := by
  rw [← orderedCount_adjoint S n, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem field_vacuum_zero {H : Hilbert} (S : Sectors H) {v : H.E} :
    orderedCount S 0 v = 0 ↔ ⟪S.vac,v⟫_ℂ = 0 := by
  constructor
  · intro h
    rw [← orderedPower_zero S 0, ← field_count_test, h, inner_zero_right]
  · intro h
    apply eqByTotal (config_total S)
    intro u
    rw [field_count_test, orderedPower_zero, h, inner_zero_right]

end QG.Scalar.Scattering
