import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkHard
import QG.Scalar.Scattering.SoftLimits.Packets.SoftStationary

/-! The mixed two-to-three mark test left at one registered pair of ends. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel Canonical Scattering Scattering.RadialRegistration

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} (M : Ends z)

/-- Both dates and the full ordered hard output ball. -/
def HardReadings : Prop :=
  ∀ U V : Set (Shell 2), Hard U V → ∀ F, SmoothPackets c F U →
    ∀ a t, fastDates a t → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ F,
    ∀ d ∈ [none, some (t n)], ∀ v, supported V v → normSector (cartesian c v) ≤ 1 →
      ∀ i j, hardError M i j u v (a n) d < ε * (a n)^2

/-- At fixed marks the single mixed correction is tested along
arbitrary sequences in the actual incident and output sets. -/
def MixedMarkLimit : Prop :=
  ∀ U V : Set (Shell 2), Hard U V → ∀ F, SmoothPackets c F U →
    ∀ r R : ℝ, 0 < r → r < R → ∀ a t, fastDates a t →
    ∀ (u : ℕ → Sector 2) (v : ℕ → Sector 3), (∀ n, u n ∈ F) →
      (∀ n, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} (v n)) →
      (∀ n, ∀ᵐ k ∂volume, ∀ j, j 2 = sc → v n k j = 0) →
      (∀ n, normSector (cartesian c (v n)) ≤ 1) →
      ∀ i j, Tendsto (fun n =>
        (tested M i j (rescalePacket (a n) (u n)) (softPacket (a n) (v n)) (some (t n)) -
          tested M none none (rescalePacket (a n) (u n)) (softPacket (a n) (v n)) (some (t n))) /
            (a n : ℂ)^3) atTop (𝓝 0)

/-- Uniformity in the output, both marks, and the physical unmarked
formation are supplied here before passing to the stationary limit. -/
theorem dated_of_mixed {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) {W : RadialDelay.Windows} {start : ℝ}
    (h : Calibrated p (adjusted A D.adjustment) f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (P : RadialProduct.Data p (adjusted A D.adjustment) f) (hp : LowerClockPrescription P.low)
    (gain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (hard : HardReadings M) (mixed : MixedMarkLimit M) : SoftDatedColumns M := by
  intro U V hUV F hF r R hr hR a t ht ε hε
  let G := {v : Sector 3 | supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v ∧
    (∀ᵐ k ∂volume, ∀ j, j 2 = sc → v k j = 0) ∧ normSector (cartesian c v) ≤ 1}
  have pos : ∀ᶠ n in atTop, 0 < a n := ht.1.eventually self_mem_nhdsWithin
  have mark := softMark_uniform M F G (fun n => rescalePacket (a n)) (fun n => softPacket (a n))
    t pos (fun u v hu hv => mixed U V hUV F hF r R hr hR a t ht u v hu
      (fun n => (hv n).1) (fun n => (hv n).2.1) (fun n => (hv n).2.2)) (half_pos hε)
  filter_upwards [pos, hard U V hUV F hF a t ht ε hε, mark,
    h.soft_formed D he P hp gain M hUV hF hr hR ht (half_pos hε)]
    with n ha hh hm hs u hu
  refine ⟨hh u hu _ (by simp), ?_⟩
  intro v hv hz hn i j
  have bound := hm u hu v ⟨hv, hz, hn⟩ i j
  let value := fun i j => transition M i j (rescalePacket (a n) u) (softPacket (a n) v) (some (t n))
  have err : ‖value i j / ((a n ^ 3 : ℝ) : ℂ) - value none none / ((a n ^ 3 : ℝ) : ℂ)‖ < ε/2 := by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (pow_pos ha 3).le]
    exact (div_lt_iff₀ (pow_pos ha 3)).mpr bound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add err ((hs u hu).2 v hv hn)).trans_eq (add_halves ε))

end QG.Scalar.Integration.Marked
