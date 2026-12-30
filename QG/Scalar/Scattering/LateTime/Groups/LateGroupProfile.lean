import QG.Scalar.Scattering.LateTime.Groups.LateGroupMargin
import QG.Scalar.Scattering.LateTime.Waves.LateManyRaw

/-! A single labelled Cartesian coefficient. The same definition
serves both sides of the angular row and the physical radial map. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private late_cartesian_box from QG.Scalar.Scattering.LateTime.Waves.LateManyImage

variable {c : Constants} {m n : ℕ} {E D L t : ℝ}

structure LateGroupProfile (c : Constants) (E D L : ℝ) {m n : ℕ}
    (f : Shell n × Shell m → ℂ) : Prop where
  size : ∀ k, ‖f k‖ ≤ D
  support : ∀ k, f k ≠ 0 → ‖k‖ ≤ 1 ∧ (freeTotal c.hbar (lateGroupLabel k)).1 ≤ E
  lip : ∀ k k', ‖f k - f k'‖ ≤ L*‖k-k'‖

def lateGroupTerm (c : Constants) (π : SignedPhasePartition (m+n)) (t : ℝ)
    (f : Shell n × Shell m → ℂ) (k : Shell n × Shell m) : ℂ :=
  signedPhaseFactor c π t (lateGroupLabel k) * f k

def LateGroupMode (c : Constants) (t E D L : ℝ) {m n : ℕ}
    (u : LowerClockCartesianL2 m n) : Prop :=
  ∃ π : SignedPhasePartition (2+m+n), FieldMany π ∧ ∃ f : Shell n × Shell (2+m) → ℂ,
    LateGroupProfile c E D L f ∧
      ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t f

theorem LateGroupProfile.mono {f : Shell n × Shell m → ℂ} (h : LateGroupProfile c E D L f)
    {E' D' L' : ℝ} (he : E ≤ E') (hd : D ≤ D') (hl : L ≤ L') :
    LateGroupProfile c E' D' L' f :=
  ⟨fun k => (h.size k).trans hd,fun k hk => ⟨(h.support k hk).1,(h.support k hk).2.trans he⟩,
   fun k l => (h.lip k l).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

theorem LateGroupProfile.continuous {f : Shell n × Shell m → ℂ}
    (h : LateGroupProfile c E D L f) (hl : 0 ≤ L) : Continuous f := by
  suffices LipschitzWith ⟨L,hl⟩ f from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact h.lip _ _

theorem LateGroupProfile.measurable {f : Shell n × Shell m → ℂ}
    (h : LateGroupProfile c E D L f) (hl : 0 ≤ L)
    (π : SignedPhasePartition (m+n)) (t : ℝ) :
    Measurable (lateGroupTerm c π t f) := by
  have hc : Continuous (lateGroupLabel (m:=m) (n:=n)) :=
    (isometry_iff_dist_eq.mpr fun x y => by
      rw [dist_eq_norm,dist_eq_norm,late_group_label_sub]).continuous
  exact ((signedPhaseFactor_measurable c π t).comp hc.measurable).mul (h.continuous hl).measurable

theorem LateGroupProfile.realize {f : Shell n × Shell (2+m) → ℂ}
    (h : LateGroupProfile c E D L f) (hl : 0 ≤ L)
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) :
    ∃ u : LowerClockCartesianL2 m n,
      ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t f := by
  obtain ⟨_,_,hbox⟩ := late_cartesian_box m n
  obtain ⟨u,hu,_⟩ := hbox ((norm_nonneg _).trans (h.size 0)) _ (h.measurable hl π t)
    (fun k hk => (late_group_label_norm k).trans_le (h.support k (right_ne_zero_of_mul hk)).1)
    (fun k => by rw [lateGroupTerm,norm_mul,signedPhaseFactor_norm,one_mul]; exact h.size k)
  exact ⟨u,hu⟩

theorem LateManyProfile.group {f : Sector (2+m+n)} (h : LateManyProfile c E D L f)
    (a : Spins n) (i : Spins (2+m)) : LateGroupProfile c E D L (lateSlotInput f a i) := by
  refine ⟨fun k => h.size _ _,fun k hk => ?_,fun k l => ?_⟩
  · have hx := h.support (lateGroupLabel k) (Fin.append i a) hk
    exact ⟨(late_group_label_norm k).symm.trans_le hx.1,hx.2⟩
  have h' := h.lip (lateGroupLabel k) (lateGroupLabel l) (Fin.append i a)
  rw [late_group_label_sub] at h'
  exact h'

end QG.Scalar.Scattering
