import QG.Scalar.Laboratory.Communication.Offers.StageSmooth
import QG.Scalar.Laboratory.Communication.Offers.Equipment
import QG.Scalar.Laboratory.Dials.DialPacketCore
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Geometry.Flow.Composition

/-! The working labels, their finite-plane completion and the whole
reflected clock block have all the weighted moments at a fixed design. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private dialClockAmp_annular from QG.Scalar.Laboratory.Dials.DialPacketCore

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n m r : ℕ} {S : ℝ}

/-- Regularity in momentum space, with the infrared factor used by the
cut representation. -/
def WeightedLabel (f : Amp) : Prop :=
  ∀ j, Amplitude (weightAmp (labelWeight j) f)

namespace WeightedLabel

theorem smul {f : Amp} (hf : WeightedLabel f) (z : ℂ) : WeightedLabel (z • f) := by
  intro j
  have h : weightAmp (labelWeight j) (z • f) = z • weightAmp (labelWeight j) f := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact amplitude_smul z (hf j)

theorem add {f g : Amp} (hf : WeightedLabel f) (hg : WeightedLabel g) :
    WeightedLabel (f + g) := by
  intro j
  have h : weightAmp (labelWeight j) (f + g) =
      weightAmp (labelWeight j) f + weightAmp (labelWeight j) g := by
    funext k i
    simp only [weightAmp, Pi.add_apply, smul_add]
  rw [h]
  exact amplitude_add (hf j) (hg j)

theorem annular {f : Amp} (hf : Annular f) : WeightedLabel f :=
  response_annular_label_weight hf

theorem clock (B : Canonical.Timing.DialBank x r) (i : Clock r) :
    WeightedLabel (modeQ (clockAmp B i)) ∧ WeightedLabel (modeP (clockAmp B i)) :=
  let h := annular (dialClockAmp_annular B i)
  ⟨h.smul _, h.smul _⟩

end WeightedLabel

namespace Equipment

variable (E : Equipment w S n)

theorem axes_weighted (i : StageIndex n) :
    WeightedLabel (E.modes.q i) ∧ WeightedLabel (E.modes.p i) := by
  rw [(E.axes.2.2 i).1, (E.axes.2.2 i).2, ← amplitude_smul_label, ← amplitude_smul_label]
  exact ⟨fun j => weighted_amplitude_valid j c.quantum _,
    fun j => weighted_amplitude_valid j c.quantum _⟩

theorem plane_weighted {f : Amp} (hf : Canonical.Spares.finitePlane E.modes f) : WeightedLabel f := by
  obtain ⟨g, hg, he⟩ := hf
  suffices WeightedLabel g by
    intro j
    exact amplitude_congr (he.symm.mono fun k hk => by simp only [weightAmp, hk]) (this j)
  refine Submodule.span_induction (p := fun v _ => WeightedLabel v) ?_ ?_
    (fun _ _ _ _ hu hv => hu.add hv) (fun z _ _ hu => hu.smul z) hg
  · rintro u ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨v,(⟨i,rfl⟩|⟨i,rfl⟩),rfl⟩)
    · exact (E.axes_weighted i).1
    · exact (E.axes_weighted i).2
    · rw [(StageSmooth.axes_mate E.axes i).1, ← Complex.coe_smul]
      exact (E.axes_weighted i).1.smul _
    · rw [(StageSmooth.axes_mate E.axes i).2]
      exact (E.axes_weighted i).2
  · intro j
    rw [show weightAmp (labelWeight j) 0 = 0 by funext k i; simp [weightAmp]]
    exact zero_amplitude

theorem spare_weighted (F : Canonical.Spares.Frame E.D m) (i : StageIndex n ⊕ Fin m) :
    WeightedLabel (F.q i) ∧ WeightedLabel (F.p i) :=
  ⟨E.plane_weighted ((F.spans _).mpr ⟨_, Submodule.subset_span (.inl ⟨i, rfl⟩), .rfl⟩),
    E.plane_weighted ((F.spans _).mpr ⟨_, Submodule.subset_span (.inr ⟨i, rfl⟩), .rfl⟩)⟩

end Equipment
end QG.Scalar.Measurements.Laboratory
