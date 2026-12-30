import QG.Scalar.Scattering.LateTime.Groups.LateGroupProfile
import QG.Scalar.Scattering.LateTime.Waves.LateManyProduct
import QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

/-! Uniformity in the band index through a single compression.
The size exponent is chosen before the relative variation gain. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

abbrev LateFamily (X : Type) := ℝ → ℝ → ℝ → ℝ → X → Prop

def LateMonotone {X : Type} (P : LateFamily X) : Prop :=
  ∀ {t E D L E' D' L' : ℝ} {u : X}, P t E D L u →
    E ≤ E' → D ≤ D' → L ≤ L' → P t E' D' L' u

structure LateLinear {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : LateFamily X) : Prop where
  mono : LateMonotone P
  zero : ∀ {t E : ℝ}, P t E 0 0 0
  add : ∀ {t E D L D' L' : ℝ} {u v : X}, P t E D L u → P t E D' L' v →
    P t E (D+D') (L+L') (u+v)
  smul : ∀ {t E D L : ℝ} {u : X}, P t E D L u → ∀ z : ℂ,
    P t E (‖z‖*D) (‖z‖*L) (z • u)

structure LatePass {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (P : LateFamily X) (Q : LateFamily Y)
    (T : ι → X →L[ℂ] Y) : Prop where
  bounded : ∃ C ≥ (0:ℝ), ∀ i, ‖T i‖ ≤ C
  act : ∀ F > (0 : ℝ), ∃ E > (0 : ℝ), ∀ p k : ℕ, ∃ q : ℕ, ∀ b : ℕ, ∃ l : ℕ,
    ∀ H ≥ l, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| = (s^H)⁻¹ → ∀ i : ι,
      ∀ u, P t E (s^p)⁻¹ (|t| * s^l) u →
        ∃ v, ‖T i u - v‖ ≤ s^k ∧ Q t F (s^q)⁻¹ (|t| * s^b) v

def LateGroupSum (c : Constants) (m n : ℕ) : LateFamily (LowerClockCartesianL2 m n) :=
  fun t E D L u => ∃ f : SignedPhasePartition (2+m+n) → Shell n × Shell (2+m) → ℂ,
    (∀ π, LateGroupProfile c E D L (f π)) ∧ (∀ π, ¬ FieldMany π → f π = 0) ∧
    ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] (fun k => ∑ π, lateGroupTerm c π t (f π) k)

def lateGroupModes (c : Constants) (m n : ℕ) : LateFamily (LowerClockCartesianL2 m n) :=
  fun t E D L u => LateGroupMode c t E D L u

theorem late_group_modes_mono (c : Constants) (m n : ℕ) :
    LateMonotone (lateGroupModes c m n) := by
  rintro t E D L E' D' L' u ⟨π,hπ,f,hf,hu⟩ he hd hl
  exact ⟨π,hπ,f,hf.mono he hd hl,hu⟩

theorem late_many_linear {c : Constants} (x : Realized c) (N : ℕ) :
    LateLinear (LateManyWave x N) :=
  ⟨fun h => LateManyWave.mono h,LateManyWave.zero,fun h h' => LateManyWave.add h h',
    fun h => LateManyWave.smul h⟩

end QG.Scalar.Scattering
