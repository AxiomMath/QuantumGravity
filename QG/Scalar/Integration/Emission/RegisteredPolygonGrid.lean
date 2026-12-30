import QG.Scalar.Integration.Emission.RegisteredPolygonEscape
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPoles

/-! The two physical setting coordinates suffice for the finite
truncations in the applied escape estimate. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.PolygonCopies

open ScalarModel ScalarModel.BH Scattering
open Canonical.PolygonView (Row rows)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
    {Y : AdmittedEnclosure E} {C₀ : ℝ} {N : ℕ} (D : PolygonCopies Y C₀ N)
    (s : Schedule)

/-- The prefix uses the two addresses of a live setting. There is
no lower step-size requirement and no bound on the number of dyads. -/
theorem finiteKeys (hs : ScalarModel.BH.mesh s) (one : Function.Injective D.s)
    (grid : ∀ q, let u := D.s q
      u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight s u.1) ∧ ∃ m : ℕ, u.2.2 = m * s.ζ u.1)
    (L : ℕ) : Finite {q : D.Key // (D.s q).1 < L} := by
  let M (j : ℕ) := ⌊2.1 * r j / weight s j⌋₊ + 1
  let W (j : ℕ) := ⌊(1/16 : ℝ) / s.ζ j⌋₊ + 1
  let Code := Σ j : Fin L, Fin (M j.val) × Fin (W j.val)
  let decode (z : Code) : IdleLaw.Setting :=
    (z.1.val, z.2.1.val * weight s z.1.val, z.2.2.val * s.ζ z.1.val)
  have exists_code (q : {q : D.Key // (D.s q).1 < L}) : ∃ z : Code, decode z = D.s q.val := by
    let u := D.s q.val
    have hw : 0 < weight s u.1 := by unfold weight gain r; positivity
    have hz := (hs.2.2 u.1).1
    obtain ⟨hu, ⟨n, hn⟩, m, hm⟩ := grid q.val
    have hpos : 0 < u.2.1 := lt_of_lt_of_le (by unfold r; positivity) (D.band q.val).1
    have hn' : 0 ≤ (n : ℝ) := (pos_of_mul_pos_left (hpos.trans_eq hn) hw.le).le
    have he : (n.toNat : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n by exact_mod_cast hn')
    have hm₁ : n.toNat < M u.1 := by
      refine Nat.lt_succ_of_le (Nat.le_floor ?_)
      rw [he, le_div_iff₀ hw, ← hn]
      exact (D.band q.val).2
    have hm₂ : m < W u.1 :=
      Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hz).mpr (hm.symm.trans_le hu)))
    exact ⟨⟨⟨u.1, q.property⟩, ⟨n.toNat, hm₁⟩, ⟨m, hm₂⟩⟩,
      Prod.ext rfl (Prod.ext ((congrArg (· * weight s u.1) he).trans hn.symm) hm.symm)⟩
  choose code hcode using exists_code
  apply Finite.of_injective code
  intro q q' h
  exact Subtype.ext (one ((hcode q).symm.trans ((congrArg decode h).trans (hcode q'))))

/-- The physical frame law and fixed body poles discharge all the measure tests on the
original polygon copies. -/
theorem onGrid (hs : ScalarModel.BH.mesh s) (one : Function.Injective D.s)
    (grid : ∀ q, let u := D.s q
      u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight s u.1) ∧ ∃ m : ℕ, u.2.2 = m * s.ζ u.1)
    (frames : ∀ q, uniformFrames (D.μ q))
    (poles : ∀ q, (D.chart q).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) :
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => E.source.level a.1 (a.2, true))) := by
  refine D.admitted (fun q => (frames q).1) ?_ (D.finiteKeys s hs one grid)
  intro q odd j
  rw [poles]
  exact measurable_const.aemeasurable

end QG.Scalar.Integration.RegisteredEmission.PolygonCopies
