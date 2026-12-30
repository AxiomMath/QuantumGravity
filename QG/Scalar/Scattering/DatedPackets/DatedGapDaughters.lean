import QG.Scalar.Scattering.DatedPackets.DatedGapOrdered
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Scalar.Scattering.PairComparison.PairLossSupport
import QG.Scalar.Scattering.Radial.OccupationRadialValid

/-! Inject the full ordered gap row and read its Cartesian matrix.
The single input can carry any spin. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Removal

open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport

/-- The unsigned symmetrized daughter vector on the same carrier. -/
def datedGapDaughters (p : Packets x) (S : Sectors x.H) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : x.H.E) : x.H.E :=
  p.inject 2 (invariant c (datedGapRow c cut D n (S.wave 1 v)))

theorem datedGapDaughters_wave (p : Packets x) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : x.H.E) :
    let y := datedGapDaughters p S cut D n v
    S.wave 2 y =ᵐ[volume] symmetrize (datedGapRow c cut D n (S.wave 1 v)) ∧
      ∀ m, m ≠ 2 → S.wave m y =ᵐ[volume] 0 := by
  intro y
  have h := ae_cartesian_invariant c (datedGapRow c cut D n (S.wave 1 v))
  have ho := ordered_of_ae_eq (datedGap_ordered S c cut D n v) h.symm
  constructor
  · change (S.fock c.hbar).wave 2 y =ᵐ[volume] _
    rw [← hF]
    exact (p.same 2 _ ho).trans (symmetrize_ae_congr h)
  · intro m hm
    change (S.fock c.hbar).wave m y =ᵐ[volume] 0
    rw [← hF]
    exact p.others 2 _ ho m (Ne.symm hm)

theorem datedGapDaughters_inner (p : Packets x) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (u v : x.H.E) :
    ⟪u,datedGapDaughters p S cut D n v⟫_ℂ =
      sectorInner (S.wave 2 u) (datedGapRow c cut D n (S.wave 1 v)) := by
  obtain ⟨hw,h₀⟩ := datedGapDaughters_wave p hF cut D n v
  rw [← (S.inner _ _).tsum_eq, tsum_eq_single 2]
  · rw [sectorInner_congr EventuallyEq.rfl hw,
      sectorInner_symmetrize_right (S.valid 2 u) (datedGap_ordered S c cut D n v).1]
  · intro m hm
    rw [sectorInner_congr EventuallyEq.rfl (h₀ m hm)]
    simp [sectorInner]

private theorem modes_pairing {m : ℕ} {u v : Sector m} (hu : SymmetricSector u)
    (hv : Ordered v) :
    (∫ z : Modes m, conj (u z.1 z.2) * v z.1 z.2 ∂dm m) = sectorInner u v := by
  let F (b : Spins m) (q : Shell m) := conj (u q b) * v q b
  have hi (b : Spins m) : Integrable (F b) volume :=
    (hu.1 b).star.integrable_mul (hv.1 b)
  have hp : Integrable (fun z : Modes m => F z.2 z.1) (dm m) := by
    let G (b a : Spins m) : ℂ := if a = b then 1 else 0
    have hterm (b : Spins m) : Integrable (fun z : Modes m => F b z.1 * G b z.2) (dm m) :=
      (hi b).mul_prod (integrable_count_iff.mpr Summable.of_finite)
    have hsum : (fun z : Modes m => ∑ b, F b z.1 * G b z.2) = fun z => F z.2 z.1 := by
      funext z
      simp [G]
    rw [← hsum]
    exact integrable_finsetSum _ fun b _ => hterm b
  change (∫ z : Modes m, F z.2 z.1 ∂dm m) = _
  rw [dm, integral_prod_symm _ hp, integral_count, sectorInner, integral_finsetSum]
  exact fun b _ => hi b

theorem datedGapDaughters_matrix (p : Packets x) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n)) (u v : x.H.E) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) * (∫ q, cartesianShellContact c R D.rho ℓ s (S.wave 2 u) (S.wave 1 v) q
      ∂relativeEntry_wickShellMeasure 0) =
        (Complex.I * (c.hbar : ℂ)) * ⟪u, datedGapDaughters p S cut D n v⟫_ℂ := by
  intro s ℓ
  rw [datedGap_contact S c cut D n R hR hStage, datedGapDaughters_inner p hF,
    modes_pairing (S.valid 2 u) (datedGap_ordered S c cut D n v)]

end QG.Scalar.Scattering
