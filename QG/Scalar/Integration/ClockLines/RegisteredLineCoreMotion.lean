import QG.Scalar.Fields.Occupation.GuardEnergy
import QG.Scalar.Integration.ClockLines.RegisteredLineCorrectedMotion
import QG.Scalar.Integration.ClockLines.RegisteredLineGuardMasks
import QG.Scalar.Integration.ClockLines.RegisteredLineLocalizer

/-! Radial invariance of the actual regular form. Use the first
projection on both sides and the spatial test on the switched vector.
The low window and both signed terms have the original free price. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Recognition QG.Spectral
open Scattering (RadialMotion)
open Scattering.FittedRoundedSymmetry (bounded_real_commutes)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

open private realMultiplier_motion from QG.Scalar.Integration.ClockLines.RegisteredLineCorrectedMotion

variable (M : RadialMotion)

/-- The original free-energy core is carried onto itself. -/
theorem lineCore_motion (x : Realized c) :
    M.act x '' {v | core x v} = {v | core x v} := by
  ext v
  obtain ⟨u, rfl⟩ := M.act_surjective x v
  have inj : Function.Injective (M.act x) := by
    rw [← funext (M.realAction_apply x)]
    exact (M.realAction x).injective
  have hi : M.act x u ∈ M.act x '' {v | core x v} ↔ core x u := by
    constructor
    · rintro ⟨w, hw, eq⟩
      exact inj eq ▸ (show core x w from hw)
    exact fun hu => ⟨u, hu, rfl⟩
  rw [hi]
  change (∃ N : ℕ, x.F.energy.P (Iic N) u = u) ↔
    ∃ N : ℕ, x.F.energy.P (Iic N) (M.act x u) = M.act x u
  exact exists_congr fun _ => by rw [M.energy_commute measurableSet_Iic u, inj.eq_iff]

private theorem lineFreePrice_motion (v : x.H.E) :
    freePrice x (M.act x v) = freePrice x v := by
  let A := x.F.energy
  have h : A.law (M.act x v) = A.law v := by
    let := A.finite (M.act x v)
    let := A.finite v
    apply finiteMeasureExt
    intro E hE
    rw [A.mass _ _ hE, A.mass _ _ hE, M.energy_commute hE v,
      ← M.realAction_apply x, (M.realAction x).norm_map]
  exact congrArg (fun μ => firstMoment μ id / c.mass) h

/-- On the original core, every free price and every corrected
summand agrees after applying the motion. -/
theorem lineCore_mean (d : Canonical.BH.Compression x J s)
    (selector : ∀ E, MeasurableSet E → Function.Commute (d.guard.M.P E) (M.act x))
    (distance : ∀ j ≥ s.floor, ∀ L, Guard.distance d.guard j L →
      ∀ E, MeasurableSet E → Function.Commute (L.P E) (M.act x))
    (fit : ∀ j ≥ s.floor, ∀ E, MeasurableSet E →
      Function.Commute ((d.windows.fit j).P E) (M.act x))
    (corr : ∀ j ≥ s.floor, Function.Commute (d.windows.correction j) (M.act x))
    (v : x.H.E) (hv : core x v) : rawMean d.C (M.act x v) = rawMean d.C v := by
  have hP := lineGuard_first_motion d.guard d.P d.projected M selector
  have hG := lineLocalizer_motion d.guard d.G d.spatial M
    (fun _ hE => lineGuard_rounded_motion d.guard M hE) distance
  have hS := lineGuard_switch_motion d.guard M selector
  have hlow : Function.Commute (freeWindow x s.lowχ) (M.act x) :=
    realMultiplier_motion M x.F.energy (fun _ hE => M.energy_commute hE)
      (Fields.freeLowWindow_borel c s)
  have hv' : core x (M.act x v) := by
    change M.act x v ∈ {u | core x u}
    rw [← lineCore_motion M x]
    exact ⟨v, hv, rfl⟩
  have h := (d.form.2.2.2.1 v hv).2.2.2
  have h' := (d.form.2.2.2.1 _ hv').2.2.2
  rw [hP v, hS _, hG _, hlow _, lineFreePrice_motion M,
    lineFreePrice_motion M, lineFreePrice_motion M] at h'
  have eq := h'.unique (h.congr_fun fun j => by
    by_cases hj : s.floor ≤ j
    · simp only [ite_eq_left hj, lineCorrected_motion d.windows M j hj (fit j hj) (corr j hj)]
    · rw [ite_eq_right hj, ite_eq_right hj])
  simpa only [sub_left_inj, add_left_inj] using eq

end QG.Scalar.Integration.RegisteredClockBlocks
