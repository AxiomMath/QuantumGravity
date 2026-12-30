import QG.Oscillator.Bottom
import QG.Cutoffs.Trial

/-! Full finite laws on the prescribed frames and coordinates. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Oscillator
open ScalarModel QG.Geometry

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ}

/-- Data identifying the finite oscillator beyond its `FiniteLaw`. -/
structure FiniteModel (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (b : Series) (d : ℕ) (w : Wall) (q : SymbolPoly (g+s)) (r : H.E)
    (A : ScalarModel.Oscillator H hbar g s) : Prop where
  wall : WallLaw hh U b d w q A.raw
  axes : A.B = B
  coord : A.coord = U
  displacement : ∀ z, A.dyn.S.act (.disp z) = disp hh B U z
  field : A.dyn.field = fields hh B U
  phase : Cutoffs.Oriented A.dyn r

/-- Specify the choice also on the zero-projection set. This extra
identity is used for measurability, independently of any trial estimate. -/
def ChosenGround (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) (r : H.E)
    (A : ScalarModel.Oscillator H hbar g s) : Prop :=
  ∃ he : ∃ v, v ≠ 0 ∧ Graph A.dyn.energy.operator v 0,
    A.dyn.S.vacuum = oriented hh U A.dyn.energy he r

/-- Install the normalized reference projection or the Hermite fallback.
This includes arbitrary references and degenerate bottom eigenspaces. -/
theorem selected_model (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (hn : 0 < g+s) (b : Series) {d : ℕ} (hd : Even d) (w : Wall)
    (q : SymbolPoly (g+s)) (hq : ∀ a ∈ q, a.2.length ≤ d) (r : H.E) :
    ∃ A, FiniteModel hh B U b d w q r A ∧ ChosenGround hh U r A := by
  obtain ⟨T,hT⟩ := wall_law hh U hn b hd w q hq
  obtain ⟨e,E,hE⟩ := hT.minimum
  let v := oriented hh U E hE.attained r
  have hv := oriented_norm hh U E hE.attained r
  have hg : Graph T v (e • v) := by
    simpa only [zero_add] using (hE.shifted v 0).mp (oriented_ground hh U E hE.attained r)
  let A := install hh B U E hE.positive v hv T e hT.selfAdjoint hE.lower hg hE.shifted
    (fun z => hT.displacement B z v hg.choose)
  refine ⟨A, ⟨hT, rfl, rfl, fun _ => rfl, rfl, ?_⟩, hE.attained, rfl⟩
  intro hr
  exact oriented_of_groundProjection_ne hh U A.dyn hE.attained r hr

theorem finite_model (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (hn : 0 < g+s) (b : Series) {d : ℕ} (hd : Even d) (w : Wall)
    (q : SymbolPoly (g+s)) (hq : ∀ a ∈ q, a.2.length ≤ d) (r : H.E) :
    ∃ A, FiniteModel hh B U b d w q r A := by
  obtain ⟨A,hA,_⟩ := selected_model hh B U hn b hd w q hq r
  exact ⟨A,hA⟩

namespace FiniteModel

variable {hh : 0 < hbar} {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly (g+s)} {r : H.E}
    {A : ScalarModel.Oscillator H hbar g s} (h : FiniteModel hh B U b d w q r A)
include h

theorem numberGraph : NumberGraph A d := by
  refine ⟨number hh U, number_nonnegative hh U, ?_, h.wall.domain⟩
  rw [h.coord]
  exact number_hermite hh U

theorem compact : IsCompactOperator (resolvent A) := by
  obtain ⟨_, _, _, _, hc, hi⟩ := h.wall.shift
  exact Spectral.oscillatorCompact A hi hc

theorem shifted_domain :
    A.dyn.energy.operator.domain = (numberOp hh U (d/2+1)).domain := by
  have he := Spectral.addSpectrumDomain A.dyn.energy A.bottom
  rw [Spectral.rawSpectrum] at he
  exact he.symm.trans h.wall.domain

theorem displaced_domain (z : Label) :
    A.dyn.displaced z ∈ A.dyn.energy.operator.domain := by
  rw [h.shifted_domain, ← h.wall.domain, Dynamics.displaced, h.displacement]
  exact h.wall.displacement B z _ A.attained.choose

theorem oriented_overlap_of_trial {κ Δ : ℝ} (ht : Cutoffs.Trial A r κ Δ) :
    A.dyn.simple ∧ 7 / 8 ≤ ‖Cutoffs.groundProjection A.dyn r‖ ^ 2 ∧
    ⟪r,A.dyn.S.vacuum⟫_ℂ = (‖Cutoffs.groundProjection A.dyn r‖ : ℂ) ∧
    0 < (⟪r,A.dyn.S.vacuum⟫_ℂ).re := by
  refine ⟨ht.simple, ht.projectionBound, ht.phase h.phase, ?_⟩
  rw [ht.phase h.phase, Complex.ofReal_re]
  exact norm_pos_iff.mpr ht.projectionNe

end FiniteModel

theorem FiniteModel.law {c : Constants} {C : Chart c} {B : Resolution g s}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {b : Series} {d : ℕ} {w : Wall}
    {q : SymbolPoly (g+s)} {r : H.E} {A : ScalarModel.Oscillator H c.hbar g s}
    (h : FiniteModel c.quantum B U b d w q r A) (hq : Jet C b B d q) :
    FiniteLaw C b d w A := by
  refine ⟨q, addWall b d w q, h.axes.symm ▸ hq, addWall_spec _ _ _ _, ?_, h.compact, h.numberGraph⟩
  rw [h.coord]
  exact h.wall.onCore

/-- The trial inequalities can be checked on finite Hermite sums in these exact
coordinates, including the input vector in the cap. -/
structure CoreTrial {n : ℕ} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (p : SymbolPoly n)
    (r : CorePoly n) (κ Δ : ℝ) : Prop where
  gap : 0 < Δ
  unit : ‖core hh U r‖ = 1
  cap : (⟪core hh U r,core hh U (polyQuant hbar p r)⟫_ℂ).re ≤ κ + Δ/8
  floor : ∀ l, let v := core hh U l
    κ * ‖v‖^2 + Δ * (‖v‖^2 - ‖⟪core hh U r,v⟫_ℂ‖^2) ≤
      (⟪v,core hh U (polyQuant hbar p l)⟫_ℂ).re

theorem CoreTrial.trial {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly (g+s)} {r : CorePoly (g+s)}
    {A : ScalarModel.Oscillator H hbar g s} {κ Δ : ℝ}
    (h : CoreTrial hh U (addWall b d w q) r κ Δ) (ht : WallLaw hh U b d w q A.raw) :
    Cutoffs.Trial A (core hh U r) κ Δ := by
  refine ⟨h.gap, h.unit, ⟨_, ht.graph r, h.cap⟩, fun v y hg => ?_⟩
  exact core_closed hh U ht.onCore
    (S := {p | κ * ‖p.1‖^2 + Δ * (‖p.1‖^2 - ‖⟪core hh U r,p.1⟫_ℂ‖^2) ≤ (⟪p.1,p.2⟫_ℂ).re})
    (isClosed_le (by fun_prop) (by fun_prop)) h.floor hg

end QG.Oscillator
