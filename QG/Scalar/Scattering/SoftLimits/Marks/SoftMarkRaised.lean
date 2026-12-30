import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkComparison
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLift

/-! Exactly one occupation can enter each of the two remaining
placements. The spectator is present only between opposite ends. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H}
    {a t s : ℕ → ℝ} {B : ℝ} {D : RareGapCut} {X Y : ℕ → ℕ → x.H.E}
    {U : ℕ → Sector 2} {V : ℕ → Sector 3}

/-- An entry with exactly n unchanged spectators and the exact signed
free date at the marked active pair. -/
def softMarkRaised (x : Realized c) (B t : ℝ) (n : ℕ) (u v : x.H.E) : ℂ :=
  (RadialForms.coefficient 2 3 n : ℂ) *
    (∑ i : Spins n, ∫ k : Shell n, (Real.sqrt 3 : ℂ) *
      sectorInner (cartesian c (spectator x v k i))
        (cartesian c (hardShiftFreeMarked c B c.mass t (spectator x u k i))))

theorem SoftMarkFlights.entries (h : SoftMarkFlights p S D a t s U V X Y)
    (hF : x.F = S.fock c.hbar) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (ha : Tendsto a atTop (𝓝[>] 0)) (hu : ∀ l, Ordered (cartesian c (U l))) :
    ∀ᶠ l in atTop, ∀ d : ℝ, let J := delayFreeConjugate x (hardShiftGatedRaising hB hb) d
      softMarkShifted p J (U l) (V l) (X l) (Y l) =
        ⟪p.inject 3 (V l),J (X l 2)⟫_ℂ +
          (softMarkRaised x B d 1 (X l 1) (Y l 1) +
            softMarkRaised x B d 0 (p.inject 2 (U l)) (Y l 2)) := by
  have hcap (N : ℕ) := (datedBudget_energy ha).eventually_le_const
    (mul_pos (planck_pos c) (Real.exp_pos (-((N : ℝ)^2))))
  filter_upwards [h.cuts,(datedBudget_energy ha).eventually (gt_mem_nhds hB),hcap 4,hcap 5]
    with l hcut hsmall h₄ h₅ d J
  obtain ⟨h₀,hdeg,h₁,h₁',he₁,h₂',he₂⟩ := hcut
  have hfirst (k : ℕ) (hk : k ∈ Finset.range (4-2)) (hne : k ≠ 1) :
      x.F.wave (2+k) (X l 1) =ᵐ[volume] 0 := by
    have hlen := Finset.mem_range.mp hk
    have hk₀ : k = 0 := by omega
    subst k
    have hz : orderedCount S 2 (X l 1) = 0 := by
      by_contra hn
      exact (by decide : ¬ (2+1)%2 = 2%2) (hdeg 2 hn).2.2.2
    rw [hF]
    exact (orderedCount_wave_same S 2 _).symm.trans (by rw [hz]; exact Fields.wave_zero S 2)
  have hstart (k : ℕ) (_ : k ∈ Finset.range (5-2)) (hne : k ≠ 0) :
      x.F.wave (2+k) (p.inject 2 (U l)) =ᵐ[volume] 0 :=
    p.others 2 (U l) (hu l) (2+k) (by omega)
  unfold softMarkShifted
  rw [add_assoc]
  exact congrArg (⟪p.inject 3 (V l),J (X l 2)⟫_ℂ + ·)
    (congrArg₂ (· + ·)
      (softMark_lift hB hb (by decide : 3+1 ≤ 4) hsmall h₄ h₁ he₁ h₁' hfirst d)
      (softMark_lift hB hb (by decide : 3+0 ≤ 5) hsmall h₅ h₀ he₂ h₂' hstart d))

end QG.Scalar.Scattering
