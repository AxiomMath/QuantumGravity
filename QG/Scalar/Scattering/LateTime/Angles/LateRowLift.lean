import QG.Scalar.Scattering.LateTime.Angles.LateConservingRow
import QG.Scalar.Scattering.LateTime.Angles.LateRowApprox
import QG.Scalar.Scattering.LateTime.Groups.LateLift

/-! Combine the Cartesian representatives in all ordered spin slots
with the coefficient and both projections of the conserving lift. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {m l n L N : ℕ} {B E D μ : ℝ}
  {K : KernelRS (2+m) (2+l)} {U : Sector (2+m+n)} {u : x.H.E}

private theorem late_spin_sum {r s : ℕ} {ε F : ℝ}
    (V : Spins n → Spins r → Spins s → x.H.E)
    (h : ∀ a i j, LateWaveApprox x L E ε F (V a i j)) :
    LateWaveApprox x L E (lateSpinCost r s n * ε) (lateSpinCost r s n * F)
      ((RadialForms.coefficient r s n : ℂ) • ∑ a, ∑ i, ∑ j, V a i j) := by
  have hsum := LateWaveApprox.sum_const Finset.univ fun a _ =>
    LateWaveApprox.sum_const Finset.univ fun i _ =>
      LateWaveApprox.sum_const Finset.univ fun j _ => h a i j
  simpa only [lateSpinCost,Finset.card_univ,mul_assoc] using
    hsum.smul (RadialForms.coefficient r s n : ℂ)

namespace LateLift

private theorem principal_rows (H : LateLift p K B n) (ϑ : Cutoff) (w t : ℝ)
    (hw : x.F.wave (2+m+n) (LowerClock.cut x B N u) =ᵐ[volume] U)
    (hu : LateWaveJet c U E μ D) (he : E ≤ gateActiveCap c B n)
    (hK : ∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) :
    ∃ Z : Spins n → Spins (2+m) → Spins (2+l) → LowerClockCartesianL2 l n,
      (∀ a i j, ⇑(Z a i j) =ᵐ[(volume : Measure (Shell n)).prod volume]
        lateConservingRow c ϑ w t K a i j U) ∧
      H.principal ϑ w N t u = (RadialForms.coefficient (2+m) (2+l) n : ℂ) •
        ∑ a, ∑ i, ∑ j, (LowerClock.cut x B N).adjoint
          ((lowerClock_rawColumn ϑ l n a j).adjoint (Z a i j)) := by
  let P := LowerClock.cut x B N
  let M := lowerClock_cutKernel (gateActiveCap c B n) K
  let Z (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) :=
    (-1/2 : ℂ) • fieldSlotOperator p M n i j (H.slot i j) (lateRadialColumn ϑ w m n a i t (P u))
  refine ⟨Z,fun a i j => late_conserving_row p ϑ w t hw hu he a i j (H.slot i j) (hK i j),?_⟩
  simp only [principal,lateLiftSum,lateSlot,smul_apply,sum_apply,mul_apply_eq_comp,comp_apply,
    Z,M,P,map_smul]

theorem principal_zero (H : LateLift p K B n) (ϑ : Cutoff) (w t : ℝ)
    (hw : x.F.wave (2+m+n) (LowerClock.cut x B N u) =ᵐ[volume] U)
    (hu : LateWaveJet c U E μ D) (he : E ≤ gateActiveCap c B n)
    (hK : ∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (hz : ∀ a i j, lateConservingRow c ϑ w t K a i j U = 0) :
    H.principal ϑ w N t u = 0 := by
  obtain ⟨Z,hZ,heq⟩ := H.principal_rows ϑ w t hw hu he hK
  have hzero (a i j) : Z a i j = 0 := by
    apply Lp.ext
    exact (hZ a i j).trans ((hz a i j).eventuallyEq.trans (Lp.coeFn_zero _ _ _).symm)
  simp only [heq,hzero,map_zero,Finset.sum_const_zero,smul_zero]

theorem principal_approx (c : Constants) (l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} {p : Packets x} {m : ℕ}
      {K : KernelRS (2+m) (2+l)} {B : ℝ} (H : LateLift p K B n)
      (ϑ : Cutoff) (w t : ℝ) {N L : ℕ} {E μ D ε F : ℝ} {u : x.H.E} {U : Sector (2+m+n)},
      0 ≤ ε → 0 ≤ F → E < B → B ≤ c.mass * Real.exp (-((L : ℝ)^2)) →
      2+l+n ≤ N → 2+l+n ≤ L →
      x.F.wave (2+m+n) (LowerClock.cut x B N u) =ᵐ[volume] U →
      LateWaveJet c U E μ D →
      (∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) →
      (∀ a i j, LateRowApprox c E ε F (lateConservingRow c ϑ w t K a i j U)) →
      LateWaveApprox x L E (lateSpinCost (2+m) (2+l) n * ε)
        (lateSpinCost (2+m) (2+l) n * (C*F)) (H.principal ϑ w N t u) := by
  obtain ⟨C,hC,h⟩ := late_row_return c l n
  refine ⟨C,hC,?_⟩
  intro x p m K B H ϑ w t N L E μ D ε F u U he hF hE hB hN hL hw hu hK hr
  have hcap : E ≤ gateActiveCap c B n := by rw [late_gate_cap hB (by omega)]; exact hE.le
  obtain ⟨Z,hZ,heq⟩ := H.principal_rows ϑ w t hw hu hcap hK
  rw [heq]
  apply late_spin_sum
  exact fun a i j => h ϑ a j he hF hE hB hN hL _ (Z a i j) (hZ a i j) (hr a i j)

end LateLift
end QG.Scalar.Scattering
