import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTripleWeight
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTripleRotation
import QG.Scalar.Integration.ClockLines.RegisteredLineGuardMotion

/-! The frame average acts diagonally in labelled spin coordinates.
Slots linked by an entry of the rotation matrix have the same
selector. This passes the finite mix through the shell L² map. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Scalar.Binding Fields Scattering BindingSourceRotation
open private QG.Scalar.Binding.rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

set_option autoImplicit false

variable {n : ℕ}

private theorem lineTriple_mix (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) {u w : Sector n}
    (hu : ∀ l, MemLp (fun k => u k l) 2 volume)
    (hw : ∀ l, MemLp (fun k => w k l) 2 volume)
    (hmix : w =ᵐ[volume] fun k => spinMix R (u k)) :
    Guard.triples c μ j w =ᵐ[volume] fun k => spinMix R (Guard.triples c μ j u k) := by
  refine (ae_all_iff.mpr fun σ : Spins n => ?_).mono fun k hk => funext hk
  let T := guardTriplesOp n c μ j
  let U (l : Spins n) := (hu l).toLp (fun k => u k l)
  let W := (hw σ).toLp (fun k => w k σ)
  let a (l : Spins n) := spinWeight R σ l
  have hsum (A : Spins n → GuardShellL2 n) (f : Sector n)
      (hf : ∀ l, A l =ᵐ[volume] fun k => f k l) :
      (⇑(∑ l, a l • A l)) =ᵐ[volume] fun k => spinMix R (f k) σ := by
    have term (l : Spins n) :
        ⇑(a l • A l) =ᵐ[volume] fun k => a l * f k l :=
      (Lp.coeFn_smul (a l) (A l)).trans ((hf l).mono fun k hk => congrArg (a l * ·) hk)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun l => a l • A l), ae_all_iff.mpr term]
      with k hsum hterm
    rw [hsum]
    simp only [spinMix, Finset.sum_apply, hterm, a]
  have hW : W = ∑ l, a l • U l := by
    apply Lp.ext
    have hm : (fun k => w k σ) =ᵐ[volume] fun k => spinMix R (u k) σ :=
      hmix.mono fun k hk => congrFun hk σ
    exact (hw σ).coeFn_toLp.trans (hm.trans (hsum U u (fun l => (hu l).coeFn_toLp)).symm)
  have hMap : T σ W = ∑ l, a l • T l (U l) := by
    rw [hW, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : a l = 0
    · rw [h, zero_smul, zero_smul, map_zero]
    have eq : T σ = T l := lineTripleOp_eq_of_weight c μ j R σ l h
    rw [eq, map_smul]
  have hTw : ⇑(T σ W) =ᵐ[volume] fun k => Guard.triples c μ j w k σ :=
    guardTriplesOp_apply_toLp_ae c μ j σ w (hw σ)
  rw [hMap] at hTw
  exact hTw.symm.trans (hsum (fun l => T l (U l)) (Guard.triples c μ j u)
    (fun l => guardTriplesOp_apply_toLp_ae c μ j l u (hu l)))

/-- Pull the entire selector row back on the rotated shell
and then apply the labelled spin rotation. -/
theorem lineTriple_boost {c : Constants} (x : Realized c) (μ : Measure Mat3)
    (hμ : Guard.frames μ) (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (j n : ℕ) (v : x.H.E) :
    let R := (vacancyLorentzRotation A hA).val
    Guard.triples c μ j (x.F.wave n ((RadialMotion.rotate A hA).act x v)) =ᵐ[volume]
      fun k => spinMix R (Guard.triples c μ j (x.F.wave n v) (vacancyShellIsometry R.symm n k)) := by
  intro R
  let : IsProbabilityMeasure μ := hμ.1
  let e := vacancyShellIsometry R.symm n
  let u : Sector n := fun k => x.F.wave n v (e k)
  let w := x.F.wave n ((RadialMotion.rotate A hA).act x v)
  have hm : w =ᵐ[volume] fun k => spinMix R (u k) :=
    (wave_boost_rest x.F A hA n v).mono fun k hk => funext hk
  have hu (l : Spins n) : MemLp (fun k => u k l) 2 volume :=
    ((x.F.valid n v).1 l).comp_measurePreserving (vacancyShellIsometry_measurePreserving R.symm n)
  refine (lineTriple_mix c μ j R hu (x.F.valid n ((RadialMotion.rotate A hA).act x v)).1 hm).trans ?_
  refine ae_of_all _ fun k => congrArg (spinMix R) (funext fun l => ?_)
  exact lineGuardTriples_rotation c μ hμ j R.symm
    (QG.Scalar.Binding.rotationInv (vacancyLorentzRotation A hA)).property (x.F.wave n v) k l

end QG.Scalar.Integration.RegisteredClockBlocks
