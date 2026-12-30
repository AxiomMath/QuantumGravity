import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! The occupied relative energy commutator retains the prescribed width. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical.LogMass

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {width : ℕ → Option ℝ}

/-- The squared bound for a single occupied relative commutator, on the
original symmetric Fock carrier, keeps the two powers of its actual width. -/
theorem rareReturn_radialRelativeCommutator_sector (T : Carrier x ϑ width)
    (hscreen : OccupationRadialRestScreen x ϑ width) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    {v w y : x.H.E} (hw : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w)
    (hy : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) (T.op v) y) (m : ℕ) :
    let C := radialEnergyCommuteSchurBound (width (2+m)) B a
    let u := y - T.op w
    (sectorInner (x.F.wave (2+m) u) (x.F.wave (2+m) u)).re ≤
      C ^ 2 * (sectorInner (x.F.wave (2+m) w) (x.F.wave (2+m) w)).re := by
  intro C u
  rw [occupationFockRestLp_sector_diag c ϑ x.F m u,
    occupationFockRestLp_sector_diag c ϑ x.F m w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  let μ := (volume : Measure Space3).prod (occupationRestMeasure m)
  let R := radialProductOperator μ (radialWidthOperator ϑ (width (2+m)))
  let D := radialEnergyProductCommute μ ϑ (T.widthValid (2+m)) hB hcut
    measurable_fst (measurable_const (a := s)) (fun _ => hs) a
  let V := occupationFockRestLp c ϑ x.F m i
  have hT (z : x.H.E) : V (T.op z) = R (V z) :=
    occupationFockRestLp_carrier T hscreen m i z
  have hp : RadialEnergyProductGraph ϑ Prod.fst (fun _ => s) a
      (R (V v)) ((R + D) (V w)) :=
    radialEnergyProduct_graph ϑ (T.widthValid (2+m)) hB hcut
      measurable_fst (measurable_const (a := s)) (fun _ => hs) a
      (occupationFockRestLp_energy_graph c ϑ x.F m i s a hw)
  have hpy : RadialEnergyProductGraph ϑ Prod.fst (fun _ => s) a (V (T.op v)) (V y) :=
    occupationFockRestLp_energy_graph c ϑ x.F m i s a hy
  rw [hT] at hpy
  have he : V y = (R + D) (V w) := Lp.ext (hpy.trans hp.symm)
  change ‖V u‖ ≤ C * ‖V w‖
  rw [show V u = D (V w) by simp [u, he, hT]]
  exact D.le_of_opNorm_le (norm_radialEnergyProductCommute_le μ ϑ
    (T.widthValid (2+m)) hB hcut measurable_fst (measurable_const (a := s)) (fun _ => hs) a) _

end QG.Scalar.Fields
