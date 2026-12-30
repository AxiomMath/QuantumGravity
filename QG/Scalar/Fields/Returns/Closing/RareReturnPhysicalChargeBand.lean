import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-! Transfer the bounded comoving output estimate to the actual physical
joint-charge multiplier on the same energy band. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral MeasureTheory

/-- The physical multiplier tests the full scaled four-charge and vanishes
outside the indicated scaled energy interval. -/
def rareReturn_bandCharge (L R : ℝ) (a : Four → ℂ) : Four → ℂ :=
  (a * ind (Prod.fst ⁻¹' Set.Icc 0 R)) ∘ fun p => L • p

theorem rareReturn_physical_chargeBand_of_graph {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {R p D : ℝ} {v : x.H.E} {a : Four → ℂ} (ha : BorelWeight p a)
    (hv : x.F.energy.graphBound p
      (x.F.energy.P (Set.Icc 0 R) ((x.F.scaling L).symm (x.energyMap v))) D) :
    ∃ y, Graph (x.C.charge.mult (rareReturn_bandCharge L R a)) v y ∧ ‖y‖ ≤ D := by
  let V := x.energyMap.trans (x.F.scaling L).symm
  let E : Set Four := Prod.fst ⁻¹' Set.Icc 0 R
  have hE : MeasurableSet E := measurable_fst measurableSet_Icc
  let u := x.F.energy.P (Set.Icc 0 R) (V v)
  have hPu : x.F.charge.P E (V v) = u := by
    change x.F.charge.P E (V v) = x.F.energy.P (Set.Icc 0 R) (V v)
    rw [x.F.totalEnergy (Set.Icc 0 R) measurableSet_Icc]
  have hu : Graph (x.F.charge.mult (ind E)) (V v) u := by
    rw [← hPu, ← boundedInd x.F.charge hE]
    exact graphBounded x.F.charge (indBB hE) (V v)
  obtain ⟨z, hz, hzD⟩ := hv
  obtain ⟨_, y, hy, hyz⟩ := charge_test x.F c.quantum hz ha
  have hY := (graphProduct (indBB hE).1 ha.1 hu).mp hy
  let m : Four → Four := fun q => L • q
  have hm : Measurable m := by dsimp [m]; fun_prop
  let F := (marginal x.C.charge hm).spectral
  have hLaw (w : x.H.E) : x.F.charge.law (V w) = F.law w := by
    change x.F.charge.law ((x.F.scaling L).symm (x.energyMap w)) = (x.C.charge.law w).map m
    rw [← transportLaw x.Q.charges w]
    change x.F.charge.law ((x.F.scaling L).symm (x.energyMap w)) =
      (x.F.charge.law (x.energyMap w)).map m
    rw [hF]
    exact (scaled_charge_law c S hL (x.energyMap w)).symm
  have hMeas : Measurable (a * ind E) := ha.1.mul (indBB hE).1
  have hTransfer : Graph (F.mult (a * ind E)) v (V.symm y) :=
    (transferGraph hLaw hMeas v (V.symm y)).mpr (by simpa only [V.apply_symm_apply] using hY)
  refine ⟨V.symm y, (marginalGraph x.C.charge hm hMeas v (V.symm y)).mp hTransfer, ?_⟩
  rw [V.symm.norm_map]
  exact hyz.trans hzD

set_option maxHeartbeats 900000 in
/-- The exact closing return has a bounded-band graph in the physical
charge resolution, with explicit Wick costs and the two remaining
defects of the installed chart. -/
theorem rareReturn_twoKick_physical_chargeBand {c : Constants} {x : Realized c}
    {f : Factors x} (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ T b : ℝ,
      ∀ {p R : ℝ}, 0 ≤ p → 0 ≤ R → ∀ {a : Four → ℂ}, BorelWeight p a →
    let g := (L*b) • dilate L (amplitude c.hbar z)
    let q := freeFlight (L*T) g
    let U := x.J.trans x.energyMap
    let u := S.displacement g S.vac - S.vac
    let v := S.displacement q S.vac - S.vac
    let err := exitRun w (closingPulse c T z hz) L b x.o - x.o
    ∃ y, Graph (x.C.charge.mult (rareReturn_bandCharge L R a)) err y ∧
      ‖y‖ ≤ (1+R)^p * (C * (rareReturn_annularLog δ L)^4 * |b| * (1+|L*b|+|L*b|^2)
        + ‖U u - u‖ + ‖U v - v‖) := by
  obtain ⟨δ, hδ, C, hC, hwick⟩ := rareReturn_flight_wick_cost A hz
  let factor := |(-1 : ℝ) / c.hbar|
  have hf : 0 < factor := abs_pos.mpr (div_ne_zero (by norm_num) c.quantum.ne')
  refine ⟨δ, hδ, 2*C*factor, by positivity, fun {L} hL T b {p R} hp hR {a} ha => ?_⟩
  have hF : x.F = S.fock c.hbar := by rw [show x.F = x.θ.boundary.fock from rfl, hx]; rfl
  obtain ⟨Y, hY, hYn⟩ :=
    rareReturn_twoKick_energyBand_wick_bound hAssigned w A S B hx z hz T hL b hp hR
  have h₁ := hwick hL 0 b B
  have h₂ := hwick hL (L*T) b B
  rw [freeFlight_zero] at h₁
  refine rareReturn_physical_chargeBand_of_graph S hF hL ha ⟨Y, hY, hYn.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  apply add_le_add_left
  apply add_le_add_left
  calc
    _ ≤ ((C * rareReturn_annularLog δ L ^ 4 * |b| * (1 + |L*b| + |L*b|^2)) +
        (C * rareReturn_annularLog δ L ^ 4 * |b| * (1 + |L*b| + |L*b|^2))) * factor :=
      mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hf.le
    _ = _ := by dsimp [factor]; ring

end QG.Scalar.Fields
