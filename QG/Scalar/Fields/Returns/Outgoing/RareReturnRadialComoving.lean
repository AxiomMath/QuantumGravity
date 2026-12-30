import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialReduction
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! Comoving graph prices from the order-zero and homogeneous lab estimates. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering
open QG.Canonical
open private scaling_inverse_power_iff charge_energy_nonnegative
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

variable {c : Constants} {x : Realized c}

private theorem rareReturn_scaled_power_add {L e p : ℝ} (hL : 0 < L)
    (he : 0 ≤ e) (hp : 0 ≤ p) : (1 + L*e)^p ≤ 2^p * (1 + L^p * e^p) := by
  let z := L*e
  have hz : 0 ≤ z := mul_nonneg hL.le he
  have hm : 0 ≤ max 1 z := zero_le_one.trans (le_max_left _ _)
  have h₁ : 1 + z ≤ 2 * max 1 z := by
    have ha := le_max_left 1 z
    have hb := le_max_right 1 z
    linarith
  have h₂ : (max 1 z)^p ≤ 1 + z^p := by
    by_cases h : z ≤ 1
    · rw [max_eq_left h, Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hz _)
    · rw [max_eq_right (le_of_not_ge h)]
      exact le_add_of_nonneg_left zero_le_one
  calc
    _ ≤ (2 * max 1 z)^p := Real.rpow_le_rpow (by positivity) h₁ hp
    _ = 2^p * (max 1 z)^p := Real.mul_rpow (by norm_num) hm
    _ ≤ 2^p * (1 + z^p) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by rw [show z = L * e from rfl, Real.mul_rpow hL.le he]

/-- Inverse dilation converts separate unweighted and homogeneous lab-energy
bounds to the maximal shifted free-energy graph, uniformly in the scale. -/
theorem rareReturn_radial_comoving_of_homogeneous {H : Hilbert} (c : Constants)
    (S : Sectors H) {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) {v w : H.E}
    (hw : Graph ((S.fock c.hbar).energy.mult (radialFockEnergySymbol 0 p)) v w) :
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm v)
      (2^p * (‖v‖ + L^p * ‖w‖)) := by
  let F := S.fock c.hbar
  let h : ℝ → ℂ := radialFockEnergySymbol 0 p
  let m : Four → ℂ := fun a => powerSymbol p (L * a.1)
  let g : Four → ℂ := h ∘ Prod.fst
  have hh : Measurable h := radialFockEnergySymbol_measurable 0 p
  have hg : Measurable g := hh.comp measurable_fst
  have hm : Measurable m := (powerMeas _).comp (by fun_prop)
  have ht := transportMarginal (A := F.charge) (D := F.energy)
    (U := LinearIsometryEquiv.refl ℂ H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op H => T u) (F.totalEnergy s hs).symm)
  have hw' : Graph (F.charge.mult g) v w :=
    (marginalGraph _ measurable_fst hh _ _).mp ((transportGraph ht hh v w).mpr hw)
  have hy := graphAdd (measurable_const (a := (1 : ℂ))) (hg.const_smul ((L^p : ℝ) : ℂ))
    (graphConst F.charge v 1) (graphSmul hg hw' ((L^p : ℝ) : ℂ))
  obtain ⟨u, hu, hnu⟩ := graphOfDomination hm
    (measurable_const.add (hg.const_smul ((L^p : ℝ) : ℂ))) hy
    (show 0 ≤ (2 : ℝ)^p by positivity) (by
      filter_upwards [charge_energy_nonnegative c S v] with a ha
      have h₀ : 0 ≤ (1 + L * a.1)^p := by positivity
      have h₁ : 0 ≤ 1 + L^p * a.1^p := by positivity
      simp only [m, g, h, powerSymbol, radialFockEnergySymbol, zero_add,
        Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁]
      exact rareReturn_scaled_power_add hL ha hp)
  refine ⟨(S.scaling L).symm u, (scaling_inverse_power_iff c S hL p _ _).mpr hu, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  refine hnu.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (by positivity))
  rw [one_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ L^p)]

/-- The fixed-count supplier for the actual signed lower product. The homogeneous output
estimate retains the extra `h^p` from Volume I. -/
def RareReturnLowerFixedCount {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) (N : ℕ) (a h₀ C : ℝ) (b : ℕ) : Prop :=
  ∀ {h : ℝ}, 0 < h → h ≤ h₀ → ∀ {v : x.H.E}, boundedEnergy x h v → finiteCount x N v →
    ∀ U ∈ [R.low.apply, R.low.apply.symm],
      let d := U v - v
      let K := C * h * (1 + |Real.log h|)^b * ‖v‖
      ‖d‖ ≤ K ∧ ∃ w, Graph (x.F.energy.mult (radialFockEnergySymbol 0 a)) d w ∧
        ‖w‖ ≤ h^a * K

/-- With the lower fixed-count estimate, an input of comoving ceiling `D`
incurs only `2^a * (1+D^a)` in converting its lab defect to the comoving graph.
Both signs apply to the installed factor and the same physical input. -/
theorem rareReturn_radial_fixedCount_comoving {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N b : ℕ} {a h₀ C L D : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hD : 0 < D)
    (h₀B : h₀ < c.mass * R.M.B) (hcut : D/L ≤ h₀)
    (hRate : RareReturnLowerFixedCount R N a h₀ C b) {v : x.H.E}
    (hvE : boundedEnergy x (D/L) v) (hvN : finiteCount x N v)
    (inv : Bool) :
    let U := if inv then f.radial.symm else f.radial
    x.F.energy.graphBound a ((x.F.scaling L).symm (U v - v))
      ((2^a * (1 + D^a) * C * D * (1 + |Real.log (D/L)|)^b * ‖v‖) / L) := by
  let U := if inv then f.radial.symm else f.radial
  let V := if inv then R.low.apply.symm else R.low.apply
  have hproj : x.F.energy.P (Iio (c.mass * R.M.B)) v = v := by
    have hmul : x.F.energy.P (Iio (c.mass * R.M.B)) * x.F.energy.P (Iic (D/L)) =
        x.F.energy.P (Iic (D/L)) := by
      rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iic,
        inter_eq_right.mpr (fun _ he => he.trans_lt (hcut.trans_lt h₀B))]
    have h := congrArg (fun P : Op x.H => P v) hmul
    change x.F.energy.P (Iio (c.mass * R.M.B)) (x.F.energy.P (Iic (D/L)) v) =
      x.F.energy.P (Iic (D/L)) v at h
    rwa [hvE] at h
  have hUV : U v = V v := by
    cases inv
    · exact rareReturn_radial_eq_lower R hproj
    · exact rareReturn_radial_symm_eq_lower R hproj
  have hV : V ∈ [R.low.apply, R.low.apply.symm] := by cases inv <;> simp [V]
  obtain ⟨hn, w, hw, hnw⟩ := hRate (div_pos hD hL) hcut hvE hvN V hV
  change x.F.energy.graphBound a ((x.F.scaling L).symm (U v - v)) _
  rw [hUV]
  rw [hF] at hw ⊢
  obtain ⟨z, hz, hnz⟩ := rareReturn_radial_comoving_of_homogeneous c S hL ha hw
  refine ⟨z, hz, hnz.trans ?_⟩
  have hpow : L^a * (D/L)^a = D^a := by
    rw [← Real.mul_rpow hL.le (div_nonneg hD.le hL.le), mul_div_cancel₀ _ hL.ne']
  let K := C * (D / L) * (1 + |Real.log (D / L)|)^b * ‖v‖
  calc
    _ ≤ 2^a * (K + L^a * ((D/L)^a * K)) :=
      mul_le_mul_of_nonneg_left (add_le_add hn (mul_le_mul_of_nonneg_left hnw (by positivity))) (by positivity)
    _ = _ := by rw [← mul_assoc (L^a), hpow]; dsimp only [K]; ring

end QG.Scalar.Fields
