import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicLateColourGraph
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Fields.Probes.Moments.ResponseHighSlope

/-! Incident shifted free-energy powers under the two signed physical colours. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private scaling_inverse_power_iff charge_energy_nonnegative from
  QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

private def responseColour_scaledSymbol (L p : ℝ) (a : Four) : ℂ :=
  ((|L * a.1| ^ p : ℝ) : ℂ)

private theorem responseColour_scaledSymbol_measurable (L p : ℝ) :
    Measurable (responseColour_scaledSymbol L p) := by
  unfold responseColour_scaledSymbol
  fun_prop

private theorem responseColour_scaled_homogeneous {H : Hilbert} (c : Constants) (S : Sectors H)
    {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (u v : H.E) :
    Graph ((S.fock c.hbar).charge.mult (responseColour_scaledSymbol L p)) u ((L ^ p : ℝ) • v) ↔
      Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol p 0)) u v := by
  rw [S.charge_graph (responseColour_scaledSymbol_measurable L p),
    wickVertexDyadic_jointGraph_sector S c.quantum.le hp le_rfl]
  have hLp : (L ^ p : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  apply forall_congr'
  intro n
  apply eventually_congr
  filter_upwards [S.wave_smul n (↑(L ^ p) : ℂ) v] with k hk
  have he := (norm_nonneg (freeTotal c.hbar k).2).trans (freeTotal_mem_cone c.quantum.le k)
  rw [← Complex.coe_smul, hk, responseColour_scaledSymbol, abs_of_nonneg (mul_nonneg hL.le he), Real.mul_rpow hL.le he,
    Real.rpow_zero, mul_one, Complex.ofReal_mul, mul_smul]
  exact smul_right_inj (Complex.ofReal_ne_zero.mpr hLp)

private theorem responseColour_shifted_domination {L p e : ℝ} (hL : 0 < L) (hp : 0 ≤ p)
    (he : 0 ≤ e) : (1 + L * e) ^ p ≤ 2 ^ p * (1 + |L * e| ^ p) := by
  let s := L * e
  have hs : 0 ≤ s := mul_nonneg hL.le he
  change (1 + s) ^ p ≤ _
  rw [show L * e = s from rfl, abs_of_nonneg hs]
  by_cases h : s ≤ 1
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : 1 + s ≤ 2) hp).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg hs _)))
  · calc
      (1 + s) ^ p ≤ (2 * s) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * s ^ p := Real.mul_rpow (by norm_num) hs
      _ ≤ 2 ^ p * (1 + s ^ p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The exact dilation of either ordered colour product preserves the shifted
free-energy graph on incident vectors. The estimate uses the same exponent on
both ends and is uniform in the dilation. In particular the slope and response
orders `23/15` and `46/15` need no extra number moment at this stage. -/
theorem wickVertexDyadic_orderedColour_incidentPower {H : Hilbert} (c : Constants) (S : Sectors H)
    (U V : Unitary H H) {L p a b : ℝ} (hL : 0 < L) (hp : 0 ≤ p)
    (hU : ∀ {x y : H.E},
      Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol p 0)) x y →
      ∃ z, Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol p 0)) (U x) z ∧ ‖z‖ ≤ Real.exp a * ‖y‖)
    (hV : ∀ {x y : H.E},
      Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol p 0)) x y →
      ∃ z, Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol p 0)) (V x) z ∧ ‖z‖ ≤ Real.exp b * ‖y‖)
    {u w : H.E} (hu : Graph ((S.fock c.hbar).energy.power p) u w) :
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm (V (U (S.scaling L u))))
      (2 ^ p * (1 + Real.exp (a + b)) * ‖w‖) := by
  let R := S.scaling L
  let A := (S.fock c.hbar).charge
  let g := responseColour_scaledSymbol L p
  let f := fun a : Four => powerSymbol p (L * a.1)
  have hf : Measurable f := (powerMeas _).comp (by fun_prop)
  have hg : Measurable g := responseColour_scaledSymbol_measurable L p
  have hStart : Graph (A.mult f) (R u) (R w) :=
    (scaling_inverse_power_iff c S hL p _ _).mp (by simpa only [R, LinearIsometryEquiv.symm_apply_apply] using hu)
  obtain ⟨y, hy, hyn⟩ := graphOfDomination hg hf hStart zero_le_one
    ((charge_energy_nonnegative c S (R u)).mono fun x hx => by
      have he := mul_nonneg hL.le hx
      simp only [g, f, responseColour_scaledSymbol, abs_of_nonneg he, powerSymbol,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + L*x.1) _), one_mul]
      exact Real.rpow_le_rpow he (by linarith) hp)
  have hLp : 0 < (L ^ p : ℝ) := Real.rpow_pos_of_pos hL _
  have hInv : (L ^ p : ℝ) • ((L ^ p)⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hLp.ne', one_smul]
  have hY := (responseColour_scaled_homogeneous c S hL hp (R u) ((L ^ p)⁻¹ • y)).mp
    (by rwa [hInv])
  obtain ⟨z, hz, hzn⟩ := wickVertexDyadic_orderedColour_graph _ U V a b hU hV hY
  let v := V (U (R u))
  have hZ := (responseColour_scaled_homogeneous c S hL hp v z).mpr hz
  have hScaled : ‖(L ^ p : ℝ) • z‖ ≤ Real.exp (a+b) * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hLp.le]
    calc
      _ ≤ L ^ p * (Real.exp (a+b) * ‖((L ^ p : ℝ)⁻¹) • y‖) :=
        mul_le_mul_of_nonneg_left hzn hLp.le
      _ = Real.exp (a+b) * ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLp.le)]
        rw [show L ^ p * (Real.exp (a+b) * ((L ^ p)⁻¹ * ‖y‖)) =
          (L ^ p * (L ^ p)⁻¹) * (Real.exp (a+b) * ‖y‖) by ring,
          mul_inv_cancel₀ hLp.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [R, LinearIsometryEquiv.norm_map, one_mul] using hyn)
        (Real.exp_nonneg _)
  have hBoth : Graph (A.mult (g + fun _ => (1 : ℂ))) v ((L ^ p : ℝ) • z + v) :=
    graphAdd hg (measurable_const) hZ (by simpa only [one_smul] using graphConst A v 1)
  obtain ⟨z', hz', hzn'⟩ := graphOfDomination hf (hg.add measurable_const) hBoth
    (by positivity : 0 ≤ (2 : ℝ)^p) ((charge_energy_nonnegative c S v).mono fun x hx => by
      simp only [f, g, Pi.add_apply, responseColour_scaledSymbol, powerSymbol, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + L*x.1) _),
        add_comm (|L*x.1| ^ p) 1, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + |L*x.1| ^ p)]
      exact responseColour_shifted_domination hL hp hx)
  have hNorm := powerExpansive (S.energyScale c.quantum).nonnegative hp hu
  refine ⟨R.symm z', (scaling_inverse_power_iff c S hL p _ _).mpr hz', ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  refine hzn'.trans ?_
  have hv : ‖v‖ = ‖u‖ := by simp only [v, R, LinearIsometryEquiv.norm_map]
  calc
    _ ≤ 2 ^ p * (Real.exp (a+b) * ‖w‖ + ‖w‖) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add hScaled (hv ▸ hNorm))) (by positivity)
    _ = _ := by ring

/-- The same colour propagation on a high incident band retains the full
`L^(-p)` laboratory gain in the slope estimate. The input is restricted before
rotation, and the output is measured in the exact laboratory power graph. -/
theorem wickVertexDyadic_orderedColour_highIncidentPower {H : Hilbert} (c : Constants) (S : Sectors H)
    (U V : Unitary H H) {L p q a b : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hU : ∀ {x y : H.E},
      Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol q 0)) x y →
      ∃ z, Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol q 0)) (U x) z ∧ ‖z‖ ≤ Real.exp a * ‖y‖)
    (hV : ∀ {x y : H.E},
      Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol q 0)) x y →
      ∃ z, Graph (((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol q 0)) (V x) z ∧ ‖z‖ ≤ Real.exp b * ‖y‖)
    {u w : H.E} (hBand : ∀ᵐ e ∂(S.fock c.hbar).energy.law u, L ≤ e)
    (hu : Graph ((S.fock c.hbar).energy.power p) u w) :
    (S.fock c.hbar).energy.graphBound q (V (U (S.scaling L u)))
      ((2 ^ q * (1 + Real.exp (a + b))) * (2 ^ q * L ^ (-p)) * ‖w‖) := by
  obtain ⟨y, hy, hyn⟩ := response_highBand_scaling c S hL hq hqp hBand hu
  have hOne (x : H.E) : (S.scaling 1).symm x = x :=
    (S.scaling 1).injective (by rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_one])
  obtain ⟨z, hz, hzn⟩ := wickVertexDyadic_orderedColour_incidentPower c S U V one_pos hq hU hV hy
  rw [S.scaling_one, hOne] at hz
  refine ⟨z, hz, hzn.trans ?_⟩
  rw [mul_assoc (2 ^ q * (1 + Real.exp (a + b)))]
  exact mul_le_mul_of_nonneg_left hyn (by positivity)

private theorem responseColour_inverseScaling_energy {H : Hilbert} (c : Constants) (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (u w : H.E) :
    Graph (S.fock c.hbar).energy.operator ((S.scaling L).symm u) ((L : ℂ) • (S.scaling L).symm w) ↔
      Graph (S.fock c.hbar).energy.operator u w := by
  let A := (S.fock c.hbar).charge
  let E := (S.fock c.hbar).energy
  let q : Four → ℝ := fun a => L * a.1
  have hq : Measurable q := by dsimp [q]; fun_prop
  let B := (marginal A hq).spectral
  have hLaw (v : H.E) : E.law ((S.scaling L).symm v) = B.law v := by
    change (A.law ((S.scaling L).symm v)).map Prod.fst = (A.law v).map q
    rw [← scaled_charge_law c S hL, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hMeasured : Measurable (fun e : ℝ => ((L * e : ℝ) : ℂ)) := by fun_prop
  have hSym : freq ∘ q = (fun e : ℝ => ((L * e : ℝ) : ℂ)) ∘ Prod.fst := rfl
  rw [← map_smul]
  change Graph (E.mult freq) ((S.scaling L).symm u) ((S.scaling L).symm ((L : ℂ) • w)) ↔ _
  exact ((transferGraph hLaw freqMeas u ((L : ℂ) • w)).symm.trans
    (marginalGraph A hq freqMeas _ _)).trans (hSym ▸
      ((marginalGraph A measurable_fst hMeasured _ _).symm.trans (scaledGraph E hL.ne' u w)))


/-- The relative applied first-energy cost of the two signed colours is
unchanged in the incident coordinates. In particular the later-stage small
constant survives conjugation at every positive dilation. -/
theorem wickVertexDyadic_orderedColour_incidentAppliedEnergy {H : Hilbert}
    (c : Constants) (S : Sectors H) (U V : Unitary H H) {L a b : ℝ} (hL : 0 < L) (hb : 0 ≤ b)
    (hU : ∀ {x y : H.E}, Graph (S.fock c.hbar).energy.operator x y →
      ∃ z, Graph (S.fock c.hbar).energy.operator (U x) z ∧ ‖z-U y‖ ≤ (Real.exp a-1)*‖y‖)
    (hV : ∀ {x y : H.E}, Graph (S.fock c.hbar).energy.operator x y →
      ∃ z, Graph (S.fock c.hbar).energy.operator (V x) z ∧ ‖z-V y‖ ≤ (Real.exp b-1)*‖y‖)
    {u w : H.E} (hu : Graph (S.fock c.hbar).energy.operator u w) :
    let R := S.scaling L
    ∃ z, Graph (S.fock c.hbar).energy.operator (R.symm (V (U (R u)))) z ∧
      ‖z - R.symm (V (U (R w)))‖ ≤ (Real.exp (a+b)-1)*‖w‖ := by
  let R := S.scaling L
  let y := (L : ℂ)⁻¹ • R w
  have hLY : (L : ℂ) • y = R w := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_smul]
  have hy : Graph (S.fock c.hbar).energy.operator (R u) y := by
    apply (responseColour_inverseScaling_energy c S hL _ _).mp
    rwa [← map_smul, hLY, R.symm_apply_apply, R.symm_apply_apply]
  obtain ⟨k, hk, hkn⟩ := wickVertexDyadic_orderedColour_applied _ U V hb hU hV hy
  refine ⟨(L : ℂ) • R.symm k, (responseColour_inverseScaling_energy c S hL _ _).mpr hk, ?_⟩
  change ‖(L : ℂ) • R.symm k - R.symm (V (U (R w)))‖ ≤ _
  rw [← hLY, map_smul, map_smul, map_smul, ← smul_sub, ← map_sub, norm_smul,
    R.symm.norm_map, Complex.norm_real, Real.norm_of_nonneg hL.le]
  refine (mul_le_mul_of_nonneg_left hkn hL.le).trans_eq ?_
  rw [mul_left_comm, ← Real.norm_of_nonneg hL.le, ← Complex.norm_real, ← norm_smul, hLY, R.norm_map]

end QG.Scalar.Fields
