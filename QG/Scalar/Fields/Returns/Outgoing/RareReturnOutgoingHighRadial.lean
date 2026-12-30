import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighNumber

/-! Applied lower and upper radial columns on the installed high incident word. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Scattering QG.Spectral

open private markedEnergyOccupation_cut_support from QG.Scalar.Fields.Operators.MarkedNumberSaving
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

/-- The strict lower radial estimate supplies the high-occupation gain below the radial
splice edge, on the same vector and its actual free energy image. Only its Hilbert-order
clause is needed here. -/
theorem rareReturn_outgoing_high_lower_radial_gain
    (R : RadialProduct.Data pack collision factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {d B loss K : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hEdge : 0 < c.mass*R.M.B)
    (hLoss : 0 ≤ loss) (hLoss' : loss ≤ 3) (hK : 0 ≤ K) (j : ℕ)
    (hGain : ∀ {v z : x.H.E}, x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun q => ((q.1^(3-loss)/(1+q.2)^(3+j) : ℝ) : ℂ))) v z →
      let T := coarseFreeEnergy x (c.mass*R.M.B/32)
      ‖R.low.apply.symm (T (R.low.apply v)) - T v‖ ≤ K*‖z‖)
    {v y : x.H.E} (hHigh : x.F.energy.P (Ioi d) v = v)
    (hLower : x.F.energy.P (Iio (c.mass*R.M.B)) v = v)
    (hSoft : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < c.hbar * ‖k i‖) → S.wave n v k = 0)
    (hy : Graph x.F.energy.operator v y) :
    ∃ e, Graph x.F.energy.operator (factors.radial v) (factors.radial y + e) ∧
      ‖e‖ ≤ K*((max 1 B)^3*(B/d)^j*‖v‖) := by
  let M := (markedEnergyOccupation c.hbar).spectral S
  let F (q : ℝ × ℝ) : ℂ := ((q.1^(3-loss)/(1+q.2)^(3+j) : ℝ) : ℂ)
  have hv : (S.fock c.hbar).energy.P (Ioi d) v = v := by rwa [← hF]
  obtain ⟨z, hz, hzN⟩ := rareReturn_outgoing_high_marked_number S c.quantum.le hB hd 3 j hSoft
  rw [hv] at hz hzN
  have hFm : Measurable F := by dsimp only [F]; fun_prop
  have hGm : Measurable (markedNumberSavingSymbol 3 (3+j)) := by
    unfold markedNumberSavingSymbol
    fun_prop
  have hPrice : ∀ᵐ q ∂M.law v, ‖F q‖ ≤ 1*‖markedNumberSavingSymbol 3 (3+j) q‖ := by
    filter_upwards [markedEnergyOccupation_cut_support S c.quantum.le hSoft] with q ⟨he, hn, _⟩
    have hNum : q.1^(3-loss) ≤ (1+q.1)^3 := by
      calc
        _ ≤ (1+q.1)^(3-loss) := Real.rpow_le_rpow he (by linarith) (by linarith)
        _ ≤ (1+q.1)^(3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = _ := Real.rpow_natCast _ 3
    simp only [F, markedNumberSavingSymbol, Complex.norm_real, Real.norm_of_nonneg
      (show 0 ≤ q.1^(3-loss)/(1+q.2)^(3+j) by positivity), Real.norm_of_nonneg
      (show 0 ≤ (1+q.1)^3/(1+q.2)^(3+j) by positivity), one_mul]
    exact div_le_div_of_nonneg_right hNum (by positivity)
  obtain ⟨a, ha, haN⟩ := graphOfDomination hFm hGm hz zero_le_one hPrice
  have hBound := hGain hLower ha
  obtain ⟨hY, hRadial, _⟩ := rareReturn_closing_radial_lower_column R hEdge hLower
  let k := R.low.apply.symm (coarseFreeEnergy x (c.mass*R.M.B/32) (R.low.apply v)) -
    coarseFreeEnergy x (c.mass*R.M.B/32) v
  have hTransport : Transported (Witness.carriedPVM factors.radial.symm x.F.energy).spectral
      x.F.energy factors.radial := by
    simpa only [LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried factors.radial.symm x.F.energy)
  have hGraph := (transportGraph hTransport freqMeas _ _).mp hRadial
  change Graph x.F.energy.operator (factors.radial v)
    (factors.radial (coarseFreeEnergy x (c.mass*R.M.B/32) v + k)) at hGraph
  rw [map_add, graphUnique hY hy] at hGraph
  refine ⟨factors.radial k, hGraph, ?_⟩
  rw [factors.radial.norm_map]
  rw [one_mul] at haN
  exact hBound.trans (mul_le_mul_of_nonneg_left (haN.trans hzN) hK)

/-- The full installed high column can be assembled from the exact
pre-radial word and its two projected radial defects. The radial edge is
split after that word, so upper or lower support is never presumed to
survive the preceding factors. -/
theorem rareReturn_outgoing_installed_of_radial_split
    (R : RadialProduct.Data pack collision factors) (hA : Assigned x factors)
    {v y ePre : x.H.E} {Klo Khi : ℝ} :
    let E := x.F.energy
    let U := x.J.trans x.energyMap
    let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement).trans factors.regular)
    let lo := E.P (Iio (c.mass*R.M.B))
    let hi := E.P (Ici (c.mass*R.M.B))
    let r := V y + ePre
    Graph E.operator (V v) r →
    (Graph E.operator (lo (V v)) (lo r) →
      ∃ e, Graph E.operator (factors.radial (lo (V v))) (factors.radial (lo r) + e) ∧ ‖e‖ ≤ Klo) →
    (Graph E.operator (hi (V v)) (hi r) →
      ∃ e, Graph E.operator (factors.radial (hi (V v))) (factors.radial (hi r) + e) ∧ ‖e‖ ≤ Khi) →
    ∃ e, Graph E.operator (U v) (U y + e) ∧ ‖e‖ ≤ ‖ePre‖ + Klo + Khi := by
  intro E U V lo hi r hPre hLo hHi
  have hU (a : x.H.E) : U a = factors.radial (V a) :=
    rareReturn_assigned_energy_order hA a
  obtain ⟨el, hGL, hel⟩ := hLo (projectionGraph measurableSet_Iio freqMeas hPre)
  obtain ⟨eh, hGH, heh⟩ := hHi (projectionGraph measurableSet_Ici freqMeas hPre)
  have hSplit (a : x.H.E) : lo a + hi a = a := by
    simpa only [lo, hi, compl_Iio] using response_projection_complement
      (x := x) (Iio (c.mass*R.M.B)) measurableSet_Iio a
  have hGraph := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hGL) (graphMem.mp hGH))
  have hInput : factors.radial (lo (V v)) + factors.radial (hi (V v)) = U v := by
    rw [← map_add, hSplit, hU]
  have hImage : factors.radial (lo r) + el + (factors.radial (hi r) + eh) =
      U y + (factors.radial ePre + el + eh) := by
    calc
      _ = (factors.radial (lo r) + factors.radial (hi r)) + (el + eh) := by abel
      _ = factors.radial r + (el + eh) := by rw [← map_add, hSplit]
      _ = _ := by rw [hU, show r = V y + ePre from rfl, map_add]; abel
  rw [hInput, hImage] at hGraph
  refine ⟨factors.radial ePre + el + eh, hGraph, ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) heh)
  rw [factors.radial.norm_map]
  exact add_le_add_right hel _

end QG.Scalar.Fields
