import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearDerivative
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalInstalled
import QG.Scalar.Fields.Returns.Closing.RareReturnInstalledFactors

/-! Isolate the prices of installing the regular product and its surrounding maps. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private colourPrefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

variable {c : Constants} {x : Realized c}

private theorem gapOpening_add_prices {S : Spectrum x.H} {p L C K : ℝ}
    {u v : x.H.E} (hu : S.graphBound p u (C/L)) (hv : S.graphBound p v (K/L)) :
    S.graphBound p (u+v) ((C+K)/L) := by
  obtain ⟨a, ha, hna⟩ := hu
  obtain ⟨b, hb, hnb⟩ := hv
  exact ⟨a+b, graphMem.mpr ((S.power p).graph.add_mem (graphMem.mp ha) (graphMem.mp hb)),
    (norm_add_le _ _).trans ((add_le_add hna hnb).trans_eq (add_div _ _ _).symm)⟩

/-- At one kick date the count-compressed ordered product has the exact
filtered gap leading vector. The finite-strength Stone price and the
price of installing the product among the actual factors simply add. -/
theorem rareReturn_gapNonlinear_install_opening (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (factors : Factors x) (hAssigned : Assigned x factors)
    (hLow : Canonical.NewSupports factors)
    (cut : ShearCut) (D : RareGapCut) {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    {g : Amp} (hg : ∀ᵐ k ∂volume, g k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    (N : ℕ) (hN : L/r ≤ cutDyad D.first N)
    {a v : x.H.E} (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L g))
    (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D L) g)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0)
    (U : Fin 2 → ℝ → Unitary x.H x.H) {p M C : ℝ} :
    let P i := rareReturn_orderedRaise S 1
      (rareReturn_ordered_physicalOpening S c cut D (colourPrefix D i N)) a
    let X := U 1 1 (U 0 1 a)
    let J := (x.F.scaling L).symm
    x.F.energy.graphBound p (J (X - a - (P 0 + P 1))) (M/L) →
    x.F.energy.graphBound p (J (factors.radial (factors.regular (factors.placement a)) - X)) (C/L) →
    x.F.energy.graphBound p (rareReturn_mapDefect x L a - v) ((C+M)/L) := by
  intro P X J hOrders hInstall
  have hP : J (P 0 + P 1) = v := by
    simpa only [J, P, hF, Sectors.fock] using
      rareReturn_gapNonlinear_prefix_eq S c cut D hL hr hR hg N hN ha ha₀ hv hv₀
  have hlow : ∀ n, 2 < n → S.wave n a =ᵐ[volume] 0 :=
    fun n hn => ha₀ n (by omega)
  have he : rareReturn_mapDefect x L a - v =
      J (factors.radial (factors.regular (factors.placement a)) - X) +
        J (X - a - (P 0 + P 1)) := by
    rw [rareReturn_low_map_defect S hF hAssigned hLow L hlow]
    change J (factors.radial (factors.regular (factors.placement a)) - a) - v = _
    simp only [map_sub, hP]
    abel
  rw [he]
  exact gapOpening_add_prices hInstall hOrders

/-- A graph price at each respective kick date adds after the signed free
flight. The estimate uses the same two physical map defects. -/
theorem rareReturn_gapNonlinear_shear_defects (T : ℝ) {L p C K : ℝ} {a b : x.H.E}
    (ha : x.F.energy.graphBound p (rareReturn_mapDefect x L a) (C/L))
    (hb : x.F.energy.graphBound p (rareReturn_mapDefect x L b) (K/L)) :
    x.F.energy.graphBound p (rareReturn_twoKickMapDefect x L T a b) ((C+K)/L) := by
  have ha' : x.F.energy.graphBound p (x.F.free T (rareReturn_mapDefect x L a)) (C/L) := by
    obtain ⟨u, hu, hn⟩ := ha
    refine ⟨x.F.free T u, boundedPreserves (powerMeas p) (forwardBB c.hbar T) hu, ?_⟩
    rw [← translations_time x.F T, LinearIsometryEquiv.norm_map]
    exact hn
  exact gapOpening_add_prices ha' hb

end QG.Scalar.Fields
