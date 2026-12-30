import QG.Scalar.Measurements.Area.Enclosures.Enclosure
import QG.Scalar.Measurements.Area.Enclosures.FixedGraph
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeBudget
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeVacuumState

/-! The finite fixed-scale tail on the actual transported interval. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Physical

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H H' : Harmonics} {I I' : Band}

/-- The logarithmic tail estimate for the physical comparison column. Its
constant is chosen before the cutoff and the test column. -/
theorem interval_roughCost (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    {factors : Factors x} (hAssigned : Assigned x factors) :
    ∃ C ≥ (0 : ℝ), ∀ {L R : ℝ}, 0 < L → 1 ≤ R → L * shearRadius a ≤ R →
      ∀ (species : Set Species),
      (∀ Y, chosen species Y → smoothList Y I.range →
        unitaryOp (x.F.D (B.test Y)) ∈
          generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R))) →
      ∀ Y, chosen species Y → smoothList Y I.range →
      ∀ {v y : x.H.E}, Graph ((enclosureBudgetSpectrum x.F R).power (1/2)) v y →
      let N := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
      (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
        (u⁻¹ * areaPrimalColumn N u⁻¹ v (column w B L Y) x.F.o)) ≤
        ENNReal.ofReal (2 * (Real.log 2 * ‖v‖ ^ 2 +
          (Real.log 3 + C / 2) * (‖y‖ ^ 2 - ‖v‖ ^ 2))) := by
  obtain ⟨C, hC, hRough⟩ := physical_enlarged_rough_cost_of_naturalCone B' t
  refine ⟨C, hC, ?_⟩
  intro L R hL hR hWidth species hOrd Y hY hs v y hy N
  let T := intervalTransport x L
  let U := (T.trans (w.W (dilate L (B.test Y)))).trans T.symm
  have hU : unitaryOp U = pullOp T (intervalRead w B L Y) := by
    ext q
    rfl
  let G := screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)
  have hMem : unitaryOp U ∈ generated G := by
    rw [hU]
    exact intervalRead_enlarged w B B' t a S b hBoundary hL hWidth hs (hOrd Y hY hs)
  have hF := fock_eq a S b hBoundary
  have hf : Amplitude (B.test Y) := (B.finite Y hs).1
  have hCol : column w B L Y = U x.F.o := by
    rw [column_eq w B hL hs hAssigned a S b hBoundary]
    change _ = (x.F.scaling L).symm (x.J.symm (w.W (dilate L (B.test Y))
      (x.J (x.F.scaling L x.F.o))))
    rw [field_action x a S b hBoundary w (dilate_valid hL hf),
      x.J.symm_apply_apply, hF]
    change _ = (S.scaling L).symm (a.W S b (dilate L (B.test Y)) (S.scaling L S.vac))
    rw [S.scaling_vac hL]
  have hNorm : ‖column w B L Y‖ = 1 := by
    rw [hCol, U.norm_map, hF]
    exact S.vac_norm
  have hPolar : RelativePolarOnEnclosure x.F
      (physical_enlargedStandard B' t R hR).toClosedSubmodule (column w B L Y) := by
    rw [hCol]
    exact relativePolarOnEnclosure_of_vacuum_state x.F _ _
      (unitary_algebra_commutant_state U hMem x.F.o)
  have hZero : 0 ∈ N := by
    refine ⟨0, ?_, ?_⟩
    · intro A _
      exact Commute.zero_left A
    · simp [pullOp]
  have hN := intervalAlgebra_enlarged w B B' t a S b hBoundary hL hWidth species hOrd
  exact hRough R hR _ hNorm hPolar N hZero hN hy

/-- Each smooth physical read has finite tail cost at every positive
scale, including scales below one. -/
theorem interval_roughCost_finite (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    {L R : ℝ} (hL : 0 < L) (hR : 1 ≤ R) (hWidth : L * shearRadius a ≤ R)
    (species : Set Species)
    (hOrd : ∀ Y, chosen species Y → smoothList Y I.range →
      unitaryOp (x.F.D (B.test Y)) ∈
        generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R)))
    {Y : Profile} (hY : chosen species Y) (hs : smoothList Y I.range) :
    let N := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
    (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
      (u⁻¹ * areaPrimalColumn N u⁻¹ (column w B L Y) (column w B L Y) x.F.o)) < ⊤ := by
  obtain ⟨y, hy⟩ := column_enlargedHalf w B hL hR hs hAssigned a S b hBoundary
  obtain ⟨C, hC, hCost⟩ := interval_roughCost w B B' t a S b hBoundary hAssigned
  exact (hCost hL hR hWidth species hOrd Y hY hs hy).trans_lt ENNReal.ofReal_lt_top

private theorem norm_le_enclosurePrice {K : Hilbert} {h R : ℝ} (F : Fock K h) (hR : 0 ≤ R)
    {v y : K.E} (hy : Graph ((enclosureBudgetSpectrum F R).power (1/2)) v y) : ‖v‖ ≤ ‖y‖ := by
  let S := QG.Scalar.Geometry.NativeCoherentAnalytic.sectors F
  obtain ⟨z, hz, hNz⟩ := shellGraph_of_domination S (shellEnergy 1 R) (shellEnergy 1 R)
    (measurable_const (a := (1 : ℂ))) (powerMeas (1/2)) zero_le_one (C := 1) (by
      intro n k
      have hPos : 0 ≤ (shellEnergy 1 R).value n k := by
        change 0 ≤ ∑ j : Fin n, (1 * ‖k j‖ + R)
        positivity
      rw [norm_one, one_mul, powerSymbol, ← Real.sqrt_eq_rpow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right hPos))) hy
  have hv : Graph ((enclosureBudgetSpectrum F R).mult (fun _ => (1 : ℂ))) v v := by
    simpa only [one_smul] using graphConst (enclosureBudgetSpectrum F R) v (1 : ℂ)
  have hEq : z = v := graphUnique hz hv
  simpa only [hEq, one_mul] using hNz

/-- The integrated enlarged tail of an admitted defect costs at most
the squared column rate times the cutoff, at every L at least one. -/
theorem interval_roughCost_defect (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (species : Set Species) {Y : Profile} (hY : chosen species Y) (hAdmit : B.Admitted Y) :
    ∃ C > (0 : ℝ), ∀ L ≥ 1, let R := max 1 (L * shearRadius a)
      (∀ Z, chosen species Z → smoothList Z I.range →
        unitaryOp (x.F.D (B.test Z)) ∈
          generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R))) →
      let N := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
      let v := column w B L Y - x.F.D (B.test Y) x.F.o
      (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
        (u⁻¹ * areaPrimalColumn N u⁻¹ v (column w B L Y) x.F.o)) ≤
        ENNReal.ofReal (C * (1 + Real.log L)^5 / L) := by
  obtain ⟨D, hD, hDef⟩ := column_enlargedDefect w B hAdmit hAssigned a S b hBoundary
  obtain ⟨A, hA, hCost⟩ := interval_roughCost w B B' t a S b hBoundary hAssigned
  let K := 2 * (Real.log 2 + Real.log 3 + A/2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*D, mul_pos hK hD, ?_⟩
  intro L hL R hOrd N v
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨y, hy, hNy⟩ := hDef L hL
  apply (hCost (zero_lt_one.trans_le hL) hR (le_max_right _ _) species hOrd Y hY hAdmit.1 hy).trans
  apply ENNReal.ofReal_le_ofReal
  have hNv : ‖v‖^2 ≤ ‖y‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_enclosurePrice x.F (zero_le_one.trans hR) hy) 2
  calc
    _ ≤ K * ‖y‖^2 := by
      dsimp [K]
      nlinarith only [mul_le_mul_of_nonneg_left hNv h2.le, hA, h3,
        mul_nonneg (by positivity : 0 ≤ Real.log 3 + A/2) (sq_nonneg ‖v‖)]
    _ ≤ K * (D * (1 + Real.log L)^5 / L) := mul_le_mul_of_nonneg_left hNy hK.le
    _ = K * D * (1 + Real.log L)^5 / L := by ring

end QG.Scalar.Measurements.Area.Physical
