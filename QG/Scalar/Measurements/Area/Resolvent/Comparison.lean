import QG.Scalar.Measurements.Area.Resolvent.PhysicalTrial
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

/-! Physical central resolvent columns on the assigned field and the selected interval. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private primalKernel from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial
open private primalTailConstant primalTailConstant_pos from QG.Scalar.Measurements.Area.Resolvent.Kernel
open private actual_weyl_continuous actual_inverse_continuous
  from QG.Scalar.Measurements.Area.Resolvent.Transfer
open private physical_inverse_continuous from QG.Scalar.Measurements.Area.Resolvent.PhysicalTrial
open private dilated_const_sub from QG.Scalar.Measurements.Area.Resolvent.WeylBudget
open private generated_adjoint_mem from QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

set_option maxHeartbeats 1500000 in
/-- Central physical primal and dual columns at reciprocal cutoff, uniformly in
the positive resolvent parameter after the indicated dual kernel weights.
The ordinary trials are the carried trials used by the joint Gram comparison. -/
theorem physicalCentral_trial_comparison (w : Field x) (B : FlatInverse e H I) (S : Set Species)
    (A : Shear c) (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary T b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    {Y : Profile} (hYS : chosen S Y) (hY : smoothList Y I.range)
    (f h : ℝ → Amp) (hf : OrbitBounds c f) (hh : OrbitBounds c h)
    (hfI : ∀ L : ℝ, 0 < L → ∀ r,
      unitaryOp (w.W (dilate L (f r))) ∈ intervalAlgebra w B S L)
    (hhE : ∀ r Z, chosen S Z → smoothList Z I.range → (pairAmp (h r) (B.test Z)).im = 0) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
      ∀ᶠ L in atTop, 1 ≤ L ∧ ∀ (hL : 0 < L) (s : ℝ), 0 < s →
        let g := B.test Y
        let v := w.W (dilate L g) x.o
        let v₀ := areaOrdinaryWeyl (x := x) x.J (dilate L g) x.o
        let X := physicalPrimalOrbitTrial w g f hf L hL s
        let X₀ := ordinaryPrimalOrbitZ x.J (dilate L g) (fun r => dilate L (f r))
          (fun r => dilate_valid hL (hf.valid r)) (dilated_amp_continuous hL hf.valid hf.continuous)
          s L⁻¹ (inv_pos.mpr hL) * (unitaryOp (areaOrdinaryWeyl (x := x) x.J (dilate L g))).adjoint
        let Q := physicalDualOrbitTrial w h hh L hL s
        let Q₀ := ordinaryDualOrbitTrial x.J (fun r => dilate L (h r))
          (fun r => dilate_valid hL (hh.valid r)) (dilated_amp_continuous hL hh.valid hh.continuous) s
        let ε := C * L ^ (-γ)
        X ∈ intervalAlgebra w B S L ∧ Q ∈ commutant (intervalAlgebra w B S L) ∧
        Commute Q.adjoint X ∧ ‖X‖ ≤ C * (1 + Real.log L) ∧ ‖Q‖ ≤ Real.sqrt s / 2 ∧
        ‖v-v₀‖ ≤ ε ∧ ‖X v-X₀ v₀‖ ≤ ε ∧ ‖(v-X v)-(v₀-X₀ v₀)‖ ≤ ε ∧
        ‖X.adjoint x.o-X₀.adjoint x.o‖ ≤ ε ∧
        ‖(v-Q x.o)-(v₀-Q₀ x.o)‖ ≤ (1+Real.sqrt s)*ε ∧
        ‖Q.adjoint v-Q₀.adjoint v₀‖ ≤ Real.sqrt s * ε ∧
        ‖((↑(Real.sqrt s)⁻¹ : ℂ) • Q.adjoint v) -
          ((↑(Real.sqrt s)⁻¹ : ℂ) • Q₀.adjoint v₀)‖ ≤ ε := by
  let g := B.test Y
  have hg : Amplitude g := (B.finite Y hY).1
  have he : Amplitude (toEnergy c g) := (B.finite Y hY).2
  have ho : x.o = T.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rwa [hBoundary] at h
  have hJ : x.J T.vac = T.vac := ho ▸ fieldMap_preserves_vacuum hAssigned
  let g₀ : ℝ → Amp := fun _ => g
  obtain ⟨γg, Cg, hγg, hCg, bg⟩ := physicalWeyl_orbit_budget A T b hBoundary hJ w
    (f := g₀) (OrbitBounds.const hg he)
  obtain ⟨γf, Cf, hγf, hCf, bf⟩ := physicalWeyl_orbit_budget A T b hBoundary hJ w hf
  obtain ⟨γf', Cf', hγf', hCf', bf'⟩ := physicalWeyl_orbit_budget A T b hBoundary hJ w
    (hf.const_sub hg he)
  obtain ⟨γh, Ch, hγh, hCh, bh⟩ := physicalWeyl_orbit_budget A T b hBoundary hJ w hh
  obtain ⟨γh', Ch', hγh', hCh', bh'⟩ := physicalWeyl_orbit_budget A T b hBoundary hJ w
    (hh.const_sub hg he)
  let γ := min (min γg γf) (min γf' (min γh γh'))
  let K := Cg + Cf + Cf' + Ch + Ch'
  let C := 3*K + (3+2*primalTailConstant)
  have hγ : 0 < γ := lt_min (lt_min hγg hγf) (lt_min hγf' (lt_min hγh hγh'))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hTail : 0 ≤ primalTailConstant := primalTailConstant_pos.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨γ, C, hγ, hC, ?_⟩
  filter_upwards [bg, bf, bf', bh, bh'] with L hbg hbf hbf' hbh hbh'
  have hL := hbg.1
  refine ⟨hL, fun hL₀ s hs => ?_⟩
  intro _ v v₀ X X₀ Q Q₀ ε
  let δ := K * L ^ (-γ)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hεδ : 3*δ ≤ ε := by
    change 3*(K * L ^ (-γ)) ≤ C * L ^ (-γ)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hδ' : δ ≤ ε := by linarith
  have widen {q R a : ℝ} (hq : γ ≤ q) (hR : R ≤ K) (ha : a ≤ R*L^(-q)) : a ≤ δ :=
    ha.trans (mul_le_mul hR (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hq))
      (by positivity) hK)
  have hg₀ : ‖v - v₀‖ ≤ δ :=
    widen (R := Cg) ((min_le_left _ _).trans (min_le_left γg γf)) (by dsimp only [K]; linarith) hbg.2.1
  have hf₀ := widen (R := Cf) ((min_le_left _ _).trans (min_le_right γg γf))
    (by dsimp only [K]; linarith) (hbf.2.2.1 s)
  have hf₁ := widen (R := Cf') ((min_le_right _ _).trans (min_le_left γf' (min γh γh')))
    (by dsimp only [K]; linarith) (hbf'.2.2.1 s)
  have hh₀ := widen (R := Ch) ((min_le_right _ _).trans
      ((min_le_right γf' (min γh γh')).trans (min_le_left γh γh')))
    (by dsimp only [K]; linarith) hbh.2.2.2
  have hh₁ := widen (R := Ch') ((min_le_right _ _).trans
      ((min_le_right γf' (min γh γh')).trans (min_le_right γh γh')))
    (by dsimp only [K]; linarith) hbh'.2.2.2
  obtain ⟨hX₁, hX₂⟩ :=
    physicalPrimalOrbitTrial_column_bounds w x.J g hg f hf hL₀ s hg₀ hf₀ hf₁
  change ‖X v - X₀ v₀‖ ≤ δ/2 + δ at hX₁
  change ‖X.adjoint x.o - X₀.adjoint x.o‖ ≤ δ at hX₂
  have hX₁' : ‖X v - X₀ v₀‖ ≤ ε := hX₁.trans (by linarith)
  have hXres : ‖(v-X v)-(v₀-X₀ v₀)‖ ≤ ε := by
    rw [show (v-X v)-(v₀-X₀ v₀) = (v-v₀)-(X v-X₀ v₀) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hg₀ hX₁).trans (by linarith))
  let hLlabel (r : ℝ) := dilate L (h r)
  have hhv (r : ℝ) : Amplitude (hLlabel r) := dilate_valid hL₀ (hh.valid r)
  have hhc : Continuous (fun r => ampLp (hLlabel r)) := dilated_amp_continuous hL₀ hh.valid hh.continuous
  have hW (v : x.H.E) : AEStronglyMeasurable (fun r => w.W (hLlabel r) v) volume :=
    (areaExteriorWeyl_strong_continuous w hL₀ h hh.valid hh.continuous v).aestronglyMeasurable
  have hD (v : x.H.E) : AEStronglyMeasurable (fun r => areaOrdinaryWeyl (x := x) x.J (hLlabel r) v) volume :=
    (actual_weyl_continuous x.J hLlabel hhv hhc v).aestronglyMeasurable
  have hI : AEStronglyMeasurable (fun r => (w.W (hLlabel r)).symm v) volume :=
    (physical_inverse_continuous w hL₀ hh v).aestronglyMeasurable
  have hI₀ : AEStronglyMeasurable
      (fun r => (areaOrdinaryWeyl (x := x) x.J (hLlabel r)).symm v₀) volume :=
    (actual_inverse_continuous x.J hLlabel hhv hhc v₀).aestronglyMeasurable
  have hh₁' : (∫ r, ‖areaScalarDualKernel 1 r‖ *
      ‖w.W (-hLlabel r + dilate L g) x.o -
        areaOrdinaryWeyl (x := x) x.J (-hLlabel r + dilate L g) x.o‖) ≤ δ := by
    simpa only [physicalWeylError, dilated_const_sub, hLlabel] using hh₁
  obtain ⟨hQ₁, hQ₂⟩ := areaScalarDual_column_bounds w x.J hLlabel (dilate L g) hhv
    (dilate_valid hL₀ hg) hs hW hD hI hI₀ hg₀ hh₀ hh₁'
  change ‖(v-Q x.o)-(v₀-Q₀ x.o)‖ ≤ δ + Real.sqrt s * δ at hQ₁
  change ‖((↑(Real.sqrt s)⁻¹ : ℂ) • Q.adjoint v) -
    ((↑(Real.sqrt s)⁻¹ : ℂ) • Q₀.adjoint v₀)‖ ≤ δ at hQ₂
  have hQraw : ‖Q.adjoint v-Q₀.adjoint v₀‖ ≤ Real.sqrt s * δ := by
    have hpos := Real.sqrt_pos.mpr hs
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hQ₂
    calc
      _ = Real.sqrt s * ((Real.sqrt s)⁻¹ * ‖Q.adjoint v-Q₀.adjoint v₀‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ₂ hpos.le
  have hXm : X ∈ intervalAlgebra w B S L :=
    physicalPrimalOrbitTrial_mem w B S hYS hY f hf L s hL₀ (hfI L hL₀)
  have hQm : Q ∈ commutant (intervalAlgebra w B S L) :=
    physicalDualOrbitTrial_mem w B S h hh hhE L s hL₀
  have hXn : ‖X‖ ≤ C * (1+Real.log L) :=
    (physicalPrimalOrbitTrial_norm w g f hf hL s).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (add_nonneg zero_le_one (Real.log_nonneg hL)))
  have hQn : ‖Q‖ ≤ Real.sqrt s / 2 :=
    (areaWeightedOrbit_norm_le (fun r => w.W (hLlabel r)) hW
      (areaScalarDualKernel s) (areaScalarDualKernel_integrable s)).trans_eq
      (areaScalarDualKernel_integral_norm s)
  refine ⟨hXm, hQm, (hQm _ (generated_adjoint_mem hXm)).star_left, hXn, hQn,
    hg₀.trans hδ', hX₁', hXres, hX₂.trans hδ', ?_,
    hQraw.trans (mul_le_mul_of_nonneg_left hδ' (Real.sqrt_nonneg _)), hQ₂.trans hδ'⟩
  refine hQ₁.trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left hδ' (by positivity)

end QG.Scalar.Measurements.Area.Resolvent
