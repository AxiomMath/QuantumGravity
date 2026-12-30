import QG.Scalar.Fields.Returns.Sharp.SharpReturnClosingPrice
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBoundedPhysicalPairing
import QG.Scalar.Fields.Returns.Sharp.SharpPhysicalGraphTests

/-! The actual finite-annular-count bra in the graph-failure test on a
compact duration interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The graph price of the finite count projection transfers to the
outgoing test if the inverse coordinate transformation pays the positive
graph comparison. The large-strength test uses the unscaled true price. -/
theorem sharpReturn_graphTest_of_pricedClosingRows
    (S : Sectors x.H) (w : Field x) (z : Label)
    (hAnn : Annular (amplitude c.hbar z)) (large : Bool) (n N : ℕ) {l u : ℝ} (hlu : l < u)
    (hL : 0 < sharpScale n)
    {V : Set Space3} (hV : MeasurableSet V) (K : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hTests : SharpReturnAnnularTests S w z (sharpScale n) (sharpStrength large n) (Icc l u) V hV K μ)
    {R : Radius} {cal : Body.Calibration R} {F : Factors x} (M : Body.Assignment F cal)
    (v ξ : ℕ → x.H.E) {β : ℝ} (hβ : 0 < β)
    (hRows : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
      M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i)
    (hExterior : ∀ᶠ i in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V)
    (hfirst : ∀ᶠ i in atTop, w.W ((sharpScale n*sharpStrength large n) •
      dilate (sharpScale n) (amplitude c.hbar z)) (x.J (v i)) = (β : ℂ) • x.J (v i) + ξ i)
    (hlow : Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4))) (ξ i)‖)
      atTop (𝓝 0))
    {p p' j q r C D G : ℝ} (hslack : p' < 5*r/3)
    (hj : 0 ≤ j) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hTrue : x.D.energy.nonnegative) (hOut : (sharpOutputEnergy x large).nonnegative)
    (hCompare : ∀ y z, Graph ((sharpOutputEnergy x large).power j) y z →
      x.D.energy.graphBound q (if large then y else x.F.scaling (sharpScale n) y) (G*‖z‖))
    (hIn : ∀ᶠ i in atTop, x.F.energy.graphBound p
      ((x.F.scaling (sharpScale n)).symm (x.J (v i))) (C*((i:ℝ)^4)^p'))
    (hPrice : let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
      ∀ᶠ i in atTop, ∀ t ∈ Icc l u,
        let y := Q (x.J.symm (sharpReturnSecond w z (sharpScale n)
          (sharpStrength large n) t (x.J (v i))))
        x.D.energy.graphBound (-q) (x.J y) (D*((i:ℝ)^4)^(-(5*r/3))*‖y‖)) :
    ∃ t ∈ Icc l u, ∃ v u, Graph (x.F.energy.power p) v u ∧
      ¬ (sharpOutputEnergy x large).graphBound j
        (sharpPhysicalExit w z hAnn large n t v) ((N : ℝ)*‖u‖) := by
  let PVM := (sharpBandCount V hV).spectral S
  let Q := PVM.P (Ioc 0 (K:ℝ))
  let P := carry x.J Q
  let f (i : ℕ) (t : ℝ) := P (sharpReturnSecond w z (sharpScale n)
    (sharpStrength large n) t (x.J (v i)))
  let U : Unitary x.H x.H := if large then LinearIsometryEquiv.refl ℂ _ else
    (x.F.scaling (sharpScale n)).symm
  have hEq (y : x.H.E) : U y = if large then y else (x.F.scaling (sharpScale n)).symm y := by
    cases large <;> rfl
  have hEqInv (y : x.H.E) : U.symm y = if large then y else x.F.scaling (sharpScale n) y := by
    cases large <;> rfl
  have hPair := sharpReturn_physical_pairing_of_annularTests S w z hAnn hL hlu hV K hμ
    hTests M v ξ hβ hRows hExterior hfirst hlow
  have hContract (y : x.H.E) : ‖Q y‖ ≤ ‖y‖ := by
    have hMass := PVM.mass y univ MeasurableSet.univ
    rw [PVM.unit,one_apply_eq_self] at hMass
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← PVM.mass _ _ measurableSet_Ioc, ← hMass]
    let := PVM.finite y
    exact measureReal_mono (subset_univ _)
  have hOutPrice : ∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc l u,
      (sharpOutputEnergy x large).graphBound (-j) (U (f i t))
        ((G*D)*((i:ℝ)^4)^(-(5*r/3))) := by
    dsimp only at hPrice
    filter_upwards [hPrice,hRows] with i hi hRow t ht
    have hBound : ‖Q (x.J.symm (sharpReturnSecond w z (sharpScale n)
        (sharpStrength large n) t (x.J (v i))))‖ ≤ 1 := by
      refine (hContract _).trans ?_
      rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map,hRow.1]
    obtain ⟨a,ha,han⟩ := hi t ht
    have hBra : x.D.energy.graphBound (-q) (f i t) (D*((i:ℝ)^4)^(-(5*r/3))) := by
      refine ⟨a,?_ ,han.trans ?_⟩
      · simpa only [f,P,carryApply] using ha
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hBound
          (mul_nonneg hD (Real.rpow_nonneg (by positivity) _))
    obtain ⟨g,hg,hgn⟩ := hBra
    have h := transfer_inversePower_price_of_loss x.D.energy (sharpOutputEnergy x large)
      hTrue hOut U hj hG (fun y z hz => by rw [hEqInv]; exact hCompare y z hz) hg hgn
    simpa only [mul_assoc] using h
  have ha : Tendsto (fun i : ℕ => (i:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine sharpReturn_graphTest_on_interval x.F.energy (sharpOutputEnergy x large) hOut ha hslack
    (Nat.cast_nonneg N) (mul_nonneg hG hD) (by positivity : 0 < β*μ^2/4)
    (sharpPhysicalExit w z hAnn large n)
    (fun i => (x.F.scaling (sharpScale n)).symm (x.J (v i))) (fun i t => U (f i t))
    hIn hOutPrice ?_
  exact hPair.mono fun i ⟨t,ht,hpair⟩ =>
    ⟨t,ht,by simpa only [hEq,sharpPhysicalExit_pairing_eq] using hpair⟩

end QG.Scalar.Fields
