import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearJets

/-! Polynomial lower leg ratio dependence for the explicit uncut shear.
The fixed leg lengths supply scalar factors. The remaining coefficient
is smooth near unit legs with nonnegative weights summing to one, even
when some of those weights vanish. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Matrix.Norms.Elementwise Topology
open QG.ScalarModel QG.Boson

namespace QG.Scalar.Evaporation.TerminalActualShearRatioJets

open TerminalActualShearJets TerminalContractedPhase TerminalOuterSymbolBudget
open private symbolCoefficient shellSymbol symbolPrefactor tensorConstant polarizedJet tensorSymbol
  matterSymbol matterSymbol_apply matterCoefficient radiusProduct from QG.Boson.Symbol
open private phaseDirection legJet from QG.Boson.Symbol.PlaneJet
open private legScale legScale_eq constantScale sqrt_mul_radius_div from QG.Boson.WhiteSymbol.Scaling
open private scale weightTerm from QG.Boson.Dyadic
open private radiusProduct_contDiffAt from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearSymbol
open private directionalJet_affine directionalJet_congr directionalJet_eq_fderiv
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget
open private translatedDirection translatedDirection_apply translatedDirection_norm
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearJets

set_option maxHeartbeats 1000000

private abbrev LegWeights := Fin 3 → ℝ
private abbrev WeightedShell := LegWeights × Shell 3

private def scaleLegs (ρ : LegWeights) : Shell 3 →L[ℝ] Shell 3 :=
  ContinuousLinearMap.pi fun j => ρ j • ContinuousLinearMap.proj j

private theorem scaleLegs_apply (ρ : LegWeights) (z : Shell 3) (j : Fin 3) :
    scaleLegs ρ z j = ρ j • z j := rfl

private def weightedRadius (x : WeightedShell) : ℝ :=
  ∑ j, x.1 j * ‖x.2 j‖

private def weightedCoordinate (x : WeightedShell) (j : Fin 3) (d : Axis) : ℝ :=
  x.1 j * x.2 j d

private def weightedLeg (x : WeightedShell) (j : Fin 3) (v : Fibre) : CubicJet :=
  let D := fun d => Complex.I * ((weightedCoordinate x j d / weightedRadius x : ℝ) : ℂ)
  (tensorEntries v, (fun d => D d • tensorEntries v),
    (fun e d => (D e * D d) • tensorEntries v),
    (Complex.I * ((x.1 j * ‖x.2 j‖ / weightedRadius x : ℝ) : ℂ)) • tensorEntries v)

private def weightedTensor (x : WeightedShell) (v : Fin 3 → Fibre) : ℂ :=
  tensorConstant * polarizedJet (fun j => weightedLeg x j (v j))

private def weightedMatter (x : WeightedShell) (v : Fin 3 → Fibre) : ℂ :=
  (1 / 2 : ℂ) * ∑ i : Axis, ∑ l : Axis,
    (((weightedCoordinate x 1 i / weightedRadius x) *
      (weightedCoordinate x 2 l / weightedRadius x) : ℝ) : ℂ) *
      (v 0 (tt i l) * v 1 sc * v 2 sc)

private def shapeTerm (c : Constants) (x : WeightedShell) (a : Spins 3) : ℂ :=
  let v : Fin 3 → Fibre := fun j => symbolUnit (a j)
  (constantScale c : ℂ) * symbolPrefactor c *
    ((weightedRadius x / Real.sqrt (radiusProduct x.2) : ℝ) : ℂ) *
    (weightedTensor x v + weightedMatter x v)

private def shapeSymbol (c : Constants) (x : WeightedShell) (a : Spins 3) : ℂ :=
  (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), shapeTerm c (x.1 ∘ σ, x.2 ∘ σ) (a ∘ σ)

private theorem shapeTerm_contDiffAt (c : Constants) (a : Spins 3) {x : WeightedShell}
    (hz : ∀ j, x.2 j ≠ 0) (hR : weightedRadius x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => shapeTerm c y a) x := by
  have hw (j : Fin 3) : ContDiffAt ℝ ∞ (fun y : WeightedShell => y.1 j) x :=
    (contDiffAt_apply ℝ ℝ j x.1).comp x contDiffAt_fst
  have hnorm (j : Fin 3) : ContDiffAt ℝ ∞ (fun y : WeightedShell => ‖y.2 j‖) x :=
    (contDiffAt_norm ℝ (hz j)).comp x ((contDiffAt_apply ℝ Space3 j x.2).comp x contDiffAt_snd)
  have hRadius : ContDiffAt ℝ ∞ weightedRadius x := ContDiffAt.sum fun j _ =>
    (hw j).mul (hnorm j)
  have hCoord (j : Fin 3) (d : Axis) :
      ContDiffAt ℝ ∞ (fun y => weightedCoordinate y j d) x :=
    (hw j).mul ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.contDiffAt.comp x
      ((contDiffAt_apply ℝ Space3 j x.2).comp x contDiffAt_snd))
  have hPhase (j : Fin 3) (d : Axis) :
      ContDiffAt ℝ ∞ (fun y => Complex.I *
        ((weightedCoordinate y j d / weightedRadius y : ℝ) : ℂ)) x :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hCoord j d).div hRadius hR))
  have hTime (j : Fin 3) : ContDiffAt ℝ ∞ (fun y : WeightedShell => Complex.I *
      ((y.1 j * ‖y.2 j‖ / weightedRadius y : ℝ) : ℂ)) x :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (((hw j).mul (hnorm j)).div hRadius hR))
  let v : Fin 3 → Fibre := fun j => symbolUnit (a j)
  have hLeg (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => weightedLeg y j (v j)) x := by
    have hEntry : ContDiffAt ℝ ∞ (fun _ : WeightedShell => tensorEntries (v j)) x := contDiffAt_const
    exact hEntry.prodMk ((contDiffAt_pi.mpr fun d => (hPhase j d).smul hEntry).prodMk
      ((contDiffAt_pi.mpr fun e => contDiffAt_pi.mpr fun d =>
        ((hPhase j e).mul (hPhase j d)).smul hEntry).prodMk ((hTime j).smul hEntry)))
  have hT : ContDiffAt ℝ ∞ (fun y => weightedTensor y v) x :=
    contDiffAt_const.mul (((polarizedJet.restrictScalars ℝ).contDiff (n := ∞)).contDiffAt.comp x
      (contDiffAt_pi.mpr hLeg))
  have hM : ContDiffAt ℝ ∞ (fun y => weightedMatter y v) x := by
    simp only [weightedMatter]
    exact contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (((hCoord 1 i).div hRadius hR).mul ((hCoord 2 l).div hRadius hR))).mul contDiffAt_const)
  have hP : 0 < radiusProduct x.2 := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hz j)
  have hSqrt := ((radiusProduct_contDiffAt hz).sqrt hP.ne').comp x
    (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd x)
  have hFactor := Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hRadius.div hSqrt (Real.sqrt_pos.mpr hP).ne')
  exact (contDiffAt_const.mul hFactor).mul (hT.add hM)

private theorem shapeSymbol_contDiffAt (c : Constants) (a : Spins 3) {x : WeightedShell}
    (hz : ∀ j, x.2 j ≠ 0) (hR : weightedRadius x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => shapeSymbol c y a) x := by
  refine contDiffAt_const.mul (ContDiffAt.sum fun σ _ => ?_)
  have hPerm : ContDiffAt ℝ ∞ (fun y : WeightedShell => (y.1 ∘ σ, y.2 ∘ σ)) x :=
    (contDiffAt_pi.mpr fun j => (contDiffAt_apply ℝ ℝ (σ j) x.1).comp x contDiffAt_fst).prodMk
      (contDiffAt_pi.mpr fun j => (contDiffAt_apply ℝ Space3 (σ j) x.2).comp x contDiffAt_snd)
  have he : weightedRadius (x.1 ∘ σ, x.2 ∘ σ) = weightedRadius x :=
    Equiv.sum_comp σ (fun j => x.1 j * ‖x.2 j‖)
  exact (shapeTerm_contDiffAt c (a ∘ σ) (fun j => hz (σ j)) (he.trans_ne hR)).comp x hPerm

private theorem shapeTerm_scaleLegs (c : Constants) (a : Spins 3) (ρ : LegWeights)
    (hρ : ∀ j, 0 < ρ j) (z : Shell 3) (hz : ∀ j, z j ≠ 0) :
    (legScale c (scaleLegs ρ z) : ℂ) * symbolCoefficient c (scaleLegs ρ z) a =
      ((∑ j, ρ j) / Real.sqrt (∏ j, ρ j) : ℝ) •
        shapeTerm c ((fun j => ρ j / (∑ l, ρ l)), z) a := by
  let R := ∑ j, ρ j
  let x : WeightedShell := ((fun j => ρ j / R), z)
  let k := scaleLegs ρ z
  have hR₀ : 0 < R := Finset.sum_pos (fun j _ => hρ j) Finset.univ_nonempty
  have hρR (j : Fin 3) : R * x.1 j = ρ j := by
    change R * (ρ j / R) = ρ j
    field_simp
  have hN (j : Fin 3) : ‖k j‖ = ρ j * ‖z j‖ := by
    rw [show k j = ρ j • z j from scaleLegs_apply ρ z j, norm_smul, Real.norm_of_nonneg (hρ j).le]
  have hR : momentumRadius k = R * weightedRadius x := by
    simp_rw [momentumRadius, weightedRadius, Finset.mul_sum, ← mul_assoc, hρR, hN]
    rfl
  have hP : radiusProduct k = (∏ j, ρ j) * radiusProduct z := by
    simp only [radiusProduct, hN, Finset.prod_mul_distrib]
  have hC (j : Fin 3) (d : Axis) : k j d = R * weightedCoordinate x j d := by
    rw [show k j = ρ j • z j from scaleLegs_apply ρ z j]
    simp only [PiLp.smul_apply, smul_eq_mul, weightedCoordinate, ← mul_assoc, hρR]
    rfl
  have hRatio (b : ℝ) :
      (↑(R * b) : ℂ) / ↑(R * weightedRadius x) = ↑(b / weightedRadius x) := by
    rw [← Complex.ofReal_div, mul_div_mul_left _ _ hR₀.ne']
  have hLeg (j : Fin 3) (v : Fibre) :
      normalizedLeg (momentumRadius k) (k j) v = weightedLeg x j v := by
    have hPhase (d : Axis) : phaseDirection (k j) d / (momentumRadius k : ℂ) =
        Complex.I * ((weightedCoordinate x j d / weightedRadius x : ℝ) : ℂ) := by
      rw [phaseDirection, hC, hR, mul_div_assoc, hRatio]
    have hTime : (‖k j‖ : ℂ) / (momentumRadius k : ℂ) =
        ((x.1 j * ‖x.2 j‖ / weightedRadius x : ℝ) : ℂ) := by
      rw [hN, hR, ← hRatio, ← mul_assoc, hρR]
    simp only [normalizedLeg_apply, legJet, weightedLeg, hPhase, hTime]
  have hT (v : Fin 3 → Fibre) : tensorSymbol k v = weightedTensor x v := by
    simp only [tensorSymbol, weightedTensor, smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hLeg]
  have hM (v : Fin 3 → Fibre) : matterSymbol k v = weightedMatter x v := by
    simp only [matterSymbol_apply, matterCoefficient, weightedMatter, hC, hR,
      mul_div_mul_left _ _ hR₀.ne']
  have hkP : 0 < radiusProduct k := Finset.prod_pos fun j _ =>
    by rw [hN]; exact mul_pos (hρ j) (norm_pos_iff.mpr (hz j))
  have hρP : 0 ≤ ∏ j, ρ j := Finset.prod_nonneg fun j _ => (hρ j).le
  have hFactor :
      Real.sqrt (radiusProduct k) * (momentumRadius k / radiusProduct k) =
        (R / Real.sqrt (∏ j, ρ j)) * (weightedRadius x / Real.sqrt (radiusProduct z)) := by
    rw [sqrt_mul_radius_div _ _ hkP, hR, hP, Real.sqrt_mul hρP, div_mul_div_comm]
  change (legScale c k : ℂ) * symbolCoefficient c k a =
    (R / Real.sqrt (∏ j, ρ j) : ℝ) • shapeTerm c x a
  have hFactorC := congrArg Complex.ofReal hFactor
  simp only [Complex.ofReal_mul, radiusProduct] at hFactorC
  simp only [legScale_eq, symbolCoefficient, shellSymbol, smul_apply, _root_.add_apply,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, hT, hM, shapeTerm, radiusProduct]
  linear_combination ((constantScale c : ℂ) * symbolPrefactor c *
    (weightedTensor x (fun j => symbolUnit (a j)) +
      weightedMatter x (fun j => symbolUnit (a j)))) * hFactorC

private theorem uncutWhiteSymbol_scaleLegs (c : Constants) (a : Spins 3) (ρ : LegWeights)
    (hρ : ∀ j, 0 < ρ j) (z : Shell 3) (hz : ∀ j, z j ≠ 0) :
    uncutWhiteSymbol c (scaleLegs ρ z) a = ((∑ j, ρ j) / Real.sqrt (∏ j, ρ j) : ℝ) •
      shapeSymbol c ((fun j => ρ j / (∑ l, ρ l)), z) a := by
  let R := ∑ j, ρ j
  let α : LegWeights := fun j => ρ j / R
  have hσ (σ : Equiv.Perm (Fin 3)) :
      (legScale c (scaleLegs ρ z ∘ σ) : ℂ) * symbolCoefficient c (scaleLegs ρ z ∘ σ) (a ∘ σ) =
        ((R / Real.sqrt (∏ j, ρ j) : ℝ) : ℂ) * shapeTerm c (α ∘ σ, z ∘ σ) (a ∘ σ) := by
    have hScale : scaleLegs ρ z ∘ σ = scaleLegs (ρ ∘ σ) (z ∘ σ) := rfl
    rw [hScale]
    have hSum : (∑ j, (ρ ∘ σ) j) = R := Equiv.sum_comp σ ρ
    have hProd : (∏ j, (ρ ∘ σ) j) = ∏ j, ρ j := Equiv.prod_comp σ ρ
    have h := shapeTerm_scaleLegs c (a ∘ σ) (ρ ∘ σ) (fun j => hρ (σ j)) (z ∘ σ) (fun j => hz (σ j))
    rw [hSum, hProd, Complex.real_smul] at h
    exact h
  simp only [uncutWhiteSymbol, WhiteSymbol.average, WhiteSymbol.rotate, shapeSymbol,
    Complex.real_smul, hσ, ← Finset.mul_sum, α, R]
  ring

private theorem shapeSymbol_fderiv_le (c : Constants) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : WeightedShell, (∑ j, x.1 j) = 1 → ‖x.1‖ ≤ 1 →
      (∀ j, ‖x.2 j‖ = 1) → ∀ a : Spins 3,
      ‖iteratedFDeriv ℝ n (fun y => shapeSymbol c y a) x‖ ≤ C := by
  let s := Metric.closedBall (0 : WeightedShell) 1 ∩
    {x : WeightedShell | (∑ j, x.1 j) = 1 ∧ ∀ j, ‖x.2 j‖ = 1}
  have hsum : IsClosed {x : WeightedShell | (∑ j, x.1 j) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst)
      continuous_const
  have hlegs : IsClosed {x : WeightedShell | ∀ j, ‖x.2 j‖ = 1} := by
    have he : {x : WeightedShell | ∀ j, ‖x.2 j‖ = 1} =
        ⋂ j, {x : WeightedShell | ‖x.2 j‖ = 1} := by ext x; simp
    rw [he]
    exact isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply j).comp continuous_snd).norm continuous_const
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right (hsum.inter hlegs)
  have hBound (a : Spins 3) : ∃ B, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun y => shapeSymbol c y a) x‖ ≤ B := by
    apply hs.exists_bound_of_continuousOn
    intro x hx
    have hz : ∀ j, x.2 j ≠ 0 := fun j => norm_ne_zero_iff.mp ((hx.2.2 j).trans_ne one_ne_zero)
    have hR : weightedRadius x = 1 := by
      simp only [weightedRadius, hx.2.2, mul_one, hx.2.1]
    exact ((shapeSymbol_contDiffAt c a hz (hR.trans_ne one_ne_zero)).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  choose B hB using hBound
  refine ⟨∑ a, max 0 (B a), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro x hSum hWeight hLegs a
  have hxs : x ∈ s := ⟨by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨hWeight, (pi_norm_le_iff_of_nonempty _).mpr fun j => (hLegs j).le⟩,
    ⟨hSum, hLegs⟩⟩
  exact (hB a x hxs).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun b _ => le_max_left 0 (B b)) (Finset.mem_univ a)))

/-- On the normalized shell with leg lengths in `[δ,M]`, the constant
is uniform for all `0 < δ ≤ 1`. The polynomial power `n+2` includes
the directional rescaling and the whitening denominator. -/
theorem uncutWhiteSymbol_normalized_ratio_jet_le (c : Constants) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∃ C ≥ 0, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (k : Shell 3),
      (∀ j, δ ≤ ‖k j‖ ∧ ‖k j‖ ≤ M) → ∀ (u : Shell 3) (a : Spins 3),
      ‖directionalJet u n (fun l => uncutWhiteSymbol c l a) k‖ ≤
        C * δ⁻¹ ^ (n + 2) * ‖u‖ ^ n := by
  obtain ⟨C, hC, hBound⟩ := shapeSymbol_fderiv_le c n
  refine ⟨3 * M * C, by positivity, fun δ hδ hδ₁ k hk u a => ?_⟩
  let ρ : LegWeights := fun j => ‖k j‖
  let R := ∑ j, ρ j
  let α : LegWeights := fun j => ρ j / R
  let β : LegWeights := fun j => (ρ j)⁻¹
  let z := scaleLegs β k
  let A := R / Real.sqrt (∏ j, ρ j)
  let F := fun x : WeightedShell => shapeSymbol c x a
  have hρ (j : Fin 3) : 0 < ρ j := hδ.trans_le (hk j).1
  have hR : 0 < R := Finset.sum_pos (fun j _ => hρ j) Finset.univ_nonempty
  have hz (j : Fin 3) : ‖z j‖ = 1 := by
    change ‖scaleLegs β k j‖ = 1
    rw [scaleLegs_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ j).le)]
    exact inv_mul_cancel₀ (hρ j).ne'
  have hSum : (∑ j, α j) = 1 := by
    change (∑ j, ρ j / R) = 1
    rw [← Finset.sum_div, div_self hR.ne']
  have hAlpha : ‖α‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonempty α).mpr
    intro j
    rw [Real.norm_of_nonneg (div_nonneg (hρ j).le hR.le), ← hSum]
    exact Finset.single_le_sum (fun i _ => div_nonneg (hρ i).le hR.le) (Finset.mem_univ j)
  have hRadius : weightedRadius (α, z) = 1 := by
    change (∑ j, α j * ‖z j‖) = 1
    simpa only [hz, mul_one] using hSum
  have hF : ContDiffAt ℝ ∞ F (α, z) :=
    shapeSymbol_contDiffAt c a (fun j => norm_ne_zero_iff.mp ((hz j).trans_ne one_ne_zero))
      (hRadius.trans_ne one_ne_zero)
  let L : Shell 3 →L[ℝ] WeightedShell := (0 : Shell 3 →L[ℝ] LegWeights).prod (scaleLegs β)
  let y : WeightedShell := (α, 0)
  have hAffine (l : Shell 3) : y + L l = (α, scaleLegs β l) := by
    change (α + 0, 0 + scaleLegs β l) = _
    rw [add_zero, zero_add]
  have hFL : ContDiffAt ℝ ∞ F (y + L k) := by rwa [hAffine]
  have hLocal : (fun l => uncutWhiteSymbol c l a) =ᶠ[𝓝 k]
      (fun l => A • F (y + L l)) := by
    have hNear : ∀ᶠ l : Shell 3 in 𝓝 k, ∀ j, scaleLegs β l j ≠ 0 :=
      Filter.eventually_all.mpr fun j => by
        have hc : ContinuousAt (fun l => scaleLegs β l j) k :=
          ((continuous_apply j).comp (scaleLegs β).continuous).continuousAt
        exact hc.tendsto.eventually (eventually_ne_nhds
          (norm_ne_zero_iff.mp ((hz j).trans_ne one_ne_zero)))
    filter_upwards [hNear] with l hl
    have hInverse : scaleLegs ρ (scaleLegs β l) = l := by
      funext j
      rw [scaleLegs_apply, scaleLegs_apply, smul_smul, show ρ j * β j = 1 from mul_inv_cancel₀ (hρ j).ne',
        one_smul]
    have he := uncutWhiteSymbol_scaleLegs c a ρ hρ (scaleLegs β l) hl
    rw [hInverse] at he
    rw [hAffine]
    exact he
  have hTrans : ContDiffAt ℝ ∞ (fun l => y + L l) k :=
    contDiffAt_const.add L.contDiff.contDiffAt
  have hComp : ContDiffAt ℝ ∞ (fun l => F (y + L l)) k :=
    ContDiffAt.comp (g := F) (f := fun l => y + L l) k hFL hTrans
  have hSmul : directionalJet u n (fun l => A • F (y + L l)) k =
      A • directionalJet u n (fun l => F (y + L l)) k := by
    have hSmooth : ContDiffAt ℝ ∞ (fun l => A • F (y + L l)) k :=
      (contDiffAt_const (c := A)).smul hComp
    rw [directionalJet_eq_fderiv u k n hSmooth, directionalJet_eq_fderiv u k n hComp,
      iteratedFDeriv_const_smul_apply' (hComp.of_le (by simp))]
    rfl
  have hL : ‖L u‖ ≤ δ⁻¹ * ‖u‖ := by
    change ‖((0 : LegWeights), scaleLegs β u)‖ ≤ δ⁻¹ * ‖u‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    change ‖scaleLegs β u‖ ≤ δ⁻¹ * ‖u‖
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    rw [scaleLegs_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ j).le)]
    exact mul_le_mul ((inv_le_inv₀ (hρ j) hδ).mpr (hk j).1) (norm_le_pi_norm _ j)
      (norm_nonneg _) (inv_nonneg.mpr hδ.le)
  have hALe : A ≤ 3 * M * δ⁻¹ ^ 2 := by
    have hRLe : R ≤ 3 * M := by
      change (∑ j, ‖k j‖) ≤ 3 * M
      rw [Fin.sum_univ_three]
      linarith [(hk 0).2, (hk 1).2, (hk 2).2]
    have hP : δ ^ 4 ≤ ∏ j, ρ j := by
      calc
        δ ^ 4 = δ ^ 3 * δ := rfl
        _ ≤ δ ^ 3 := mul_le_of_le_one_right (by positivity) hδ₁
        _ = ∏ _ : Fin 3, δ := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hδ.le) (fun j _ => (hk j).1)
    have hS : δ ^ 2 ≤ Real.sqrt (∏ j, ρ j) := by
      apply (Real.le_sqrt (by positivity) (Finset.prod_nonneg fun j _ => (hρ j).le)).mpr
      simpa only [← pow_mul] using hP
    calc
      A ≤ (3 * M) / Real.sqrt (∏ j, ρ j) :=
        div_le_div_of_nonneg_right hRLe (Real.sqrt_nonneg _)
      _ ≤ (3 * M) / δ ^ 2 := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = _ := by rw [div_eq_mul_inv, inv_pow]
  rw [directionalJet_congr u n hLocal, hSmul, directionalJet_affine L y u k n hFL,
    directionalJet_eq_fderiv (L u) (y + L k) n hFL, hAffine, norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le (Real.sqrt_nonneg _))]
  have hFD : ‖iteratedFDeriv ℝ n F (α, z)‖ ≤ C := hBound (α, z) hSum hAlpha hz a
  have hEval := (iteratedFDeriv ℝ n F (α, z)).le_opNorm (fun _ => L u)
  calc
    _ ≤ A * (C * (δ⁻¹ * ‖u‖) ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hR.le (Real.sqrt_nonneg _))
      refine hEval.trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul hFD (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hC
    _ ≤ (3 * M * δ⁻¹ ^ 2) * (C * (δ⁻¹ * ‖u‖) ^ n) :=
      mul_le_mul_of_nonneg_right hALe (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- The polynomial ratio loss is independent of the overall positive
frequency scale. Derivative order lowers the frequency degree by that
order, while only the inverse ratio enters the extra factor. -/
theorem uncutWhiteSymbol_ratio_jet_le (c : Constants) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∃ C ≥ 0, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (r : ℝ), 0 < r → ∀ (k : Shell 3),
      (∀ j, δ * r ≤ ‖k j‖ ∧ ‖k j‖ ≤ M * r) → ∀ (u : Shell 3) (a : Spins 3),
      ‖directionalJet u n (fun l => uncutWhiteSymbol c l a) k‖ ≤
        C * δ⁻¹ ^ (n + 2) * r ^ (-1 / 2 - (n : ℝ)) * ‖u‖ ^ n := by
  obtain ⟨C, hC, hBound⟩ := uncutWhiteSymbol_normalized_ratio_jet_le c hM n
  refine ⟨C, hC, fun δ hδ hδ₁ r hr k hk u a => ?_⟩
  let z : Shell 3 := r⁻¹ • k
  have hz (j : Fin 3) : δ ≤ ‖z j‖ ∧ ‖z j‖ ≤ M := by
    change δ ≤ ‖(r⁻¹ • k) j‖ ∧ ‖(r⁻¹ • k) j‖ ≤ M
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact ⟨(le_div_iff₀ hr).mpr (hk j).1, (div_le_iff₀ hr).mpr (hk j).2⟩
  have hz₀ (j : Fin 3) : z j ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hz j).1)
  have hScale : r • z = k := by simp [z, smul_smul, hr.ne']
  have he := congrArg norm (uncutWhiteSymbol_jet_dilation c a hr hz₀ u n)
  rw [hScale, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at he
  rw [he]
  calc
    _ ≤ r ^ (-1 / 2 - (n : ℝ)) * (C * δ⁻¹ ^ (n + 2) * ‖u‖ ^ n) :=
      mul_le_mul_of_nonneg_left (hBound δ hδ hδ₁ z hz u a) (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

private theorem log_two_add_scale_ge_one {S : ℝ} (hS : 1 ≤ S) :
    1 ≤ Real.log (2 + S) :=
  ((by norm_num : (1 : ℝ) ≤ 1.0986122885).trans Real.log_three_gt_d9.le).trans
    (Real.log_le_log (by norm_num) (by linarith))

/-- For every nonzero physical dyadic weight term the exact ratio lower
cut is the inverse square root of the displayed logarithm. The jet is
in first momentum in the literal translated chart, at fixed spectator. -/
theorem translated_uncutWhiteSymbol_weightTerm_jet_le (c : Constants) (n : ℕ) :
    ∃ C ≥ 0, ∀ (cut : ShearCut) (i : ℕ) (k p u : Space3),
      weightTerm cut (translatedTriple (k, p)) i ≠ 0 → ∀ a : Spins 3,
      ‖directionalJet u n (fun l => uncutWhiteSymbol c (translatedTriple (l, p)) a) k‖ ≤
        C * (Real.sqrt (Real.log (2 + scale cut i))) ^ (n + 2) *
          ((scale cut i)⁻¹) ^ (-1 / 2 - (n : ℝ)) * ‖u‖ ^ n := by
  obtain ⟨C, hC, hB⟩ := uncutWhiteSymbol_ratio_jet_le c (M := 2) (by norm_num) n
  refine ⟨C, hC, fun cut i k p u h a => ?_⟩
  let S := scale cut i
  let T := Real.sqrt (Real.log (2 + S))
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hlog := log_two_add_scale_ge_one hS
  have hT : 1 ≤ T := (Real.le_sqrt zero_le_one (zero_le_one.trans hlog)).mpr (by simpa using hlog)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hLegs (j : Fin 3) : T⁻¹ * S⁻¹ ≤ ‖translatedTriple (k, p) j‖ ∧
      ‖translatedTriple (k, p) j‖ ≤ 2 * S⁻¹ := by
    obtain ⟨hlo, hhi⟩ := dyadicWeightTerm_frequency h j
    constructor
    · rw [show T⁻¹ * S⁻¹ = 1 / (S * T) by field_simp [hS₀.ne', hT₀.ne']]
      exact ((div_lt_iff₀ (mul_pos hS₀ hT₀)).mpr (by
        rw [mul_comm]
        exact hlo)).le
    · rw [← div_eq_mul_inv]
      exact ((lt_div_iff₀ hS₀).mpr (by rw [mul_comm]; exact hhi)).le
  have hk₀ (j : Fin 3) : translatedTriple (k, p) j ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (inv_pos.mpr hT₀) (inv_pos.mpr hS₀)).trans_le (hLegs j).1)
  rw [translated_uncutWhiteSymbol_jet c a k p u hk₀ n, ← funext (translatedDirection_apply u)]
  simpa only [inv_inv, translatedDirection_norm] using
    hB T⁻¹ (inv_pos.mpr hT₀) ((inv_le_one₀ hT₀).mpr hT) S⁻¹ (inv_pos.mpr hS₀)
      (translatedTriple (k, p)) hLegs (translatedDirection u) a

/-- The explicit logarithmic ratio factor admits each positive power
loss, with a constant depending only on that power and the jet order. -/
theorem weightTerm_ratio_loss_le_rpow (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ S : ℝ, 1 ≤ S →
      (Real.sqrt (Real.log (2 + S))) ^ (n + 2) ≤ C * S ^ ε := by
  let b := ε / ((n + 2 : ℕ) : ℝ)
  have hn : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
  have hb : 0 < b := div_pos hε hn
  refine ⟨((3 : ℝ) ^ b / b) ^ (n + 2), by positivity, fun S hS => ?_⟩
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hLog₁ := log_two_add_scale_ge_one hS
  have hLog : Real.log (2 + S) ≤ (2 + S) ^ b / b := by
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm, ← Real.log_rpow (by positivity : 0 < 2 + S)]
    exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) b)).trans
      (sub_le_self _ zero_le_one)
  have hR : (2 + S) ^ b / b ≤ ((3 : ℝ) ^ b / b) * S ^ b := by
    calc
      _ ≤ (3 * S) ^ b / b :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hb.le) hb.le
      _ = _ := by rw [Real.mul_rpow (by norm_num) hS₀.le]; ring
  have hExp : b * ((n + 2 : ℕ) : ℝ) = ε := div_mul_cancel₀ _ hn.ne'
  have hPower : (S ^ b) ^ (n + 2) = S ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS₀.le, hExp]
  calc
    _ ≤ (Real.log (2 + S)) ^ (n + 2) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_self_iff.mpr (.inr hLog₁)) _
    _ ≤ (((3 : ℝ) ^ b / b) * S ^ b) ^ (n + 2) :=
      pow_le_pow_left₀ (zero_le_one.trans hLog₁) (hLog.trans hR) _
    _ = _ := by rw [mul_pow, hPower]

end QG.Scalar.Evaporation.TerminalActualShearRatioJets
