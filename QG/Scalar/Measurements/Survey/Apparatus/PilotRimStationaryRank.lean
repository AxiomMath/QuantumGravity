import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSecondNewton

/-! Stationary rim rank in the literal lapse and spatial-metric readings. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open ScalarModel ScalarModel.Null QG.Canonical QG.Canonical.Stations
open NativePilotAdmission (PilotRadialADM pilotRadialADM)
open PilotGrazingChronologicalRank (rowDet)
open private secondSourceCoeff secondSourceCoeff_contDiff from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSecondNewton

set_option autoImplicit false

/-- The normalized conformal and lapse readings in the two rim slopes,
with the lapse reconstructed as `1 - 8 m / ψ`. -/
def rimSlopesFromMass (z : Param) : Param :=
  let lapse := 1 - 8 * z.2 / z.1
  (lapse / z.1 ^ 6, lapse * z.1 ^ 2)

/-- The inverse uses the ratio of the two original positive slopes. -/
def rimMassFromSlopes (z : Param) : Param :=
  let ψ := (z.2 / z.1) ^ (1 / 8 : ℝ)
  (ψ, (1 - z.1 * ψ ^ 6) * ψ / 8)

private theorem rimSlopesFromMass_positive {z : Param}
    (hψ : 0 < z.1) (hn : 0 < 1 - 8 * z.2 / z.1) :
    0 < (rimSlopesFromMass z).1 ∧ 0 < (rimSlopesFromMass z).2 :=
  ⟨div_pos hn (pow_pos hψ _), mul_pos hn (pow_pos hψ _)⟩

theorem rimMassFromSlopes_leftInverse {z : Param}
    (hψ : 0 < z.1) (hn : 0 < 1 - 8 * z.2 / z.1) :
    rimMassFromSlopes (rimSlopesFromMass z) = z := by
  let n := 1 - 8 * z.2 / z.1
  have hRatio : n * z.1 ^ 2 / (n / z.1 ^ 6) = z.1 ^ 8 := by
    have hN : n ≠ 0 := ne_of_gt hn
    field_simp [hN, hψ.ne']
  have hRoot : ((z.1 ^ (8 : ℕ)) : ℝ) ^ (1 / 8 : ℝ) = z.1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hψ.le]
    norm_num
  let ψ := (n * z.1^2 / (n/z.1^6))^(1/8 : ℝ)
  change (ψ, (1 - n/z.1^6 * ψ^6) * ψ / 8) = z
  have hψ' : ψ = z.1 := by dsimp only [ψ]; rw [hRatio,hRoot]
  rw [hψ']
  congr 1
  dsimp [n]
  field_simp [hψ.ne']
  ring

theorem rimSlopesFromMass_contDiffAt {z : Param} (hψ : 0 < z.1) :
    ContDiffAt ℝ 1 rimSlopesFromMass z := by
  have hfst : ContDiffAt ℝ 1 Prod.fst z := contDiff_fst.contDiffAt
  have hsnd : ContDiffAt ℝ 1 Prod.snd z := contDiff_snd.contDiffAt
  have hn : ContDiffAt ℝ 1 (fun v : Param => 1 - 8 * v.2 / v.1) z :=
    contDiffAt_const.sub ((contDiffAt_const.mul hsnd).div hfst hψ.ne')
  exact (hn.div (hfst.pow 6) (pow_ne_zero _ hψ.ne')).prodMk (hn.mul (hfst.pow 2))

theorem rimMassFromSlopes_contDiffAt {z : Param} (h₁ : 0 < z.1) (h₂ : 0 < z.2) :
    ContDiffAt ℝ 1 rimMassFromSlopes z := by
  have hfst : ContDiffAt ℝ 1 Prod.fst z := contDiff_fst.contDiffAt
  have hsnd : ContDiffAt ℝ 1 Prod.snd z := contDiff_snd.contDiffAt
  have hroot := (hsnd.div hfst h₁.ne').rpow_const_of_ne (p := (1 / 8 : ℝ))
    (div_pos h₂ h₁).ne'
  exact hroot.prodMk (((contDiffAt_const.sub (hfst.mul (hroot.pow 6))).mul hroot).div_const 8)

/-- The canonical rim read is exactly the two local ADM slopes. The
spatial block is read at the same marked point of the actual diamond. -/
theorem pilotRadialADM_faceSlopes {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    {G : QG.Canonical.Null.Diamond e b z} (A : PilotRadialADM G) (hb : 0 < b) :
    ScalarModel.Stations.faceSlopes G.g b =
      rimSlopesFromMass (A.ψ (0,b), (1 - A.lapse (0,b)) * A.ψ (0,b) / 8) := by
  let ψ := A.ψ (0,b)
  let n := A.lapse (0,b)
  let y := b • axis 2
  have hy : ‖y‖ = b := by
    have hAxis : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
    rw [show y = b • axis 2 by rfl, norm_smul, Real.norm_of_nonneg hb.le, hAxis, mul_one]
  have hψ : 0 < ψ := A.ψ_pos _ A.rim_mem
  have hn : 0 < n := A.lapse_pos _ A.rim_mem
  have hG := A.metric 0 y (by rw [hy]; exact A.rim_mem) (by rwa [hy])
  rw [hy] at hG
  let H : Mat3 := ψ ^ 4 • 1
  have hH : H.PosDef := by
    have hD : H = Matrix.diagonal (fun _ : Axis => ψ ^ 4) := by
      ext i j
      by_cases h : i = j <;> simp [H,h]
    rw [hD, Matrix.posDef_diagonal_iff]
    intro i
    positivity
  let V : Axis → ℝ := fun i => A.shift (0,b) * NativePilotAdmission.grazingUnitRadius y i
  change G.g (0,y) = assemble H n V at hG
  have hEntry : (assemble H n V) 1 1 = ψ^4 := by
    change (spatialBlock (assemble H n V)) 0 0 = ψ^4
    rw [Energy.spatialBlock_assemble]
    simp [H]
  have hPow : (ψ^4 : ℝ)^(-3/2 : ℝ) = (ψ^6)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hψ.le]
    have h : (4 : ℝ) * (-3/2 : ℝ) = -(6 : ℝ) := by norm_num
    rw [Nat.cast_ofNat, h, Real.rpow_neg hψ.le]
    norm_cast
  have hSqrt : Real.sqrt (ψ^4) = ψ^2 := by
    rw [show ψ^4 = (ψ^2)^2 by ring, Real.sqrt_sq (sq_nonneg ψ)]
  have hN : 1 - 8 * ((1 - n) * ψ / 8) / ψ = n := by
    field_simp [hψ.ne']
    ring
  unfold ScalarModel.Stations.faceSlopes
  change (lapseOf (G.g (0,y)) * (G.g (0,y) 1 1)^(-3/2 : ℝ),
    lapseOf (G.g (0,y)) * Real.sqrt (G.g (0,y) 1 1)) = _
  rw [hG, Energy.lapseOf_assemble H n V hH hn, hEntry, hPow, hSqrt]
  change (n * (ψ^6)⁻¹, n * ψ^2) =
    ( (1 - 8 * ((1-n)*ψ/8) / ψ) / ψ^6, (1 - 8 * ((1-n)*ψ/8) / ψ) * ψ^2)
  rw [hN, div_eq_mul_inv]

/-- On the positive rim chart the derivative of the change of readings
is injective, using the inverse on a whole open neighbourhood. -/
theorem rimSlopesFromMass_fderiv_injective {z : Param}
    (hψ : 0 < z.1) (hn : 0 < 1 - 8 * z.2 / z.1) :
    Function.Injective (fderiv ℝ rimSlopesFromMass z) := by
  have hF := (rimSlopesFromMass_contDiffAt hψ).differentiableAt one_ne_zero
  obtain ⟨h₁,h₂⟩ := rimSlopesFromMass_positive hψ hn
  have hG := (rimMassFromSlopes_contDiffAt h₁ h₂).differentiableAt one_ne_zero
  have hLapse : ContinuousAt (fun v : Param => 1 - 8 * v.2 / v.1) z :=
    continuousAt_const.sub ((continuousAt_const.mul continuous_snd.continuousAt).div
      continuous_fst.continuousAt hψ.ne')
  have hInverse : (rimMassFromSlopes ∘ rimSlopesFromMass) =ᶠ[𝓝 z] id := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hψ),
      hLapse.eventually (lt_mem_nhds hn)] with v hv hnv
    exact rimMassFromSlopes_leftInverse hv hnv
  have hComp := (hG.hasFDerivAt.comp z hF.hasFDerivAt).congr_of_eventuallyEq hInverse.symm
  have hEq := hComp.unique (hasFDerivAt_id z)
  intro u v huv
  have h := DFunLike.congr_fun hEq u
  have h' := DFunLike.congr_fun hEq v
  exact h.symm.trans ((congrArg (fderiv ℝ rimMassFromSlopes (rimSlopesFromMass z)) huv).trans h')

private def normalizedStrengthRows (A B : ℝ → ℝ) (R S : Param → ℝ) (p : Param) : Param × Param :=
  ((A p.2 - 14*p.1*B p.2 + p.1^2 * (3*R p + p.1*fderiv ℝ R p (1,0)),
    deriv A p.2 - 7*p.1*deriv B p.2 + p.1^2*fderiv ℝ R p (0,1)),
   (-14*B p.2 + p.1 * (3*S p + p.1*fderiv ℝ S p (1,0)),
    -7*deriv B p.2 + p.1*fderiv ℝ S p (0,1)))

private theorem rimStrengthRows_actual {A B : ℝ → ℝ} {R S : Param → ℝ}
    {X : Param → Param} {p : Param}
    (hA : DifferentiableAt ℝ A p.2) (hB : DifferentiableAt ℝ B p.2)
    (hR : DifferentiableAt ℝ R p) (hS : DifferentiableAt ℝ S p)
    (hX : ∀ᶠ q in 𝓝 p, X q = (1 + q.1*A q.2 - 7*q.1^2*B q.2 + q.1^3*R q,
      q.1*A q.2 - 14*q.1^2*B q.2 + q.1^3*(R q + S q))) :
    let rows := normalizedStrengthRows A B R S p
    let D := fderiv ℝ X p
    DifferentiableAt ℝ X p ∧
      (D (1,0)).1 = rows.1.1 ∧ (D (0,1)).1 = p.1*rows.1.2 ∧
      (D (1,0)).2 - (D (1,0)).1 = p.1*rows.2.1 ∧
      (D (0,1)).2 - (D (0,1)).1 = p.1^2*rows.2.2 := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hA' := hA.hasDerivAt.comp_hasFDerivAt p hsnd
  have hB' := hB.hasDerivAt.comp_hasFDerivAt p hsnd
  have hBase := hfst.mul hA'
  have hQuad := (hfst.pow 2).mul hB'
  have hR' := (hfst.pow 3).mul hR.hasFDerivAt
  have hS' := (hfst.pow 3).mul (hR.hasFDerivAt.add hS.hasFDerivAt)
  have h := (((hBase.const_add 1).sub (hQuad.const_mul 7)).add hR').prodMk
    ((hBase.sub (hQuad.const_mul 14)).add hS')
  have hActual := h.congr_of_eventuallyEq (f₁ := X) (hX.mono fun q hq => by
    rw [hq]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
      ContinuousLinearMap.coe_fst']
    congr 1 <;> ring)
  refine ⟨hActual.differentiableAt, ?_⟩
  dsimp only [normalizedStrengthRows]
  rw [hActual.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', add_apply, sub_apply, smul_apply,
    smul_eq_mul, Function.comp_apply, Pi.add_apply]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem rimStrengthRows_injective {D : Param →L[ℝ] Param} {rows : Param × Param}
    {s : ℝ} (hs : s ≠ 0) (hDet : rowDet rows.1 rows.2 ≠ 0)
    (h₁ : (D (1,0)).1 = rows.1.1) (h₂ : (D (0,1)).1 = s*rows.1.2)
    (h₃ : (D (1,0)).2 - (D (1,0)).1 = s*rows.2.1)
    (h₄ : (D (0,1)).2 - (D (0,1)).1 = s^2*rows.2.2) : Function.Injective D := by
  apply D.toLinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.2
  intro v hv
  have he : v = v.1 • ((1,0) : Param) + v.2 • ((0,1) : Param) := by ext <;> simp
  change D v = 0 at hv
  rw [he,map_add,map_smul,map_smul] at hv
  have ha := congrArg Prod.fst hv
  have hb := congrArg (fun v : Param => v.2-v.1) hv
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_zero,h₁,h₂] at ha
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero,sub_zero] at hb
  have hb' : s * (v.1*rows.2.1 + v.2*s*rows.2.2) = 0 := by
    calc
      _ = v.1 * ((D (1,0)).2 - (D (1,0)).1) +
          v.2 * ((D (0,1)).2 - (D (0,1)).1) := by rw [h₃,h₄]; ring
      _ = 0 := by linear_combination hb
  have hb'' := (mul_eq_zero.mp hb').resolve_left hs
  have h₀ : rowDet rows.1 rows.2 * v.1 = 0 := by
    unfold rowDet
    linear_combination rows.2.2 * ha - rows.1.2 * hb''
  have h₁' : (rowDet rows.1 rows.2 * s) * v.2 = 0 := by
    unfold rowDet
    linear_combination rows.1.1 * hb'' - rows.2.1 * ha
  exact Prod.ext ((mul_eq_zero.mp h₀).resolve_left hDet)
    ((mul_eq_zero.mp h₁').resolve_left (mul_ne_zero hDet hs))

/-- The stationary strength and shape rank follows from the literal
elliptic expansions with `C¹` cubic remainders on a neighbourhood of
zero strength. The neighbourhood is taken after the observation radius
and reference shape have been fixed. -/
theorem rimSlopes_rank_of_strengthExpansion {A B : ℝ → ℝ} {R S : Param → ℝ}
    {X : Param → Param} {c : ℝ}
    (hA : ContDiffAt ℝ 1 A c) (hB : ContDiffAt ℝ 1 B c)
    (hR : ContDiffAt ℝ 1 R (0,c)) (hS : ContDiffAt ℝ 1 S (0,c))
    (hX : ∀ᶠ q in 𝓝 ((0,c) : Param), X q = (1 + q.1*A q.2 - 7*q.1^2*B q.2 + q.1^3*R q,
      q.1*A q.2 - 14*q.1^2*B q.2 + q.1^3*(R q + S q)))
    (hDet : A c * deriv B c - 2 * B c * deriv A c ≠ 0) :
    ∀ᶠ p in 𝓝 ((0,c) : Param), 0 < p.1 →
      let F := rimSlopesFromMass ∘ X
      DifferentiableAt ℝ F p ∧ (fderiv ℝ F p).ker = ⊥ := by
  let rows := normalizedStrengthRows A B R S
  have hShapeC : ContinuousAt (Prod.snd : Param → ℝ) (0,c) := continuous_snd.continuousAt
  have hRows : ContinuousAt rows (0,c) := by
    have hAp := hA.continuousAt.comp hShapeC
    have hBp := hB.continuousAt.comp hShapeC
    have hAd : ContinuousAt (fun p : Param => deriv A p.2) (0,c) := by
      exact ((hA.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp
        hShapeC
    have hBd : ContinuousAt (fun p : Param => deriv B p.2) (0,c) := by
      exact ((hB.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp
        hShapeC
    have hRp := hR.continuousAt
    have hSp := hS.continuousAt
    have hRd := hR.continuousAt_fderiv one_ne_zero
    have hSd := hS.continuousAt_fderiv one_ne_zero
    unfold rows normalizedStrengthRows
    fun_prop
  have hD : ContinuousAt (fun p => rowDet (rows p).1 (rows p).2) (0,c) := by
    unfold rowDet
    fun_prop
  have hDet₀ : rowDet (rows (0,c)).1 (rows (0,c)).2 ≠ 0 := by
    have he : rowDet (rows (0,c)).1 (rows (0,c)).2 =
        -7 * (A c * deriv B c - 2 * B c * deriv A c) := by
      dsimp only [rows, normalizedStrengthRows, rowDet]
      ring
    rw [he]
    exact mul_ne_zero (by norm_num) hDet
  have hReconstruct : ContinuousAt X (0,c) := by
    have hA' := hA.continuousAt.comp hShapeC
    have hB' := hB.continuousAt.comp hShapeC
    have hR' := hR.continuousAt
    have hS' := hS.continuousAt
    have hC : ContinuousAt (fun q : Param =>
      (1 + q.1*A q.2 - 7*q.1^2*B q.2 + q.1^3*R q,
       q.1*A q.2 - 14*q.1^2*B q.2 + q.1^3*(R q + S q))) (0,c) := by fun_prop
    exact hC.congr (hX.mono fun _ h => h.symm)
  have hX₀ : X (0,c) = (1,0) := by simpa using hX.self_of_nhds
  have hPos : ∀ᶠ p in 𝓝 ((0,c) : Param), 0 < (X p).1 ∧ 0 < 1 - 8 * (X p).2 / (X p).1 := by
    have hψ₀ : 0 < (X (0,c)).1 := by simp [hX₀]
    have hn₀ : 0 < 1 - 8 * (X (0,c)).2 / (X (0,c)).1 := by simp [hX₀]
    have hN : ContinuousAt (fun p => 1 - 8 * (X p).2 / (X p).1) (0,c) :=
      continuousAt_const.sub ((continuousAt_const.mul hReconstruct.snd).div hReconstruct.fst hψ₀.ne')
    exact (hReconstruct.fst.eventually (lt_mem_nhds hψ₀)).and (hN.eventually (lt_mem_nhds hn₀))
  have hShape : Tendsto (Prod.snd : Param → ℝ) (𝓝 (0,c)) (𝓝 c) :=
    continuous_snd.continuousAt
  filter_upwards [hD.eventually_ne hDet₀, hPos, hX.eventually_nhds,
    hShape.eventually (hA.eventually (by simp)), hShape.eventually (hB.eventually (by simp)),
    hR.eventually (by simp), hS.eventually (by simp)] with p hDp hp hex hAp hBp hRp hSp hs
  obtain ⟨hXd,h₁,h₂,h₃,h₄⟩ := rimStrengthRows_actual
    (hAp.differentiableAt one_ne_zero) (hBp.differentiableAt one_ne_zero)
    (hRp.differentiableAt one_ne_zero) (hSp.differentiableAt one_ne_zero) hex
  have hXi := rimStrengthRows_injective hs.ne' hDp h₁ h₂ h₃ h₄
  have hF := ((rimSlopesFromMass_contDiffAt hp.1).differentiableAt one_ne_zero).hasFDerivAt.comp p
    hXd.hasFDerivAt
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.fderiv]
  exact LinearMap.ker_eq_bot.mpr ((rimSlopesFromMass_fderiv_injective hp.1 hp.2).comp hXi)

private theorem rimNewtonPotentials_contDiff_core {χ : Test} (hχ : Completion χ) {b : ℝ}
    (hb : 0 < b) (hCore : ∀ r ∈ Icc 0 b, completionProfile χ r = 1) :
    ContDiff ℝ ∞ (fun sh => radialNewton χ sh b) ∧
      ContDiff ℝ ∞ (fun sh => secondRadialNewton χ sh b) := by
  have hA : ContDiff ℝ ∞ (newtonCentre χ) := by
    rw [show newtonCentre χ = _ from funext (newtonCentre_moments hχ)]
    fun_prop
  constructor
  · rw [show (fun sh => radialNewton χ sh b) = _ from funext
      fun sh => radialNewton_core hχ sh hb hCore]
    fun_prop
  · rw [show (fun sh => secondRadialNewton χ sh b) = _ from funext
      fun sh => secondRadialNewton_core_polynomial hχ sh hb hCore]
    apply (secondNewtonCentre_contDiff hχ).sub
    exact ContDiff.sum fun j _ => (secondSourceCoeff_contDiff hχ j).mul contDiff_const

/-- Supply the full-rank clause of the canonical prior on arbitrarily
small observation rims once the actual initial conformal and lapse
reads have the two signed Newton coefficients. The differentiation is
on the original strength and shape parameters of each diamond. -/
theorem pilotRadialADM_faceSlopes_rank_of_Newton {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : shape ≤ s) (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (z : ℝ → Param → Label) (D : ∀ b p, QG.Canonical.Null.Diamond e b (z b p))
    (F : ∀ b p, PilotRadialADM (D b p))
    (hExpansion : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ R S : Param → ℝ,
      ContDiffAt ℝ 1 R (0,shape) ∧ ContDiffAt ℝ 1 S (0,shape) ∧
      ∀ᶠ q in 𝓝 ((0,shape) : Param),
        let ψ := (F b q).ψ (0,b)
        let n := (F b q).lapse (0,b)
        let a := radialNewton χ q.2 b
        let d := secondRadialNewton χ q.2 b
        (ψ, (1 - n)*ψ/8) = (1 + q.1*a - 7*q.1^2*d + q.1^3*R q,
          q.1*a - 14*q.1^2*d + q.1^3*(R q + S q))) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ p in 𝓝 ((0,shape) : Param), 0 < p.1 →
      let f := fun q => ScalarModel.Stations.faceSlopes (D b q).g b
      DifferentiableAt ℝ f p ∧ (fderiv ℝ f p).ker = ⊥ := by
  obtain ⟨r,hr,hCore⟩ := completionProfile_core hχ
  have hbI : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioo 0 r := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with b hp hlt
    exact ⟨hp,hlt⟩
  filter_upwards [hbI, rimStrengthShapeCoefficient_eventually_ne_zero hχ hShape hSmall,
    hExpansion] with b hb hDet ⟨R,S,hR,hS,hX⟩
  let X (q : Param) : Param :=
    let ψ := (F b q).ψ (0,b)
    (ψ, (1 - (F b q).lapse (0,b))*ψ/8)
  obtain ⟨hA,hB⟩ := rimNewtonPotentials_contDiff_core hχ hb.1
    (fun y hy => hCore y ⟨(neg_lt_zero.mpr hr).trans_le hy.1, hy.2.trans_lt hb.2⟩)
  have hRank := rimSlopes_rank_of_strengthExpansion
    ((hA.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)
    ((hB.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt) hR hS hX hDet
  have hF : (fun q => ScalarModel.Stations.faceSlopes (D b q).g b) = rimSlopesFromMass ∘ X :=
    funext fun q => pilotRadialADM_faceSlopes (F b q) hb.1
  simpa only [hF] using hRank

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
