import QG.Scalar.Geometry.CalibrationNative.NativeAperture
import QG.Scalar.Geometry.CalibrationNative.OuterSixSphereDifferential

/-! Differential of the prescribed area-six ratio on the actual mesh.
The geometric inputs are the selected solve's ADM mass and radial traces. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.NativeRadialRatio
open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open NativeAperture OuterSixSphereDifferential

section Differential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_inv_comp {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (h : f x ≠ 0) :
    HasFDerivAt (fun p => (f p)⁻¹) ((-((f x)^2)⁻¹) • f') x := by
  apply ((hasFDerivAt_inv h).comp x hf).congr_fderiv
  ext p
  simp [smul_eq_mul, mul_comm]

private theorem norm_fderiv_div_le {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : 0 < g x) :
    ‖fderiv ℝ (fun p => f p / g p) x‖ ≤
      (g x)⁻¹ * ‖fderiv ℝ f x‖ + ‖f x‖ * ((g x)^2)⁻¹ * ‖fderiv ℝ g x‖ := by
  simp only [div_eq_mul_inv]
  rw [(hf.hasFDerivAt.fun_mul (hasFDerivAt_inv_comp hg.hasFDerivAt h.ne')).fderiv]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr h.le), Real.norm_of_nonneg (by positivity : 0 ≤ ((g x)^2)⁻¹)]
  ring_nf
  exact le_rfl

private theorem alongRadius_hasFDerivAt {F : E × ℝ → ℝ} {ρ : E → ℝ} {x : E}
    (hF : DifferentiableAt ℝ F (x, ρ x)) (hρ : DifferentiableAt ℝ ρ x) :
    HasFDerivAt (fun p => F (p, ρ p))
      (fderiv ℝ (fun p => F (p, ρ x)) x +
        deriv (fun r => F (x, r)) (ρ x) • fderiv ℝ ρ x) x := by
  have hLeft := hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (ρ x))
  have hRight := (hF.hasFDerivAt.comp (ρ x) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (ρ x))).hasDerivAt
  apply (hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hρ.hasFDerivAt)).congr_fderiv
  have hLeftEq : fderiv ℝ (fun p => F (p, ρ x)) x = _ := hLeft.fderiv
  have hRightEq : deriv (fun r => F (x, r)) (ρ x) = _ := hRight.deriv
  rw [hLeftEq, hRightEq]
  ext v
  change fderiv ℝ F (x, ρ x) (v, fderiv ℝ ρ x v) =
    fderiv ℝ F (x, ρ x) (v, 0) + fderiv ℝ F (x, ρ x) (0, 1) * fderiv ℝ ρ x v
  rw [show (v, fderiv ℝ ρ x v) = (v, 0) + (fderiv ℝ ρ x v) • (0, 1) by simp,
    map_add, map_smul, smul_eq_mul, mul_comm (fderiv ℝ ρ x v)]

private theorem norm_fderiv_alongRadius_le {F : E × ℝ → ℝ} {ρ : E → ℝ} {x : E}
    (hF : DifferentiableAt ℝ F (x, ρ x)) (hρ : DifferentiableAt ℝ ρ x) :
    ‖fderiv ℝ (fun p => F (p, ρ p)) x‖ ≤
      ‖fderiv ℝ (fun p => F (p, ρ x)) x‖ +
        ‖deriv (fun r => F (x, r)) (ρ x)‖ * ‖fderiv ℝ ρ x‖ := by
  rw [(alongRadius_hasFDerivAt hF hρ).fderiv]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul])

end Differential

variable {s : Schedule} {j : ℕ}

def datum (S : Stage s j) (p : Coeff S) : Amp := S.radialData (amplitude S p)
def conformalTrace (S : Stage s j) (p : Coeff S) : ℝ → ℝ := S.conformal (datum S p)
def adm (S : Stage s j) (p : Coeff S) : ℝ := mass (conformalTrace S p)
def radius (S : Stage s j) (p : Coeff S) : ℝ := root (conformalTrace S) p
def areal (S : Stage s j) (p : Coeff S × ℝ) : ℝ :=
  areaRadius (conformalTrace S p.1) p.2

def curvatureTrace (S : Stage s j) (p : Coeff S × ℝ) : ℝ :=
  angularCurvature (datum S p.1) (S.solve (datum S p.1)) p.2

def area (S : Stage s j) (p : Coeff S × ℝ) : ℝ :=
  areaMass (datum S p.1) (S.solve (datum S p.1)) (conformalTrace S p.1) p.2

def ratio (S : Stage s j) (p : Coeff S) : ℝ :=
  S.six (amplitude S p) / aperture S p

theorem area_contDiffAt (S : Stage s j) (p : Coeff S × ℝ) (k : ℕ)
    (hψ : ContDiffAt ℝ (↑k + 1) (Function.uncurry (conformalTrace S)) p)
    (hK : ContDiffAt ℝ k (curvatureTrace S) p)
    (hPos : 0 < conformalTrace S p.1 p.2) :
    ContDiffAt ℝ k (area S) p := by
  let ψ := Function.uncurry (conformalTrace S)
  have hR : ContDiffAt ℝ (↑k + 1) (areal S) p := contDiffAt_snd.mul (hψ.pow 2)
  have hdr : ContDiffAt ℝ k (fun u : Coeff S × ℝ => deriv (areaRadius (conformalTrace S u.1)) u.2) p := by
    have h : ContDiffAt ℝ (↑k + 1)
        (Function.uncurry (fun u : Coeff S × ℝ => fun ρ : ℝ => areal S (u.1, ρ))) (p, p.2) :=
      hR.comp (p, p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd : ContDiffAt ℝ k
        (fun u : Coeff S × ℝ => fderiv ℝ (fun ρ => areal S (u.1, ρ)) u.2) p := h.fderiv contDiffAt_snd le_rfl
    simpa only [fderiv_apply_one_eq_deriv, areal] using hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hk : (↑k : ℕ∞ω) ≤ ↑k + 1 := by simp
  have hψk := hψ.of_le hk
  have he := hdr.div (hψk.pow 2) (pow_ne_zero 2 hPos.ne')
  have hn := ((hR.of_le hk).mul hK).div (hψk.pow 4) (pow_ne_zero 4 hPos.ne')
  exact ((hR.of_le hk).div_const 2).mul
    (((contDiffAt_const (c := (1 : ℝ))).sub (he.pow 2)).add (hn.pow 2))

/-- Differentiation of the exact area-six radius on the installed germ.
The norm retains the signed fixed-radius derivative difference. -/
theorem radius_contDiffAt_and_norm_le (S : Stage s j) (p₀ : Coeff S) (k : ℕ)
    (hSolve : ∀ᶠ p in 𝓝 p₀, regularSolve (datum S p) (S.solve (datum S p)) (conformalTrace S p) ∧
      0 < adm S p)
    (hM : ContDiffAt ℝ (↑k + 1) (adm S) p₀)
    (hR : ContDiffAt ℝ (↑k + 1) (areal S) (p₀, radius S p₀)) :
    ContDiffAt ℝ (↑k + 1) (radius S) p₀ ∧
      ‖fderiv ℝ (radius S) p₀‖ ≤ 2 *
        ‖(6 : ℝ) • fderiv ℝ (adm S) p₀ - fderiv ℝ (fun p => areal S (p, radius S p₀)) p₀‖ := by
  have hn : (↑k + 1 : ℕ∞ω) ≠ 0 := by positivity
  have hm : ContDiffAt ℝ (↑k + 1) (fun p : Coeff S × ℝ => adm S p.1) (p₀, radius S p₀) :=
    ContDiffAt.comp (g := adm S) (p₀, radius S p₀) hM contDiffAt_fst
  have hEq : ContDiffAt ℝ (↑k + 1) (equation (conformalTrace S)) (p₀, radius S p₀) :=
    hR.sub ((contDiffAt_const (c := (6 : ℝ))).mul hm)
  have hs : ∀ᶠ p in 𝓝 p₀, ∃ q a, regularSolve q a (conformalTrace S p) ∧ 0 < mass (conformalTrace S p) :=
    hSolve.mono fun p h => ⟨datum S p, S.solve (datum S p), h⟩
  obtain ⟨hρ, hBound⟩ := root_contDiffAt_and_norm_fderiv hs hM.continuousAt hEq
  refine ⟨hρ, ?_⟩
  let ρ₀ := radius S p₀
  have hComm := ((hEq.differentiableAt hn).hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) p₀ ρ₀)).fderiv
  have hPart : HasFDerivAt (fun p => areal S (p, ρ₀))
      (fderiv ℝ (fun p => areal S (p, ρ₀)) p₀) p₀ :=
    ((hR.differentiableAt hn).hasFDerivAt.comp (g := areal S) p₀
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p₀ ρ₀)).differentiableAt.hasFDerivAt
  have hSub := (hPart.sub ((hM.differentiableAt hn).hasFDerivAt.const_mul 6)).fderiv
  have hLeft : (fderiv ℝ (equation (conformalTrace S)) (p₀, ρ₀)).comp
      (ContinuousLinearMap.inl ℝ (Coeff S) ℝ) =
        fderiv ℝ (fun p => areal S (p, ρ₀)) p₀ - (6 : ℝ) • fderiv ℝ (adm S) p₀ := by
    exact hComm.symm.trans hSub
  change ‖fderiv ℝ (radius S) p₀‖ ≤ _
  refine hBound.trans_eq ?_
  change 2 * ‖(fderiv ℝ (equation (conformalTrace S)) (p₀, ρ₀)).comp
    (ContinuousLinearMap.inl ℝ (Coeff S) ℝ)‖ = _
  rw [hLeft, norm_sub_rev]

/-- At an active coefficient with a regular selected solve on a germ,
smooth ADM mass and joint conformal and curvature traces supply the
regularity of the prescribed ratio. The first derivative retains all
aperture, ADM, fixed-radius area and radial area costs. -/
theorem ratio_contDiffAt_and_norm_le (S : Stage s j) (p₀ : Coeff S) (k : ℕ)
    (hD : 0 < aperture S p₀)
    (hSolve : ∀ᶠ p in 𝓝 p₀, regularSolve (datum S p) (S.solve (datum S p)) (conformalTrace S p) ∧
      0 < adm S p)
    (hM : ContDiffAt ℝ (↑k + 2) (adm S) p₀)
    (hψ : ContDiffAt ℝ (↑k + 2) (Function.uncurry (conformalTrace S)) (p₀, radius S p₀))
    (hK : ContDiffAt ℝ (↑k + 1) (curvatureTrace S) (p₀, radius S p₀)) :
    let r₀ := radius S p₀
    let M := adm S p₀
    let D := aperture S p₀
    let H := area S (p₀, r₀)
    let Cρ := 2 * ‖(6 : ℝ) • fderiv ℝ (adm S) p₀ - fderiv ℝ (fun p => areal S (p, r₀)) p₀‖
    let CH := ‖fderiv ℝ (fun p => area S (p, r₀)) p₀‖ +
      ‖deriv (fun r => area S (p₀, r)) r₀‖ * Cρ
    ContDiffAt ℝ (↑k + 1) (ratio S) p₀ ∧
      ‖fderiv ℝ (ratio S) p₀‖ ≤ D⁻¹ * (M⁻¹ * CH +
        ‖H‖ * (M^2)⁻¹ * ‖fderiv ℝ (adm S) p₀‖) +
        ‖1 - H / M‖ * (D^2)⁻¹ * ‖fderiv ℝ (aperture S) p₀‖ := by
  dsimp only
  let r₀ := radius S p₀
  obtain ⟨hs₀, hm₀⟩ := hSolve.self_of_nhds
  have hψpos : 0 < conformalTrace S p₀ r₀ := by
    have hr₀ : 0 < r₀ := (regularSolve_outerSixSphere hs₀ hm₀).1.1.1
    have hn : ‖radialPoint r₀‖ = r₀ := by
      simp [radialPoint, norm_smul, axis, abs_of_pos hr₀]
    simpa only [hn] using (hs₀.2.2.1 (radialPoint r₀)).1
  have hn : (↑k + 1 : ℕ∞ω) ≠ 0 := by positivity
  have hk : ((↑(k + 1) : ℕ∞ω)) = ↑k + 1 := by
    exact_mod_cast (Nat.cast_succ k)
  have hk' : ((↑(k + 1) : ℕ∞ω)) + 1 = ↑k + 2 := by rw [hk, add_assoc, one_add_one_eq_two]
  have hkLe : (↑k + 1 : ℕ∞ω) ≤ ↑k + 2 := by gcongr; norm_num
  have hAreal : ContDiffAt ℝ (↑k + 2) (areal S) (p₀, r₀) := contDiffAt_snd.mul (hψ.pow 2)
  obtain ⟨hρ, hρBound⟩ := radius_contDiffAt_and_norm_le S p₀ k hSolve (hM.of_le hkLe) (hAreal.of_le hkLe)
  have hArea := area_contDiffAt S (p₀, r₀) (k + 1) (hk' ▸ hψ) (hk.symm ▸ hK) hψpos
  rw [hk] at hArea
  have hB : ContDiffAt ℝ (↑k + 1) (fun p => area S (p, radius S p)) p₀ :=
    ContDiffAt.comp (g := area S) p₀ hArea (contDiffAt_id.prodMk hρ)
  have hQuot : ContDiffAt ℝ (↑k + 1) (fun p => area S (p, radius S p) / adm S p) p₀ :=
    hB.div (hM.of_le hkLe) hm₀.ne'
  have hQ := (contDiffAt_const (c := (1 : ℝ))).sub hQuot
  have hDs := (aperture_contDiff S (k + 1)).1.contDiffAt (x := p₀)
  rw [hk] at hDs
  refine ⟨hQ.div hDs hD.ne', ?_⟩
  have hdM := (hM.of_le hkLe).differentiableAt hn
  have hdB : DifferentiableAt ℝ (fun p => area S (p, radius S p)) p₀ := hB.differentiableAt hn
  have hi := norm_fderiv_alongRadius_le (hArea.differentiableAt hn) (hρ.differentiableAt hn)
  have hQBound := norm_fderiv_div_le hdB hdM hm₀
  have hQDeriv := (hQuot.differentiableAt hn).hasFDerivAt
  have hQNorm : ‖fderiv ℝ (fun p => 1 - area S (p, radius S p) / adm S p) p₀‖ =
      ‖fderiv ℝ (fun p => area S (p, radius S p) / adm S p) p₀‖ := by
    rw [(hQDeriv.const_sub 1).fderiv, norm_neg, hQDeriv.fderiv]
  refine (norm_fderiv_div_le (hQ.differentiableAt hn) (hDs.differentiableAt hn) hD).trans ?_
  rw [hQNorm]
  gcongr
  exact hQBound.trans (by gcongr; exact hi.trans (by gcongr))

end QG.Scalar.Geometry.NativeRadialRatio
