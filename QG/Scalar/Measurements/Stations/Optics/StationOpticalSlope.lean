import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.ScalarModel.NullFace

/-! The sign of the areal-radius derivative along an incoming optical ray. -/

noncomputable section

open Set Filter
open QG.ScalarModel.Null (Param)
open scoped ContDiff Topology

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- The signed incoming derivative of areal radius stays negative near the axis. -/
theorem stationOpticalSlope {θ : Param} {O : Set (Param × ℝ × ℝ)}
    (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O) {ψ v : Param × ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ O) (hv : ContinuousOn v O)
    (hP : 0 < ψ (θ,0,0)) (hV : 0 < v (θ,0,0)) :
    ∀ᶠ p : Param × ℝ × ℝ in 𝓝 (θ,0,0),
      fderiv ℝ (fun a : ℝ × ℝ => ψ (p.1,a)^2*a.2) p.2 (1,-v p) < 0 := by
  let X := Param × ℝ × ℝ
  let p₀ : X := (θ,0,0)
  let R (p : X) := ψ p ^ 2 * p.2.2
  let W (p : X) : X := (0,1,-v p)
  have hR : ContDiffOn ℝ ∞ R O := (hψ.pow 2).mul contDiffOn_snd.snd
  have hRAt (p : X) (hp : p ∈ O) : DifferentiableAt ℝ R p :=
    (hR.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hW : ContinuousOn W O := continuousOn_const.prodMk
    (continuousOn_const.prodMk hv.neg)
  have hC : ContinuousAt (fun p : X => fderiv ℝ R p (W p)) p₀ :=
    ((hR.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn.clm_apply hW).continuousAt
      (ho.mem_nhds h₀)
  have hAt : fderiv ℝ R p₀ (W p₀) < 0 := by
    have hψ₀ : DifferentiableAt ℝ ψ p₀ :=
      (hψ.contDiffAt (ho.mem_nhds h₀)).differentiableAt (by simp)
    have hPow : DifferentiableAt ℝ (fun p : X => ψ p ^ 2) p₀ := hψ₀.pow 2
    have hProj : HasFDerivAt (fun p : X => p.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Param (ℝ × ℝ))) p₀ :=
      hasFDerivAt_snd.snd
    have hRad : fderiv ℝ R p₀ (W p₀) = ψ p₀ ^ 2 * (-v p₀) := by
      change fderiv ℝ (fun p : X => ψ p ^ 2 * p.2.2) p₀ (W p₀) = _
      rw [fderiv_fun_mul hPow hProj.differentiableAt, hProj.fderiv]
      change ψ p₀ ^ 2 * (-v p₀) + 0 * fderiv ℝ (fun p : X => ψ p ^ 2) p₀ (W p₀) = _
      rw [zero_mul, add_zero]
    rw [hRad]
    exact mul_neg_of_pos_of_neg (pow_pos hP 2) (neg_lt_zero.mpr hV)
  filter_upwards [ho.mem_nhds h₀, hC.eventually_lt_const hAt] with p hp hNeg
  have hSlice : HasFDerivAt (R ∘ fun a : ℝ × ℝ => (p.1,a))
      ((fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ Param (ℝ × ℝ))) p.2 :=
    (hRAt p hp).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  change fderiv ℝ (R ∘ fun a : ℝ × ℝ => (p.1,a)) p.2 (1,-v p) < 0
  rw [hSlice.fderiv]
  exact hNeg

/-- The optical derivative in the incoming direction keeps the sign of the
signed radius derivative. -/
theorem stationOpticalIncreasing {F : ℝ × ℝ → ℝ × ℝ} {ψ v : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) (hψ : DifferentiableAt ℝ ψ (F p))
    (hD : fderiv ℝ (fun q => ψ q ^ 2 * q.2) (F p) (1,-v (F p)) < 0)
    (hB : let B := fderiv ℝ F p (1,-1)
      0 < B.1 ∧ B.2 = -v (F p) * B.1) :
    fderiv ℝ (fun q => ψ (F q)^2 * (F q).2) p (1,-1) < 0 := by
  let R (q : ℝ × ℝ) := ψ q ^ 2 * q.2
  let B := fderiv ℝ F p (1,-1)
  change 0 < B.1 ∧ B.2 = -v (F p) * B.1 at hB
  have hDir : B = B.1 • ((1,-v (F p)) : ℝ × ℝ) := by
    refine Prod.ext (mul_one B.1).symm ?_
    change B.2 = B.1 * -v (F p)
    exact hB.2.trans (mul_comm _ _)
  have hR : DifferentiableAt ℝ R (F p) := (hψ.pow 2).mul differentiableAt_snd
  change fderiv ℝ (R ∘ F) p (1,-1) < 0
  rw [(hR.hasFDerivAt.comp p hF.hasFDerivAt).fderiv]
  change fderiv ℝ R (F p) B < 0
  rw [hDir, map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hB.1 hD

end QG.Scalar.Measurements.Stations
