import QG.Scalar.Geometry.Spacetime.RobustCausalPiece
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Strict time displacements of causal pieces with controlled variation of
the cone along the displaced trace. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem metricPair_add_scaled (M : Tensor) (r : ℝ) (v w : Four) :
    metricPair M (v + r • w) (v + r • w) =
      metricPair M v v + r * (metricPair M v w + metricPair M w v) +
        r ^ 2 * metricPair M w w := by
  simp only [metricPair, ← coordinate_apply, map_add, map_smul, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem exponential_delay {L κ ε : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ ν : ℝ → ℝ, ContDiff ℝ 1 δ ∧ δ 0 = 0 ∧ δ 1 = ε ∧
      (∀ t, HasDerivAt δ (ν t) t) ∧ (∀ t, 0 < ν t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ Icc 0 ε) ∧ (∀ t, L * δ t ≤ κ * ν t) := by
  let μ := 1 + L/κ
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hd : 0 < Real.exp μ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hμ)
  let θ := ε / (Real.exp μ - 1)
  have hθ : 0 < θ := div_pos hε hd
  have hθd : θ * (Real.exp μ - 1) = ε := div_mul_cancel₀ _ hd.ne'
  let δ : ℝ → ℝ := fun t => θ * (Real.exp (μ*t)-1)
  let δ' : ℝ → ℝ := fun t => θ * μ * Real.exp (μ*t)
  have hδ : ContDiff ℝ 1 δ := by dsimp [δ]; fun_prop
  have hδD (t : ℝ) : HasDerivAt δ (δ' t) t := by
    have hLinear : HasDerivAt (fun s : ℝ => μ*s) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    simpa [δ,δ',mul_left_comm,mul_comm,mul_assoc] using
      (hLinear.exp.sub_const 1).const_mul θ
  have hδpos (t : ℝ) : 0 < δ' t := by dsimp [δ']; positivity
  have hδsmall {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : δ t ∈ Icc 0 ε := by
    have h₁ : 1 ≤ Real.exp (μ*t) := Real.one_le_exp_iff.mpr (mul_nonneg hμ.le ht.1)
    have h₂ : Real.exp (μ*t) ≤ Real.exp μ := Real.exp_le_exp.mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hμ.le)
    exact ⟨mul_nonneg hθ.le (sub_nonneg.mpr h₁),
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ 1) hθ.le).trans (hθd.le)⟩
  have hBudget (t : ℝ) : L * δ t ≤ κ * δ' t := by
    have hκμ : κ * μ = κ + L := by dsimp [μ]; field_simp
    have he : κ * δ' t - L * δ t = κ * θ * Real.exp (μ*t) + L * θ := by
      dsimp [δ,δ']
      calc
        _ = (κ * μ - L) * θ * Real.exp (μ*t) + L * θ := by ring
        _ = _ := by rw [hκμ]; ring
    linarith only [he,mul_nonneg (mul_nonneg hκ.le hθ.le) (Real.exp_pos (μ * t)).le,mul_nonneg hL hθ.le]
  exact ⟨δ,δ',hδ,by simp [δ],by simp [δ,hθd],hδD,hδpos,fun _ ht => hδsmall ht,hBudget⟩

private theorem robust_of_vertical_delay {c : Constants} {A : Wait} (hS : SolvedWait c A)
    {f : ℝ → Four} (hf : ContDiff ℝ 1 f) {δ ν : ℝ → ℝ} (hδ : ContDiff ℝ 1 δ)
    (hδD : ∀ t, HasDerivAt δ (ν t) t) (hPos : ∀ t, 0 < ν t) {L κ : ℝ}
    (hTime : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (deriv f t).1)
    (hTrace : ∀ t ∈ Icc (0 : ℝ) 1,
      let q := f t + δ t • ((1,0) : Four)
      let v := deriv f t
      q.1 ∈ A.times ∧ metricPair (A.metric q) (1,0) (1,0) < 0 ∧
        metricPair (A.metric q) v v ≤ L * |δ t| * v.1 ∧
        metricPair (A.metric q) v (1,0) + metricPair (A.metric q) (1,0) v ≤ -κ * v.1)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, L * |δ t| ≤ κ * ν t) :
    ∀ᶠ z : Four × Four in 𝓝 (f 0 + δ 0 • ((1,0) : Four),f 1 + δ 1 • ((1,0) : Four)),
      causalPiece A.metric A.times z.1 z.2 := by
  let F := fun t => f t + δ t • ((1,0) : Four)
  have hF : ContDiff ℝ 1 F := hf.add (hδ.smul contDiff_const)
  apply eventually_causalPiece_of_strict_path hS hF
  intro t ht
  obtain ⟨hT,hVert,hBase,hCross⟩ := hTrace t ht
  have hFDeriv : HasDerivAt F (deriv f t + ν t • ((1,0) : Four)) t :=
    ((hf.differentiable one_ne_zero) t).hasDerivAt.add ((hδD t).smul_const (1,0))
  rw [hFDeriv.deriv]
  refine ⟨hT,?_,?_⟩
  · simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one] using
      add_pos_of_nonneg_of_pos (hTime t ht) (hPos t)
  rw [metricPair_add_scaled]
  have hMix := mul_le_mul_of_nonneg_left hCross (hPos t).le
  have hQuad := mul_neg_of_pos_of_neg (sq_pos_of_pos (hPos t)) hVert
  have hLin := mul_le_mul_of_nonneg_right (hBudget t ht) (hTime t ht)
  change metricPair (A.metric (F t)) (deriv f t) (deriv f t) +
    ν t * (metricPair (A.metric (F t)) (deriv f t) (1,0) +
      metricPair (A.metric (F t)) (1,0) (deriv f t)) +
    ν t ^ 2 * metricPair (A.metric (F t)) (1,0) (1,0) < 0
  exact lt_of_le_of_lt (add_le_add (add_le_add hBase hMix) (le_refl _))
    (by linarith only [hQuad,hLin])

/-- A positive exponential time displacement keeps the initial endpoint
fixed and makes every tangent strictly future timelike. The metric variation
and mixed-pair controls are required only on the vertical trace of the
original piece. -/
theorem causalPiece_pushup_of_trace_bounds {c : Constants} {A : Wait} (hS : SolvedWait c A)
    {f : ℝ → Four} (hf : ContDiff ℝ 1 f) {ρ L κ : ℝ}
    (hL : 0 ≤ L) (hκ : 0 < κ)
    (hTime : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (deriv f t).1)
    (hTrace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc 0 ρ,
      let q := f t + d • ((1,0) : Four)
      let v := deriv f t
      q.1 ∈ A.times ∧ metricPair (A.metric q) (1,0) (1,0) < 0 ∧
        metricPair (A.metric q) v v ≤ L * d * v.1 ∧
        metricPair (A.metric q) v (1,0) + metricPair (A.metric q) (1,0) v ≤ -κ * v.1)
    {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∀ᶠ z : Four × Four in 𝓝 (f 0,f 1 + ε • ((1,0) : Four)), causalPiece A.metric A.times z.1 z.2 := by
  obtain ⟨δ,ν,hδ,hδ₀,hδ₁,hδD,hPos,hRange,hBudget⟩ := exponential_delay hL hκ hε
  have h := robust_of_vertical_delay hS hf hδ hδD hPos hTime
    (fun t ht => by
      have ht' := hRange t ht
      simpa only [abs_of_nonneg ht'.1] using hTrace t ht (δ t) ⟨ht'.1,ht'.2.trans hερ⟩)
    (fun t ht => by simpa only [abs_of_nonneg (hRange t ht).1] using hBudget t)
  simpa only [hδ₀,hδ₁,zero_smul,add_zero] using h

/-- Moving the initial endpoint a little earlier, with a negative displacement
whose magnitude decays toward the terminal endpoint, gives the other form
of strict timelike endpoint push-up. -/
theorem causalPiece_past_pushup_of_trace_bounds {c : Constants} {A : Wait} (hS : SolvedWait c A)
    {f : ℝ → Four} (hf : ContDiff ℝ 1 f) {ρ L κ : ℝ}
    (hL : 0 ≤ L) (hκ : 0 < κ)
    (hTime : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (deriv f t).1)
    (hTrace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc 0 ρ,
      let q := f t - d • ((1,0) : Four)
      let v := deriv f t
      q.1 ∈ A.times ∧ metricPair (A.metric q) (1,0) (1,0) < 0 ∧
        metricPair (A.metric q) v v ≤ L * d * v.1 ∧
        metricPair (A.metric q) v (1,0) + metricPair (A.metric q) (1,0) v ≤ -κ * v.1)
    {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∀ᶠ z : Four × Four in 𝓝 (f 0 - ε • ((1,0) : Four),f 1), causalPiece A.metric A.times z.1 z.2 := by
  obtain ⟨δ,ν,hδ,hδ₀,hδ₁,hδD,hPos,hRange,hBudget⟩ := exponential_delay hL hκ hε
  let d : ℝ → ℝ := fun t => -δ (1-t)
  have hd : ContDiff ℝ 1 d := (hδ.comp (contDiff_const.sub contDiff_id)).neg
  have hdD (t : ℝ) : HasDerivAt d (ν (1-t)) t := by
    have he := (((hδD (1-t)).comp t ((hasDerivAt_id t).const_sub 1))).neg
    simp only [mul_neg,mul_one,neg_neg] at he
    exact he.congr_of_eventuallyEq (Eventually.of_forall (fun _ => rfl))
  have hRev {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1-t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h := robust_of_vertical_delay hS hf hd hdD (fun t => hPos (1-t)) hTime
    (fun t ht => by
      have ht' := hRange (1-t) (hRev ht)
      simpa only [d,neg_smul,← sub_eq_add_neg,abs_neg,abs_of_nonneg ht'.1] using
        hTrace t ht (δ (1-t)) ⟨ht'.1,ht'.2.trans hερ⟩)
    (fun t ht => by
      simpa only [d,abs_neg,abs_of_nonneg (hRange (1-t) (hRev ht)).1] using hBudget (1-t))
  simpa only [d,sub_zero,hδ₁,sub_self,hδ₀,neg_smul,← sub_eq_add_neg,neg_zero,zero_smul,sub_zero,add_zero]
    using h

end QG.Scalar.Geometry
