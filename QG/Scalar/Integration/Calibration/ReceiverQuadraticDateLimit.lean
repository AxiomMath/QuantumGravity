import QG.Scalar.Integration.Calibration.ReceiverFiniteTraceDecay
import QG.Scalar.Integration.Calibration.ReceiverWindowPhysicalMoment

/-! Compact-date comparison of the physical trace with its finite
quadratic receiver reading. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Scalar.Fields

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

/-- On the original date set, a fixed logarithmic bound on the column mass
and sixth moment scaled by `(L ^ p)²` with `p > 2` gives uniform decay of
the physical remainder. The quadratic readings use the first two graph
columns on exactly the entered vectors. -/
theorem receiverQuadraticDateLimit (h : Canonical.BH.Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ a₁ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (dates : Set ℝ)
    (a : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℕ → x.H.E) (B : ℝ) (k : ℕ)
    {p : ℝ} (hp : 2 < p)
    (hCases : ∀ᶠ q in atTop ×ˢ 𝓟 dates,
      let L := length c q.1
      a q ∈ Icc a₀ a₁ ∧ Summable (fun i => ‖v q i‖ ^ 2) ∧
        (∀ i, Integrable (fun t => |t / L - a q| ^ 6) (x.F.energy.law (v q i))) ∧
        Summable (fun i => ∫ t, |t / L - a q| ^ 6 ∂x.F.energy.law (v q i)) ∧
        (∑' i, ‖v q i‖ ^ 2) + (L ^ p) ^ 2 * (∑' i, ∫ t, |t / L - a q| ^ 6 ∂x.F.energy.law (v q i)) ≤
          B * rareReturn_annularLog δ L ^ k) :
    ∃ u₁ u₂ : ℝ × ℝ → ℕ → x.H.E,
      (∀ᶠ q in atTop ×ˢ 𝓟 dates,
        let d (t : ℝ) := ((t / length c q.1 - a q : ℝ) : ℂ)
        ∀ i, Graph (x.F.energy.mult d) (v q i) (u₁ q i) ∧
          Graph (x.F.energy.mult (d ^ 2)) (v q i) (u₂ q i)) ∧
      Tendsto (fun q =>
        let L := length c q.1
        let I := receiverDyadicAperture s (L * a q / c.mass)
        let n (j i : ℕ) :=
          receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) (a q) (v q i) (u₁ q i) (u₂ q i)
        let w (j i : ℕ) :=
          receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) (a q) (v q i) (u₁ q i) (u₂ q i)
        let N j := ∑' i, (ev (n j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
        let W j := ∑' i, (ev (w j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
        L * c.mass * ∑ j ∈ I, ((∑' i, Canonical.BH.corrected h j (v q i)) - r j * (N j - W j)))
        (atTop ×ˢ 𝓟 dates) (𝓝 0) := by
  classical
  let l : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 dates
  let L (q : ℝ × ℝ) := length c q.1
  have hLength : Tendsto (length c) atTop atTop := by
    unfold length
    exact tendsto_id.atTop_mul_const (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hL : Tendsto L l atTop := hLength.comp tendsto_fst
  obtain ⟨C, hC, hTaylor⟩ := receiverFiniteQuadraticTrace_of_scaledMoment (a₁ := a₁) h hSchedule ha₀
  let graph (q : ℝ × ℝ) (u₁ u₂ : ℕ → x.H.E) : Prop :=
    let d (t : ℝ) := ((t / L q - a q : ℝ) : ℂ)
    ∀ i, Graph (x.F.energy.mult d) (v q i) (u₁ i) ∧ Graph (x.F.energy.mult (d ^ 2)) (v q i) (u₂ i)
  let error (q : ℝ × ℝ) (u₁ u₂ : ℕ → x.H.E) : ℝ :=
    let I := receiverDyadicAperture s (L q * a q / c.mass)
    let n (j i : ℕ) :=
      receiverWindowQuadratic (fun t => s.χ j (L q * t / c.mass)) (a q) (v q i) (u₁ i) (u₂ i)
    let w (j i : ℕ) :=
      receiverWindowQuadratic (fun t => h.ξ ((L q * t / c.mass) / r j)) (a q) (v q i) (u₁ i) (u₂ i)
    let N j := ∑' i, (ev (n j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
    let W j := ∑' i, (ev (w j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
    L q * c.mass * ∑ j ∈ I, ((∑' i, Canonical.BH.corrected h j (v q i)) - r j * (N j - W j))
  let P (q : ℝ × ℝ) (u₁ u₂ : ℕ → x.H.E) : Prop :=
    graph q u₁ u₂ ∧ |error q u₁ u₂| ≤ (C * B) * (rareReturn_annularLog δ (L q) ^ k / L q ^ (p - 2))
  have hExists : ∀ᶠ q in l, ∃ u₁ u₂, P q u₁ u₂ := by
    filter_upwards [hL.eventually_ge_atTop 1, hCases] with q hOne hData
    obtain ⟨ha, hv, hInt, hSum, hBound⟩ := hData
    have hPos : 0 < L q := zero_lt_one.trans_le hOne
    have hD : 1 ≤ L q ^ p := Real.one_le_rpow hOne (by linarith)
    obtain ⟨u₁, u₂, hGraph, hError⟩ := hTaylor hPos ha hD (v q) hv hInt hSum
    refine ⟨u₁, u₂, hGraph, hError.trans ?_⟩
    have hRatio : L q ^ (2 : ℕ) / L q ^ p = (L q ^ (p - 2))⁻¹ := by
      rw [Real.rpow_sub hPos, inv_div]
      norm_num
    rw [hRatio]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound hC)
      (by positivity)).trans_eq (by ring)
  let u₁ (q : ℝ × ℝ) := if hq : ∃ z₁ z₂, P q z₁ z₂ then hq.choose else 0
  let u₂ (q : ℝ × ℝ) := if hq : ∃ z₁ z₂, P q z₁ z₂ then hq.choose_spec.choose else 0
  have hP : ∀ᶠ q in l, P q (u₁ q) (u₂ q) := hExists.mono fun q hq => by
    simpa only [u₁, u₂, dite_eq_left hq] using hq.choose_spec.choose_spec
  refine ⟨u₁, u₂, hP.mono (fun _ hp => hp.1), ?_⟩
  have hlog := ((receiverAnnularLog_div_rpow_tendsto hδ (sub_pos.mpr hp) k).comp hL).const_mul (C * B)
  rw [mul_zero] at hlog
  apply squeeze_zero_norm' _ (by simpa only [Function.comp_def] using hlog)
  exact hP.mono fun q hp => by simpa only [Real.norm_eq_abs] using hp.2

end QG.Scalar.Integration
