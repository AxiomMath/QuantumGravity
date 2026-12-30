import QG.Scalar.Measurements.Stations.Pulses.StationPulseTable
import QG.Scalar.Measurements.Stations.Pulses.StationPulsePullCost

/-! The physical two-flag moment table on a normalized chart. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {H : Hilbert}

theorem StationPulseVariation.mono {F : Unitary H H} {B : Op H} {v x y z : H.E}
    {σ s a b : ℝ} (h : StationPulseVariation F B v x y z σ s a) (hab : a ≤ b) :
    StationPulseVariation F B v x y z σ s b := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  exact ⟨h₁.trans hab,h₂.trans hab,h₃.trans hab,h₄.trans hab,h₅.trans hab,h₆.trans hab,
    h₇.trans hab,h₈.trans hab⟩

private theorem pulseSample_cost {B K σ r ε : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hr : σ*r = 3*K*ε) (hε : 0 ≤ ε) :
    let C := 32*B*(3*K)^3
    K ≤ C ∧ K*ε^2 ≤ σ^2*r^2 ∧ σ*(B*r) ≤ C*ε ∧ σ^2*(B*r^2) ≤ C*ε^2 ∧
    σ^2*(B*(K*ε^3/σ^2)) ≤ C*ε^3 ∧ 4*(8*B*(σ*r)^3) ≤ C*ε^3 := by
  intro C
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₁ : 1 ≤ 3*K := by linarith
  have h₂ : K ≤ 3*K := by linarith
  have h₃ : B ≤ 32*B := by linarith
  have h₄ : 3*K ≤ (3*K)^2 := by simpa using pow_le_pow_right₀ h₁ (show 1 ≤ 2 by decide)
  have h₅ : (3*K)^2 ≤ (3*K)^3 := pow_le_pow_right₀ h₁ (by decide)
  have h₆ : B*(3*K)^2 ≤ C := mul_le_mul h₃ h₅ (by positivity) (by positivity)
  have h₇ : B*(3*K) ≤ C := (mul_le_mul_of_nonneg_left h₄ hB₀).trans h₆
  have h₈ : B*K ≤ C := (mul_le_mul_of_nonneg_left h₂ hB₀).trans h₇
  refine ⟨(le_mul_of_one_le_left hK₀ hB).trans h₈,?_,?_,?_,?_,?_⟩
  · rw [← mul_pow,hr,mul_pow]
    exact mul_le_mul_of_nonneg_right (h₂.trans h₄) (sq_nonneg ε)
  · rw [mul_left_comm,hr,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₇ hε
  · rw [mul_left_comm,← mul_pow,hr,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₆ (sq_nonneg _)
  · by_cases h : σ = 0
    · simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      dsimp only [C]
      positivity
    rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 2 h), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₈ (pow_nonneg hε 3)
  · rw [hr]
    dsimp only [C]
    exact le_of_eq (by ring)

/-- The first, odd second, and even second columns are independent of the
offset s and of its remainder Q. The odd phase is common to all bare inputs.
Only the first-order prefix maps P and the battery levels enter the means. -/
theorem stationPulseSample {B : ℝ} (hB : 1 ≤ B) :
    ∃ L ≥ (1:ℝ), ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {Z K H : Hilbert}
      (T : (ι → ℕ) → K.E → Z.E) (R : AxisIndex ι → Module.End ℂ Z.E),
      StationMomentLadder T R →
      (∀ i u, u ∈ stationMomentCore T → R i u ∈ stationMomentCore T) →
    ∀ (W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
      (P : Bool → Matrix (AxisIndex ι) (AxisIndex κ) ℝ)
      (M D Q : Matrix (AxisIndex κ) (AxisIndex κ) ℝ) (μ : Bool → ℝ)
      {d σ ω ε s : ℝ}, 1 ≤ d → 0 < σ → 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      σ*ω*d ≤ B → |s| ≤ σ → ‖W‖ ≤ B → (∀ i, ‖P i‖ ≤ B) →
      Mᵀ = M → Dᵀ = D → Qᵀ = Q →
      (M.rank:ℝ) ≤ B*d → (D.rank:ℝ) ≤ B*d → (Q.rank:ℝ) ≤ B*d →
      ‖M‖ ≤ B*ω → ‖D‖ ≤ B*ω^2 → ‖Q‖ ≤ B*ω^3 →
      let E := stationMomentCore T
      let C := fun i => P i*M*(P i)ᵀ
      let A := fun i => P i*D*(P i)ᵀ
      let X := (2:ℂ)⁻¹ • (stationMomentShift R (C false) (μ false) -
        stationMomentShift R (C true) (μ true))
      let Y := stationPulseOddMatrix (C false) (C true) (A false) (A true)
      let m := (Y*W).trace
      (∀ i, |(C i*W).trace - μ i| ≤ B*d*ω*ε) →
    ∀ (V : Bool → Unitary Z H) (F : Unitary H H) (O : Op H)
      {G : Spectrum H} {U : ℝ → Unitary H H}, Stone G U → (∀ w, F (F w) = w) →
      (∀ i w, F (V i w) = V (!i) w) →
      (∀ i u, u ∈ E → Graph G.operator (V i u)
        (V i (stationMomentShift R (P i*(M + s • D + s^2 • Q)*(P i)ᵀ) (μ i) u))) →
      (∀ i {n u a}, StationMomentControl E R W n u a →
        ‖O (V i u) - U (-s) (F (U s (V i u)))‖ ≤ 2*a*(B*ε)^n) →
      σ^2 * |m| ≤ L*ε^2 ∧ ∀ v, StationMomentControl E R W 3 v B →
        let u := V false v
        let x := V false (X v)
        let y := V false (stationMomentRaw R Y v)
        let z := V false (X (X v))
        σ*‖x‖ ≤ L*ε ∧ σ^2*‖y‖ ≤ L*ε^2 ∧ σ^2*‖z‖ ≤ L*ε^2 ∧
        σ^2*‖y - (m:ℂ) • u‖ ≤ L*ε^3 ∧
        StationPulseVariation F O u x y z σ s (L*ε^3) := by
  obtain ⟨k,hk,hpull⟩ := stationPulsePullCost hB
  let K := max B k
  let L := 32*B*(3*K)^3
  have hBK : B ≤ K := le_max_left _ _
  have hkK : k ≤ K := le_max_right _ _
  have hK : 1 ≤ K := hk.trans hkK
  have hKL : K ≤ L := (pulseSample_cost hB hK
    (show (1:ℝ)*0 = 3*K*0 by ring) le_rfl).1
  refine ⟨L,hK.trans hKL,?_⟩
  intro ι κ _ _ Z I H T R hT hR W P M D Q μ d σ ω ε s hd hσ hω hε hsmall
    hdim hscale hs hW hP hm hD hQ rm rD rQ bM bD bQ E C A X Y m hmean V F O G U hU hF hf hg hcut
  obtain ⟨hcost,hY,bY,bm,by'⟩ := hpull W P M D Q μ hd hσ.le hω hε hdim hscale hW hP
    hm hD hQ rm rD rQ bM bD bQ hmean
  let r := 3*K*ε/σ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have he : σ*r = 3*K*ε := mul_div_cancel₀ _ hσ.ne'
  obtain ⟨_,hy,hx,hz,hy',hres⟩ := pulseSample_cost hB hK he hε
  refine ⟨bm.trans (mul_le_mul_of_nonneg_right (hkK.trans hKL) (sq_nonneg _)),?_⟩
  intro v hv u x y z
  let N := fun i => P i*Q*(P i)ᵀ
  let J := fun i => stationMomentShift R (C i) (μ i)
  let D' := fun i => stationMomentRaw R (A i)
  let S := fun i => stationMomentShift R (C i + s • A i + s^2 • N i) (μ i)
  have hact (i : Bool) : StationMomentStep E R W (J i) r ∧ StationMomentStep E R W (S i) r ∧
      StationMomentStep E R W (S i - J i) (σ*r^2) ∧
      StationMomentStep E R W (S i - (J i + (s:ℂ) • D' i)) (σ^2*r^3) := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hcost i
    exact stationPulseFactors E R W (C i) (A i) (N i) h₀ h₁ h₂ (μ i) hK hε hsmall hσ hs he
      (h₃.trans (mul_le_mul_of_nonneg_right hkK hε))
      (h₄.trans (mul_le_mul_of_nonneg_right hkK (sq_nonneg _)))
      (h₅.trans (mul_le_mul_of_nonneg_right hkK (pow_nonneg hε _)))
  have hgraph (i : Bool) (a : Z.E) (ha : a ∈ E) :
      Graph G.operator (V i a) (V i (S i a)) := by
    simpa only [S,C,A,N,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
      using hg i a ha
  have htail (i : Bool) {n a b} (ha : StationMomentControl E R W n a b) :
      ‖O (V i a) - U (-s) (F (U s (V i a)))‖ ≤ 2*b*(σ*r)^n := by
    have hb := (norm_nonneg a).trans ha.base.2
    apply (hcut i ha).trans
    rw [he]
    have h : B ≤ 3*K := by linarith
    gcongr
  have hodd : (2:ℂ)⁻¹ • (D' false v - D' true v) -
      (Complex.I/4) • (J true (J false v) - J false (J true v)) =
        stationMomentRaw R Y v :=
    stationPulseOddMatrix_action hT hR (C false) (C true) (A false) (A true)
      (hcost false).1 (hcost true).1 (μ false) (μ true) v hv.base.1
  have hraw : StationMomentControl E R W 1 (stationMomentRaw R Y v) (B*r^2) := by
    have hcostY : stationMomentCost W Y 0 ≤ r^2 :=
      (mul_le_mul_iff_right₀ (pow_pos hσ 2)).mp (bY.trans
        ((mul_le_mul_of_nonneg_right hkK (sq_nonneg _)).trans hy))
    simpa only [stationMomentShift, Complex.ofReal_zero, zero_smul, sub_zero]
      using (hv.step Y 0 hY).lower.mono (mul_le_mul_of_nonneg_left hcostY hB₀)
  have htable := stationPulseTable hU hF hf hgraph (fun i => (hact i).2.1)
    (fun i => (hact i).1) (fun i => (hact i).2.2.1) (fun i => (hact i).2.2.2) hs hr hv htail
  dsimp only at htable
  rw [hodd] at htable
  obtain ⟨h₁,h₂,h₃⟩ := htable hraw
  refine ⟨?_,?_,?_,?_,h₃.mono hres⟩
  · rw [show x = V false (X v) from rfl, (V false).norm_map]
    exact (mul_le_mul_of_nonneg_left h₁.base.2 hσ.le).trans hx
  · rw [show y = V false (stationMomentRaw R Y v) from rfl, (V false).norm_map]
    exact (mul_le_mul_of_nonneg_left hraw.base.2 (sq_nonneg _)).trans hz
  · rw [show z = V false (X (X v)) from rfl, (V false).norm_map]
    exact (mul_le_mul_of_nonneg_left h₂.base.2 (sq_nonneg _)).trans hz
  · have hcostY : stationMomentCost W Y m ≤ K*ε^3/σ^2 := by
      rw [le_div_iff₀ (pow_pos hσ 2),mul_comm]
      exact by'.trans (mul_le_mul_of_nonneg_right hkK (pow_nonneg hε 3))
    dsimp only [y,u]
    rw [← map_smul, ← map_sub, (V false).norm_map]
    exact (mul_le_mul_of_nonneg_left
      ((hv.step Y m hY).base.2.trans (mul_le_mul_of_nonneg_left hcostY hB₀)) (sq_nonneg _)).trans hy'

end QG.Scalar.Measurements.Stations
