import QG.Scalar.Fields.Flight.Instruments.FlightRimSequence

/-! Uniform convergence of the saturated field on compact sets of vectors. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open QG.Scalar.Measurements.Stations (stationRimField)

set_option autoImplicit false

/-- A Weyl-line comparison uniform over the settings at each scale gives
uniform comparisons for the rim multiplier and its square on compact inputs. -/
theorem flight_rim_uniform {c : Constants} {x : Realized c}
    (D : Canonical.PilotSettings.Design) (w : Field x) {d : ℝ} (hd : 1 ≤ d)
    {α : ℝ → Type*} {f g : ∀ l, α l → Amp}
    (hf : ∀ l i, Amplitude (f l i)) (hg : ∀ l i, Amplitude (g l i))
    (U : ∀ l, α l → Unitary x.H x.H)
    (h : ∀ (t : ℝ) v, ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
      ‖pullOp (U l i) (unitaryOp (w.W (t • f l i))) v - x.F.D (t • g l i) v‖ ≤ ε)
    {V : Set x.H.E} (hV : IsCompact V) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ v ∈ V,
      let X := pullOp (U l i)
        ((w.Φ (f l i)).bounded (fun r => ↑(d * D.saturation (r/d))))
      let Y := stationRimField D w d (g l i)
      ‖X v - Y v‖ ≤ ε ∧ ‖(X^2) v - (Y^2) v‖ ≤ ε := by
  classical
  intro ε hε
  by_contra hUniform
  let m (r : ℝ) : ℂ := ↑(d * D.saturation (r / d))
  have hBad (n : ℕ) : ∃ (l : ℝ) (_ : (n : ℝ) ≤ l) (i : α l) (v : x.H.E),
      v ∈ V ∧
      let X := pullOp (U l i) ((w.Φ (f l i)).bounded m)
      let Y := stationRimField D w d (g l i)
      ‖X v - Y v‖ ≤ ε → ε < ‖(X ^ 2) v - (Y ^ 2) v‖ := by
    obtain ⟨l, hl, hbad⟩ := frequently_atTop.mp (not_eventually.mp hUniform) (n : ℝ)
    dsimp only at hbad
    push Not at hbad
    exact ⟨l, hl, hbad⟩
  choose l hl i v hv hfail using hBad
  obtain ⟨u, _, φ, hφ, hv'⟩ := hV.tendsto_subseq hv
  have hScale := (tendsto_atTop_mono hl tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  let F (n : ℕ) := f (l (φ n)) (i (φ n))
  let G (n : ℕ) := g (l (φ n)) (i (φ n))
  let Z (n : ℕ) := U (l (φ n)) (i (φ n))
  let X (n : ℕ) := pullOp (Z n) ((w.Φ (F n)).bounded m)
  let Y (n : ℕ) := stationRimField D w d (G n)
  have hLine (t : ℝ) : Tendsto (fun n =>
      pullOp (Z n) (unitaryOp (w.W (t • F n))) u - x.F.D (t • G n) u) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hScale.eventually (h t u (δ / 2) (half_pos hδ))] with n hn
    rw [dist_zero_right]
    exact (hn (i (φ n))).trans_lt (half_lt_self hδ)
  obtain ⟨hFixed, hFixedSq⟩ :=
    flight_rim_sequence D w hd (fun n => hf _ (i (φ n))) (fun n => hg _ (i (φ n))) Z u hLine
  have hSat := (D.saturationSmooth 0).continuous
  obtain ⟨B, hB⟩ := D.saturationCompact.exists_bound_of_continuous hSat
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hC : 0 ≤ d * B := mul_nonneg hd₀ ((norm_nonneg _).trans (hB 0))
  have hM (r : ℝ) : ‖m r‖ ≤ d * B := by
    simpa only [m, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd₀] using
      mul_le_mul_of_nonneg_left (hB (r / d)) hd₀
  have hm : IsBoundedBorel m :=
    ⟨(Complex.continuous_ofReal.comp
      (continuous_const.mul (hSat.comp (continuous_id.div_const d)))).measurable, d * B, hM⟩
  have hNorm (A : Spectrum x.H) : ‖A.bounded m‖ ≤ d * B := boundedNorm A hm hC hM
  have hX (n : ℕ) : ‖X n‖ ≤ d * B := by
    apply (X n).opNorm_le_bound hC
    intro z
    change ‖(Z n).symm (((w.Φ (F n)).bounded m) (Z n z))‖ ≤ (d * B) * ‖z‖
    rw [LinearIsometryEquiv.norm_map, ← (Z n).norm_map z]
    exact (((w.Φ (F n)).bounded m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hNorm _) (norm_nonneg _))
  have hY (n : ℕ) : ‖Y n‖ ≤ d * B := hNorm _
  have hDistance := tendsto_iff_norm_sub_tendsto_zero.mp hv'
  have hMoving {A B : ℕ → Op x.H} {C : ℝ}
      (hA : ∀ n, ‖A n‖ ≤ C) (hB : ∀ n, ‖B n‖ ≤ C)
      (ht : Tendsto (fun n => A n u - B n u) atTop (𝓝 0)) :
      Tendsto (fun n => ‖A n (v (φ n)) - B n (v (φ n))‖) atTop (𝓝 0) := by
    have hLimit := (hDistance.const_mul (C + C)).add ht.norm
    rw [mul_zero, norm_zero, add_zero] at hLimit
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hLimit
    let T := A n - B n
    have hT : ‖T‖ ≤ C + C := (norm_sub_le _ _).trans (add_le_add (hA n) (hB n))
    change ‖T (v (φ n))‖ ≤ (C + C) * ‖v (φ n) - u‖ + ‖T u‖
    calc
      _ = ‖T (v (φ n) - u) + T u‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖T (v (φ n) - u)‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ _ := add_le_add
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) le_rfl
  have hMovingRim := hMoving hX hY hFixed
  have hSq (A : Op x.H) (hA : ‖A‖ ≤ d * B) : ‖A ^ 2‖ ≤ (d * B) ^ 2 := by
    rw [pow_two, pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul hA hA (norm_nonneg _) hC)
  have hMovingSq := hMoving (fun n => hSq _ (hX n)) (fun n => hSq _ (hY n)) hFixedSq
  obtain ⟨n, hn, hnSq⟩ :=
    ((hMovingRim.eventually_lt_const hε).and (hMovingSq.eventually_lt_const hε)).exists
  exact (hfail (φ n) hn.le).not_ge hnSq.le

end QG.Scalar.Fields
