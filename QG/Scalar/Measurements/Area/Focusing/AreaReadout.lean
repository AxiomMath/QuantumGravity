import QG.Canonical.AreaSource
import QG.Recognition.Spectral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Clipping and mesh limits for the physical sourced area readout. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal Convolution InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null Canonical.AreaSource

variable {c : Constants} {x : Realized c} {I : Band} {Y : Profile}

private theorem fieldLaw_finite (D : Spectrum x.H) (v : x.H.E) :
    IsFiniteMeasure (fieldLaw D v) := by
  let := D.finite v
  unfold fieldLaw
  infer_instance

private theorem blankLaw_mass (D : Spectrum x.H) :
    (fieldLaw D x.o).real univ = 1 := by
  have hNorm : ‖x.o‖ = 1 := by
    have h := congrArg Complex.re x.D.S.normalized
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
    nlinarith [norm_nonneg x.o]
  have hm : Measurable (fun t : ℝ => c.hbar*t) := by fun_prop
  rw [fieldLaw, measureReal_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    ← measureReal_def, QG.Recognition.lawMass, hNorm, one_pow]

private theorem integrable_of_fourth_id {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (fun t => |t|^4) μ) : Integrable (fun t => t) μ :=
  (h.add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs]
    change |t| ≤ |t|^4 + 1
    nlinarith [sq_nonneg (|t| - 1/2), sq_nonneg (|t|^2 - 1/2)])

private theorem integrable_of_fourth_centered {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (fun t => |t|^4) μ) (m : ℝ) :
    Integrable (fun t => (t-m)^2) μ := by
  have hBound : Integrable (fun t : ℝ => 2 * (|t|^4 + (1 + m^2))) μ :=
    (h.add (integrable_const (1 + m^2))).const_mul 2
  refine hBound.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have ht : |t|^4 = t^4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
  rw [ht]
  nlinarith [sq_nonneg (t+m), sq_nonneg (t^2 - 1/2)]

private theorem clipped_read (D : Spectrum x.H) (v : x.H.E) (m : ℝ) {cap : ℝ}
    (hc : 0 ≤ cap) :
    (ev v (centredSquare D m cap)).re = ∫ t, min cap ((t-m)^2) ∂fieldLaw D v := by
  let f (t : ℝ) : ℂ := ↑(min cap ((c.hbar*t-m)^2))
  have hf : IsBoundedBorel f := by
    refine ⟨(by fun_prop), cap, fun t => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (le_min hc (sq_nonneg _))]
    exact min_le_left _ _
  change (ev v (D.bounded f)).re = _
  rw [ev, QG.Recognition.boundedDiag D hf]
  change (∫ t, (↑(min cap ((c.hbar*t-m)^2)) : ℂ) ∂D.law v).re = _
  have hReal := integral_complex_ofReal (μ := D.law v)
    (f := fun t : ℝ => min cap ((c.hbar*t-m)^2))
  rw [hReal, Complex.ofReal_re]
  symm
  exact integral_map (by fun_prop : Measurable (fun t : ℝ => c.hbar*t)).aemeasurable
    (by fun_prop)

private theorem clipped_integral_tendsto {μ : Measure ℝ} {m : ℝ}
    (h : Integrable (fun t => (t-m)^2) μ) :
    Tendsto (fun cap : ℝ => ∫ t, min cap ((t-m)^2) ∂μ) atTop
      (𝓝 (∫ t, (t-m)^2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => (t-m)^2)
    (Eventually.of_forall fun cap => by fun_prop) ?_ h (ae_of_all _ fun t => ?_)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with cap hc
    exact ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (le_min hc (sq_nonneg _))]
      exact min_le_right _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ((t-m)^2)] with cap hc
    exact (min_eq_right hc).symm

private theorem shifted_squared_read {D : Spectrum x.H} {u : x.H.E} {s : ℝ}
    (h : Shift D u s) :
    (∫ t, (t-blankMean D)^2 ∂fieldLaw D u) -
      (∫ t, (t-blankMean D)^2 ∂fieldLaw D x.o) = s^2 := by
  let μ := fieldLaw D x.o
  let : IsFiniteMeasure μ := fieldLaw_finite D x.o
  let m := blankMean D
  have hFirst : Integrable (fun t : ℝ => t) μ := integrable_of_fourth_id h.1
  have hCenter : Integrable (fun t => t-m) μ := hFirst.sub (integrable_const m)
  have hSquare : Integrable (fun t => (t-m)^2) μ := integrable_of_fourth_centered h.1 m
  have hMass : μ.real univ = 1 := blankLaw_mass D
  have hMean : (∫ t, t-m ∂μ) = 0 := by
    rw [integral_sub hFirst (integrable_const m), integral_const, hMass, one_smul]
    exact sub_self _
  change (∫ t, (t-m)^2 ∂fieldLaw D u) - (∫ t, (t-m)^2 ∂μ) = s^2
  rw [h.2.2]
  have hmap : (∫ t, (t-m)^2 ∂Measure.map (fun t : ℝ => t+s) μ) = ∫ t, (t+s-m)^2 ∂μ :=
    integral_map (by fun_prop : Measurable (fun t : ℝ => t+s)).aemeasurable (by fun_prop)
  rw [hmap]
  have he (t : ℝ) : (t+s-m)^2 = (t-m)^2 + (2*s*(t-m) + s^2) := by ring
  have hCross : Integrable (fun t : ℝ => 2*s*(t-m)) μ := hCenter.const_mul (2*s)
  have hConst : Integrable (fun _ : ℝ => s^2) μ := integrable_const _
  have hAdd : (∫ t, (t-m)^2 + (2*s*(t-m) + s^2) ∂μ) =
      (∫ t, (t-m)^2 ∂μ) + (∫ t, 2*s*(t-m) + s^2 ∂μ) :=
    integral_add hSquare (hCross.add hConst)
  have hAddCross : (∫ t, 2*s*(t-m) + s^2 ∂μ) =
      (∫ t, 2*s*(t-m) ∂μ) + (∫ _t, s^2 ∂μ) := integral_add hCross hConst
  simp_rw [he]
  rw [hAdd, hAddCross, integral_const_mul, hMean, integral_const, hMass, one_smul]
  ring

private theorem clipped_column_tendsto (D : Spectrum x.H) (v : x.H.E) (m : ℝ)
    (h : Integrable (fun t => |t|^4) (fieldLaw D v)) :
    Tendsto (fun cap : ℝ => (ev v (centredSquare D m cap)).re) atTop
      (𝓝 (∫ t, (t-m)^2 ∂fieldLaw D v)) := by
  let := fieldLaw_finite D v
  exact (clipped_integral_tendsto (integrable_of_fourth_centered h m)).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hc => (clipped_read D v m hc).symm)

/-- After removing clipping at a fixed generator and setting, the prepared
mixture reads its use probability times the square of the actual shift. -/
theorem centredSquare_prepare_tendsto {w : Field x} {test : Profile → Amp}
    {L p : ℝ} {ρ : State x.H} {D : Spectrum x.H} {s : ℝ}
    (hρ : prepare (Y := Y) w test L p ρ)
    (h : Shift D (w.W (dilate L (test Y)) x.o) s) :
    Tendsto (fun cap : ℝ => (ρ.read (centredSquare D (blankMean D) cap)).re -
      (ev x.o (centredSquare D (blankMean D) cap)).re) atTop (𝓝 (p*s^2)) := by
  let u := w.W (dilate L (test Y)) x.o
  have hT := ((clipped_column_tendsto D u (blankMean D) h.2.1).sub
    (clipped_column_tendsto D x.o (blankMean D) h.1)).const_mul p
  rw [shifted_squared_read h] at hT
  apply hT.congr
  intro cap
  let Q := centredSquare D (blankMean D) cap
  change p * ((ev u Q).re - (ev x.o Q).re) = (ρ.read Q).re - (ev x.o Q).re
  rw [hρ Q]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private theorem midpoint_in_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (k : Fin N) :
    a + ((k.val : ℝ)+1/2)*((b-a)/N) ∈ Icc a b := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr k.pos
  have hΔ : 0 ≤ (b-a)/(N:ℝ) := div_nonneg (sub_nonneg.mpr hab) hN.le
  have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) hΔ)
  · have hm : (k.val : ℝ) + 1/2 ≤ N := by linarith
    calc
      _ ≤ a + (N : ℝ)*((b-a)/N) := add_le_add_right
        (mul_le_mul_of_nonneg_right hm hΔ) a
      _ = b := by field_simp; ring

/-- The exact finite-mesh read after the spectral clipping limit. -/
def sourceMidpointRead (c : Constants) (A : Window I Y) (δ : ℝ) (line : Finset ModeIndex)
    (p : ℝ) (N : ℕ) : ℝ :=
  let Δ := (A.hi-A.lo)/N
  p * (8*Real.pi*c.G * ∑ k : Fin N, ∑ j ∈ line,
    let t := A.lo + (k.val + (1/2:ℝ))*Δ
    Δ * weight I t * (A.slope δ j t)^2)

/-- Each fixed mesh uses the prepared physical state and the shifted law
at its own midpoints. The limit here removes clipping only. -/
theorem quadrature_tendsto_sourceMidpointRead {w : Field x} {test : Profile → Amp}
    (A : Window I Y) {L δ p : ℝ} (line : Finset ModeIndex)
    {ρ : State x.H} (hρ : prepare (Y := Y) w test L p ρ)
    (hShift : ∀ j ∈ line, ∀ t ∈ Icc A.lo A.hi,
      Shift (w.Φ (dilate L (test (A.probe δ t j)))) (w.W (dilate L (test Y)) x.o)
        (A.slope δ j t)) (N : ℕ) :
    Tendsto (quadrature w test A L δ line ρ N) atTop (𝓝 (sourceMidpointRead c A δ line p N)) := by
  let Δ := (A.hi-A.lo)/N
  let t (k : Fin N) := A.lo + (k.val + (1/2:ℝ))*Δ
  let D (k : Fin N) (j : ModeIndex) := w.Φ (dilate L (test (A.probe δ (t k) j)))
  let Q (k : Fin N) (j : ModeIndex) (cap : ℝ) := centredSquare (D k j) (blankMean (D k j)) cap
  have h (k : Fin N) (j : ModeIndex) (hj : j ∈ line) :
      Tendsto (fun cap : ℝ => Δ * weight I (t k) *
          ((ρ.read (Q k j cap)).re - (ev x.o (Q k j cap)).re)) atTop
        (𝓝 (Δ * weight I (t k) * (p * (A.slope δ j (t k))^2))) :=
    (centredSquare_prepare_tendsto hρ
      (hShift j hj (t k) (midpoint_in_Icc A.inside.2.1.le k))).const_mul _
  have hSum := (tendsto_finsetSum (Finset.univ : Finset (Fin N)) (fun k _ =>
    tendsto_finsetSum line (h k))).const_mul (8*Real.pi*c.G)
  change Tendsto (quadrature w test A L δ line ρ N) atTop
    (𝓝 (p * (8*Real.pi*c.G * ∑ k : Fin N, ∑ j ∈ line,
      Δ * weight I (t k) * (A.slope δ j (t k))^2)))
  have hVal : 8*Real.pi*c.G * (∑ k : Fin N, ∑ j ∈ line,
      Δ * weight I (t k) * (p * (A.slope δ j (t k))^2)) =
      p * (8*Real.pi*c.G * ∑ k : Fin N, ∑ j ∈ line,
        Δ * weight I (t k) * (A.slope δ j (t k))^2) := by
    rw [mul_left_comm p]
    apply congrArg ((8*Real.pi*c.G) * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← hVal]
  exact hSum

private theorem midpoint_sum_tendsto {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun N : ℕ => ∑ k : Fin N, ((b-a)/N) * f (a+(k.val+(1/2:ℝ))*((b-a)/N)))
      atTop (𝓝 (∫ t in a..b, f t)) := by
  have hWidth : Tendsto (fun N : ℕ => (b-a)/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (b-a)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / (2*(b-a))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨r, hr, hcont⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)) η hη
  filter_upwards [hWidth.eventually_lt_const hr, eventually_gt_atTop (0:ℕ)] with N hSmall hN
  let Δ := (b-a)/(N:ℝ)
  let edge (k : ℕ) := a+(k:ℝ)*Δ
  let mid (k : ℕ) := a+((k:ℝ)+1/2)*Δ
  have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hΔ : 0 < Δ := div_pos (sub_pos.mpr hab) hNp
  have hedge₀ : edge 0 = a := by simp [edge]
  have hedgeN : edge N = b := by dsimp [edge, Δ]; field_simp; ring
  have hedgeMono : Monotone edge := by
    intro j k h
    exact add_le_add_right (mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ k from
      Nat.cast_le.mpr h) hΔ.le) a
  have hedgeStep (k : ℕ) : edge (k+1) - edge k = Δ := by dsimp [edge]; push_cast; ring
  have hmid (k : ℕ) : mid k ∈ Icc (edge k) (edge (k+1)) := by
    dsimp [mid, edge]
    push_cast
    have hLower : (k : ℝ) ≤ (k : ℝ) + 1/2 := by linarith
    have hUpper : (k : ℝ) + 1/2 ≤ (k : ℝ) + 1 := by linarith
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right hLower hΔ.le) a,
      add_le_add_right (mul_le_mul_of_nonneg_right hUpper hΔ.le) a⟩
  have hsubset (k : ℕ) (hk : k < N) : Icc (edge k) (edge (k+1)) ⊆ Icc a b := by
    intro t ht
    rw [← hedge₀, ← hedgeN]
    exact ⟨(hedgeMono (Nat.zero_le k)).trans ht.1,
      ht.2.trans (hedgeMono (Nat.succ_le_of_lt hk))⟩
  have hCell (k : ℕ) (hk : k < N) : IntervalIntegrable f volume (edge k) (edge (k+1)) :=
    (hf.mono (hsubset k hk)).intervalIntegrable_of_Icc (hedgeMono (Nat.le_succ k))
  have hIntegral : (∑ k : Fin N, ∫ t in edge k..edge (k.val+1), f t) = ∫ t in a..b, f t := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in edge k..edge (k+1), f t),
      intervalIntegral.sum_integral_adjacent_intervals hCell, hedge₀, hedgeN]
  have hErr (k : Fin N) :
      |Δ * f (mid k) - ∫ t in edge k..edge (k.val+1), f t| ≤ η*Δ := by
    have hle := hedgeMono (Nat.le_succ k.val)
    have hSub := intervalIntegral.integral_sub
      (f := fun _ => f (mid k)) intervalIntegrable_const (hCell k k.isLt)
    rw [intervalIntegral.integral_const, smul_eq_mul, hedgeStep] at hSub
    rw [← hSub]
    have hLocal : ∀ t ∈ uIoc (edge k) (edge (k.val+1)), ‖f (mid k) - f t‖ ≤ η := by
      intro t ht
      rw [uIoc_of_le hle] at ht
      have ht' : t ∈ Icc (edge k) (edge (k.val+1)) := ⟨ht.1.le, ht.2⟩
      have hd : dist (mid k) t ≤ Δ := by
        rw [Real.dist_eq, abs_le]
        have hm := hmid k
        constructor <;> linarith only [hm.1, hm.2, ht'.1, ht'.2, hedgeStep (k : ℕ)]
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hcont _ (hsubset k k.isLt (hmid k)) _ (hsubset k k.isLt ht')
        (hd.trans_lt hSmall)).le
    simpa only [Real.norm_eq_abs, hedgeStep, abs_of_pos hΔ] using
      intervalIntegral.norm_integral_le_of_norm_le_const hLocal
  rw [Real.dist_eq, ← hIntegral, ← Finset.sum_sub_distrib]
  change |(∑ k : Fin N, (Δ * f (mid k) - ∫ t in edge k..edge (k.val+1), f t))| < ε
  calc
    _ ≤ ∑ k : Fin N, |Δ * f (mid k) - ∫ t in edge k..edge (k.val+1), f t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, η*Δ := Finset.sum_le_sum fun k _ => hErr k
    _ = ε/2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η, Δ]
      field_simp [sub_ne_zero.mpr hab.ne']
    _ < ε := by linarith

private theorem source_slope_continuousOn (A : Window I Y) {δ : ℝ} (hδ : 0 < δ)
    (hY : smoothList Y I.range) (j : ModeIndex) : ContinuousOn (A.slope δ j) (Icc A.lo A.hi) := by
  let b := A.bump δ
  have hb : ContDiff ℝ (∞ : ℕ∞ω) b := by
    unfold b Window.bump
    exact contDiff_const.mul (A.mollifierSmooth.comp (contDiff_id.div_const δ))
  have hbC : HasCompactSupport b := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ))
    intro t ht
    by_contra h
    have hn : t/δ ∉ Icc (-1:ℝ) 1 := by
      rintro ⟨hl, hu⟩
      exact h ⟨by simpa only [neg_one_mul] using (le_div_iff₀ hδ).1 hl,
        by simpa only [one_mul] using (div_le_iff₀ hδ).1 hu⟩
    have hz := image_eq_zero_of_notMem_tsupport (fun h => hn (A.mollifierSupport h))
    exact ht (by simp [b, Window.bump, hz])
  have hConv : ContDiff ℝ 2 (fun r => ∫ u, A.bump δ (r-u) * Y j u) := by
    have h : ContDiff ℝ 2 (Y j ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] b) :=
      hbC.contDiff_convolution_right (n := 2) (ContinuousLinearMap.mul ℝ ℝ)
      ((hY.2.1 j 0).continuous.locallyIntegrable (μ := volume))
      (hb.of_le (by simp : ((2 : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    have hEq : (Y j ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] b) =
        (fun r => ∫ u, A.bump δ (r-u) * Y j u) := by
      funext r
      simp only [convolution_def, ContinuousLinearMap.mul_apply', b, mul_comm]
    rwa [hEq] at h
  have hLo : 0 < A.lo := by
    have hA : 0 < I.A := sub_pos.mpr I.inside.2
    exact hA.trans A.inside.1
  have hDiv : ContDiffOn ℝ 2 (fun r => (∫ u, A.bump δ (r-u) * Y j u)/r) (Ioi 0) :=
    hConv.contDiffOn.div contDiffOn_id fun r hr => (show 0 < r from hr).ne'
  exact (hDiv.continuousOn_deriv_of_isOpen isOpen_Ioi (by decide)).mono
    (fun _ ht => hLo.trans_le ht.1)

/-- Once clipping is removed at each fixed mesh, the midpoint reads tend to
the resolved physical coefficient at the fixed width and angular list. -/
theorem sourceMidpointRead_tendsto_resolved (c : Constants) (A : Window I Y) {δ : ℝ}
    (hδ : 0 < δ) (hY : smoothList Y I.range) (line : Finset ModeIndex) (p : ℝ) :
    Tendsto (sourceMidpointRead c A δ line p) atTop (𝓝 (p * resolved c A δ line)) := by
  let f (j : ModeIndex) (t : ℝ) := weight I t * (A.slope δ j t)^2
  have hf (j : ModeIndex) : ContinuousOn (f j) (Icc A.lo A.hi) :=
    (by unfold weight; fun_prop : ContinuousOn (weight I) (Icc A.lo A.hi)).mul
      ((source_slope_continuousOn A hδ hY j).pow 2)
  have hSum := (tendsto_finsetSum line fun j _ => midpoint_sum_tendsto A.inside.2.1 (hf j))
    |>.const_mul (8*Real.pi*c.G) |>.const_mul p
  apply hSum.congr
  intro N
  simp only [sourceMidpointRead, f]
  congr 2
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- Supply the nested convergence clause of `Sourced` from its spectral
shift supplier on one fixed window and angular list. -/
theorem source_quadrature_limits {w : Field x} {test : Profile → Amp}
    (A : Window I Y) {L δ p : ℝ} (hδ : 0 < δ) (hY : smoothList Y I.range)
    (line : Finset ModeIndex) {ρ : State x.H} (hρ : prepare (Y := Y) w test L p ρ)
    (hShift : ∀ j ∈ line, ∀ t ∈ Icc A.lo A.hi,
      Shift (w.Φ (dilate L (test (A.probe δ t j)))) (w.W (dilate L (test Y)) x.o)
        (A.slope δ j t)) :
    ∃ read : ℕ → ℝ, (∀ N, Tendsto (quadrature w test A L δ line ρ N) atTop (𝓝 (read N))) ∧
      Tendsto read atTop (𝓝 (p * resolved c A δ line)) :=
  ⟨sourceMidpointRead c A δ line p, quadrature_tendsto_sourceMidpointRead A line hρ hShift,
    sourceMidpointRead_tendsto_resolved c A hδ hY line p⟩

end QG.Scalar.Laboratory
