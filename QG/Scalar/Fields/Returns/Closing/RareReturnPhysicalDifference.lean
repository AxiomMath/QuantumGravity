import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite-strength Taylor estimates with tails of the actual field generators. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral MeasureTheory
open scoped ComplexConjugate

private def generatorBand (K : ℝ) : Set ℝ := {e | |e| ≤ K}

private theorem generatorBand_measurable (K : ℝ) : MeasurableSet (generatorBand K) :=
  measurableSet_le continuous_abs.measurable measurable_const

/-- Apply the small bound on the retained generator band and the global
bound to the exact tail projection of the same vector. -/
private theorem boundedByGeneratorBand {H : Hilbert} (G : Spectrum H)
    {f : ℝ → ℂ} (hf : Measurable f) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    {K : ℝ} (hb : ∀ e ∈ generatorBand K, ‖f e‖ ≤ B) (hd : ∀ e, ‖f e‖ ≤ D)
    (v : H.E) : ‖G.bounded f v‖ ≤ B * ‖v‖ + D * ‖G.P (generatorBand K)ᶜ v‖ := by
  let S := generatorBand K
  have hS : MeasurableSet S := generatorBand_measurable K
  have hBB : IsBoundedBorel f := ⟨hf, D, hd⟩
  have hLow (e : ℝ) : ‖(f * ind S) e‖ ≤ B := by
    by_cases he : e ∈ S
    · simpa [ind, he] using hb e he
    · simpa [ind, he] using hB
  have hBL := bbMul hBB (indBB hS)
  have hBH := bbMul hBB (indBB hS.compl)
  have hEq : f = f * ind S + f * ind Sᶜ := by
    funext e
    by_cases he : e ∈ S <;> simp [ind, he]
  have hAdd := graphAdd hBL.1 hBH.1 (graphBounded G hBL v) (graphBounded G hBH v)
  rw [← hEq] at hAdd
  have hSum := graphUnique (graphBounded G hBB v) hAdd
  rw [← boundedMul G hBB (indBB hS.compl), boundedInd G hS.compl] at hSum
  rw [hSum]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (boundedNorm G hBL hB hLow) (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (boundedNorm G hBB hD hd) (norm_nonneg _))))

private theorem wave_sub_one_bound (b e : ℝ) : ‖Recognition.wave b e - 1‖ ≤ |b| * |e| := by
  simpa only [Recognition.wave, Real.norm_eq_abs, abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := b * e))

private theorem wave_sub_one_bound_two (b e : ℝ) : ‖Recognition.wave b e - 1‖ ≤ 2 := by
  simpa only [waveNorm, norm_one, one_add_one_eq_two] using norm_sub_le (Recognition.wave b e) 1

private theorem stone_move_bound {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) (K b : ℝ) (hK : 0 ≤ K) (v : H.E) :
    ‖U b v - v‖ ≤ |b| * K * ‖v‖ + 2 * ‖G.P (generatorBand K)ᶜ v‖ := by
  let f := Recognition.wave b - (1 : ℝ → ℂ)
  have hf : Measurable f := (waveBB b).1.sub measurable_const
  have hb (e : ℝ) (he : e ∈ generatorBand K) : ‖f e‖ ≤ |b| * K :=
    (wave_sub_one_bound b e).trans (mul_le_mul_of_nonneg_left he (abs_nonneg _))
  have hd : ∀ e, ‖f e‖ ≤ 2 := wave_sub_one_bound_two b
  have hg : Graph (G.mult f) v (U b v - v) := by
    have hu : U b v = G.bounded (Recognition.wave b) v := hU.1 b v
    have ha := graphAdd (waveBB b).1 (measurable_const (a := (-1 : ℂ)))
      (graphBounded G (waveBB b) v) (graphConst G v (-1))
    simpa only [f, sub_eq_add_neg, Pi.neg_def, Pi.one_apply, neg_one_smul, ← hu] using ha
  rw [← graphUnique (graphBounded G ⟨hf, 2, hd⟩ v) hg]
  exact boundedByGeneratorBand G hf (mul_nonneg (abs_nonneg _) hK) (by norm_num) hb hd v

private def stoneResidual (b e : ℝ) : ℂ :=
  (Recognition.wave b e - 1 - ((b : ℂ) * Complex.I) * freq e) / freq e

private theorem stoneResidual_measurable (b : ℝ) : Measurable (stoneResidual b) :=
  (((waveBB b).1.sub measurable_const).sub (measurable_const.mul freqMeas)).div freqMeas

private theorem norm_freq (e : ℝ) : ‖freq e‖ = |e| := by
  simp only [freq, Complex.norm_real, Real.norm_eq_abs]

private theorem stoneResidual_global (b e : ℝ) : ‖stoneResidual b e‖ ≤ 2 * |b| := by
  by_cases he : e = 0
  · simp [stoneResidual, freq, he]
  rw [stoneResidual, norm_div, norm_freq, div_le_iff₀ (abs_pos.mpr he)]
  calc
    _ ≤ |b| * |e| + |b| * |e| := (norm_sub_le _ _).trans
      (add_le_add (wave_sub_one_bound b e) (by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, norm_freq]))
    _ = _ := by ring

private theorem stoneResidual_band {K b : ℝ} (hb : |b| * K ≤ 1)
    {e : ℝ} (he : e ∈ generatorBand K) : ‖stoneResidual b e‖ ≤ b ^ 2 * K := by
  by_cases hz : e = 0
  · subst e
    have hK : 0 ≤ K := (abs_nonneg (0 : ℝ)).trans he
    simp [stoneResidual, freq, mul_nonneg (sq_nonneg b) hK]
  have ha : ‖Complex.I * ((b * e : ℝ) : ℂ)‖ ≤ 1 := by
    simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      using (mul_le_mul_of_nonneg_left he (abs_nonneg b)).trans hb
  have hm : ((b : ℂ) * Complex.I) * freq e = Complex.I * ((b * e : ℝ) : ℂ) := by
    simp only [freq, Complex.ofReal_mul]
    ring
  rw [stoneResidual, norm_div, norm_freq, div_le_iff₀ (abs_pos.mpr hz), hm]
  refine (Complex.norm_exp_sub_one_sub_id_le ha).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← sq_abs e, pow_two (|e|), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg e)) (sq_nonneg b)

private theorem stone_taylor_band {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) {v y : H.E} (hy : Graph G.operator v y)
    {K b : ℝ} (hK : 0 ≤ K) (hb : |b| * K ≤ 1) :
    ‖U b v - v - ((b : ℂ) * Complex.I) • y‖ ≤
      b ^ 2 * K * ‖y‖ + 2 * |b| * ‖G.P (generatorBand K)ᶜ y‖ := by
  have hf := stoneResidual_measurable b
  have hBB : IsBoundedBorel (stoneResidual b) := ⟨hf, _, stoneResidual_global b⟩
  have hg := (graphProduct freqMeas hf hy).mp (graphBounded G hBB y)
  have hEq : stoneResidual b * freq = Recognition.wave b + (fun _ => (-1 : ℂ)) +
      (-((b : ℂ) * Complex.I)) • freq := by
    funext e
    by_cases he : e = 0
    · simp [stoneResidual, freq, Recognition.wave, he]
    · simp only [Pi.mul_apply, stoneResidual, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hn : freq e ≠ 0 := Complex.ofReal_ne_zero.mpr he
      rw [div_mul_cancel₀ _ hn]
      ring
  rw [hEq] at hg
  have ha := graphAdd (waveBB b).1 (measurable_const (a := (-1 : ℂ)))
    (graphBounded G (waveBB b) v) (graphConst G v (-1))
  have hr := graphAdd ((waveBB b).1.add measurable_const)
    (freqMeas.const_smul (-((b : ℂ) * Complex.I))) ha (graphSmul freqMeas hy _)
  have he := graphUnique hg hr
  have hu : U b v = G.bounded (Recognition.wave b) v := hU.1 b v
  simp only [← hu, neg_smul, ← sub_eq_add_neg, one_smul] at he
  rw [← he]
  exact boundedByGeneratorBand G hf (mul_nonneg (sq_nonneg _) hK) (by positivity)
    (fun _ => stoneResidual_band hb) (stoneResidual_global b) y

private theorem twoStone_taylor_band {H : Hilbert} {G₁ G₂ : Spectrum H}
    {U₁ U₂ : ℝ → Unitary H H} (h₁ : Stone G₁ U₁) (h₂ : Stone G₂ U₂)
    (W : Unitary H H) {v y₁ y₂ : H.E} (hv : W v = v)
    (hy₁ : Graph G₁.operator v y₁) (hy₂ : Graph G₂.operator v y₂)
    {K b : ℝ} (hK : 0 ≤ K) (hb : |b| * K ≤ 1) :
    ‖U₂ b (W (U₁ b v)) - v - ((b : ℂ) * Complex.I) • (W y₁ + y₂)‖ ≤
      b ^ 2 * K * (2 * ‖y₁‖ + ‖y₂‖) + 2 * |b| *
        (‖G₁.P (generatorBand K)ᶜ y₁‖ + ‖G₂.P (generatorBand K)ᶜ y₂‖ +
          ‖G₂.P (generatorBand K)ᶜ (W y₁)‖) := by
  let q := (b : ℂ) * Complex.I
  let e₁ := U₁ b v - v - q • y₁
  let e₂ := U₂ b v - v - q • y₂
  have he₁ := stone_taylor_band h₁ hy₁ hK hb
  have he₂ := stone_taylor_band h₂ hy₂ hK hb
  have hcross := stone_move_bound h₂ K b hK (W y₁)
  rw [W.norm_map] at hcross
  have he : U₂ b (W (U₁ b v)) - v - q • (W y₁ + y₂) =
      U₂ b (W e₁) + e₂ + q • (U₂ b (W y₁) - W y₁) := by
    dsimp only [e₁, e₂]
    simp only [map_sub, map_smul, hv, smul_add, smul_sub]
    abel
  have hq : ‖q‖ = |b| := by simp [q, Real.norm_eq_abs]
  rw [he]
  calc
    _ ≤ ‖e₁‖ + ‖e₂‖ + |b| * ‖U₂ b (W y₁) - W y₁‖ := by
      simpa only [LinearIsometryEquiv.norm_map, norm_smul, hq] using
        (norm_add_le (U₂ b (W e₁) + e₂) (q • (U₂ b (W y₁) - W y₁))).trans
          (add_le_add (norm_add_le (U₂ b (W e₁)) e₂) le_rfl)
    _ ≤ _ := by
      have h := add_le_add (add_le_add he₁ he₂) (mul_le_mul_of_nonneg_left hcross (abs_nonneg b))
      calc
        _ ≤ _ := h
        _ = _ := by rw [← sq_abs b]; ring

private theorem energyBand_graph {H : Hilbert} (E : Spectrum H) {p R : ℝ}
    (hp : 0 ≤ p) (hR : 0 ≤ R) (v : H.E) :
    E.graphBound p (E.P (Set.Icc 0 R) v) ((1 + R)^p * ‖v‖) := by
  let S := Set.Icc (0 : ℝ) R
  have hc : 0 ≤ (1 + R)^p := Real.rpow_nonneg (by positivity) _
  have hb (e : ℝ) : ‖(powerSymbol p * ind S) e‖ ≤ (1 + R)^p := by
    by_cases he : e ∈ S
    · have hE : 0 ≤ 1 + e := by linarith [he.1]
      simpa only [Pi.mul_apply, ind, Set.indicator_of_mem he, Pi.one_apply, mul_one,
        powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hE p)] using
        (Real.rpow_le_rpow hE (add_le_add le_rfl he.2) hp)
    · simpa [ind, he] using hc
  have hB : IsBoundedBorel (powerSymbol p * ind S) :=
    ⟨(powerMeas p).mul (indBB measurableSet_Icc).1, _, hb⟩
  rw [← boundedInd E (show MeasurableSet S from measurableSet_Icc)]
  refine ⟨_, (graphProduct (indBB measurableSet_Icc).1 (powerMeas p)
    (graphBounded E (indBB measurableSet_Icc) v)).mpr (graphBounded E hB v), ?_⟩
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (boundedNorm E hB hc hb) (norm_nonneg _))

/-- Quantitative Taylor remainder of the actual two-kick exit on a bounded
comoving energy band. The exact intervening wait acts on the first Stone
column in the tail of the second field generator. The generator cutoff
`K` is independent of the output energy cutoff `R`. -/
theorem rareReturn_twoKick_energyBand_taylor {c : Constants} {x : Realized c}
    {f : Factors x} (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let f₁ := L • dilate L (amplitude c.hbar z)
    let f₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let W := x.wait (L * T)
    let V := x.energyMap.trans (x.F.scaling L).symm
    ∃ v₁ v₂ : x.H.E, Graph (w.Φ f₁).operator x.o v₁ ∧ Graph (w.Φ f₂).operator x.o v₂ ∧
      ∀ {p R K b : ℝ}, 0 ≤ p → 0 ≤ R → 0 ≤ K → |b| * K ≤ 1 →
        let tail (g : Amp) (v : x.H.E) := ‖(w.Φ g).P {e : ℝ | K < |e|} v‖
        let error := exitRun w (closingPulse c T z hz) L b x.o - x.o -
          ((b : ℂ) * Complex.I) • (W v₁ + v₂)
        x.F.energy.graphBound p (x.F.energy.P (Set.Icc 0 R) (V error))
          ((1 + R)^p * (b ^ 2 * K * (2 * ‖v₁‖ + ‖v₂‖) + 2 * |b| *
            (tail f₁ v₁ + tail f₂ v₂ + tail f₂ (W v₁)))) := by
  let f₁ := L • dilate L (amplitude c.hbar z)
  let f₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
  let W := x.wait (L * T)
  let V := x.energyMap.trans (x.F.scaling L).symm
  have hf₁ : Amplitude f₁ := line_valid (dilate_valid hL hz.1) L
  have hf₂ : Amplitude f₂ := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid T hz.1))) L
  obtain ⟨v₁, hv₁, _⟩ := rareReturn_physicalKick_vacuum_orbit hAssigned w A S B hx hf₁
  obtain ⟨v₂, hv₂, _⟩ := rareReturn_physicalKick_vacuum_orbit hAssigned w A S B hx hf₂
  refine ⟨v₁, v₂, hv₁, hv₂, fun {p R K b} hp hR hK hb => ?_⟩
  let err := exitRun w (closingPulse c T z hz) L b x.o - x.o -
    ((b : ℂ) * Complex.I) • (W v₁ + v₂)
  obtain ⟨y, hy, hyB⟩ := energyBand_graph x.F.energy hp hR (V err)
  refine ⟨y, hy, hyB.trans ?_⟩
  rw [V.norm_map]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  have hW : W x.o = x.o := x.D.S.stationary _
  have h := twoStone_taylor_band (w.physical f₁ hf₁) (w.physical f₂ hf₂) W hW hv₁ hv₂ hK hb
  have hExit : exitRun w (closingPulse c T z hz) L b x.o =
      w.W (b • f₂) (W (w.W (b • f₁) x.o)) := by
    rw [closingPulse_exit_apply]
    simp only [f₁, f₂, W, smul_smul, mul_comm L b]
  have hTail : (generatorBand K)ᶜ = {e : ℝ | K < |e|} := by
    ext e
    simp [generatorBand, not_le]
  simpa only [err, hExit, hTail] using h

private theorem ordinary_vacuum_flight {H : Hilbert} (S : Sectors H) {h : ℝ}
    (hh : 0 < h) (t : ℝ) {g : Amp} (hg : Amplitude g) :
    (S.fock h).free t (S.displacement g S.vac) =
      S.displacement (freeFlight t g) S.vac := by
  have hPair : pairAmp (freeFlight t g) (freeFlight t g) = pairAmp g g := by
    unfold pairAmp
    refine integral_congr_ae (ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_)
    let q := Complex.exp (-Complex.I * ((t * ‖k‖ : ℝ) : ℂ))
    have hq : ‖q‖ = 1 := by
      dsimp only [q]
      rw [show -Complex.I * ((t * ‖k‖ : ℝ) : ℂ) = (- (t * ‖k‖) : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    change conj (q * g k i) * (q * g k i) = conj (g k i) * g k i
    rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', hq]
    simp
  let U := (freeOrbit (S.fock h) hh).V (-t, 0)
  have hU (v : H.E) : U v = (S.fock h).free t v := translations_time _ _ _
  change (S.fock h).free t (S.displacement g (S.expVec 0)) =
    S.displacement (freeFlight t g) (S.expVec 0)
  rw [S.displacement_vac hg, S.displacement_vac (freeFlight_valid t hg), ← hU, map_smul,
    hU, S.onFreeFlight hh t hg, hPair]

private theorem assigned_field_vacuum {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) : x.J x.o = x.o := by
  have hFix (U : Unitary x.H x.H)
      (hU : U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding,
        f.clockRotation, f.occupied, f.emission]) : U x.o = x.o := by
    change U x.C.D.S.vacuum = x.C.D.S.vacuum
    rw [x.Q.vacuum]
    exact (f.symmetries U hU).1
  have hClock : f.clockRotation.symm x.o = x.o :=
    f.clockRotation.symm_apply_eq.mpr (hFix f.clockRotation (by simp)).symm
  rw [hf.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply,
    hFix f.emission (by simp), hFix f.occupied (by simp), hClock, hFix f.binding (by simp),
    hFix f.placement (by simp), hFix f.regular (by simp), hFix f.particle (by simp)]

/-- At finite strength, the ordinary displacements cancel exactly in the
reference clock. The quantitative physical error on an output energy band
is bounded by the two actual Wick phase costs and the installed chart's
defect on the ordinary coherent column and its freely transported value. -/
theorem rareReturn_twoKick_energyBand_wick_bound {c : Constants} {x : Realized c}
    {f : Factors x} (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) (b : ℝ) {p R : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) :
    let g := (L * b) • dilate L (amplitude c.hbar z)
    let q := freeFlight (L * T) g
    let U := x.J.trans x.energyMap
    let u := S.displacement g S.vac
    let v := S.displacement q S.vac
    let V := x.energyMap.trans (x.F.scaling L).symm
    x.F.energy.graphBound p
      (x.F.energy.P (Set.Icc 0 R) (V (exitRun w (closingPulse c T z hz) L b x.o - x.o)))
      ((1 + R)^p *
        ((Real.sqrt ((A.form (shift g)).moment B) +
          Real.sqrt ((A.form (shift q)).moment B)) * |(-1 : ℝ) / c.hbar| +
          ‖U (u - S.vac) - (u - S.vac)‖ + ‖U (v - S.vac) - (v - S.vac)‖)) := by
  let t := L * T
  let g := (L * b) • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let D₁ := A.W S B g
  let D₂ := A.W S B (-q)
  let U := x.J.trans x.energyMap
  let u := S.displacement g S.vac
  let v := S.displacement q S.vac
  let V := x.energyMap.trans (x.F.scaling L).symm
  have hF : x.F = S.fock c.hbar := by rw [show x.F = x.θ.boundary.fock from rfl, hx]; rfl
  let F := (freeOrbit (S.fock c.hbar) c.quantum).V (-t, 0)
  let W := x.wait t
  let K := (x.J.trans W).trans x.J.symm
  have hg : Amplitude g := line_valid (dilate_valid hL hz.1) _
  have hq : Amplitude q := freeFlight_valid t hg
  have hq₂ : (L * b) • dilate L (-freeFlight T (amplitude c.hbar z)) = -q := by
    funext k i
    simp only [q, g, t, freeFlight, dilate, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
      norm_smul, Real.norm_of_nonneg hL.le, mul_neg, neg_mul]
    rw [show T * (L * ‖k‖) = L * T * ‖k‖ by ring]
    ring
  have hVac : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = x.o := hVac ▸ assigned_field_vacuum hAssigned
  have hRun : exitRun w (closingPulse c T z hz) L b x.o = x.J (D₂ (K (D₁ S.vac))) := by
    rw [closingPulse_exit_apply, hq₂, ← hJ, field_action x A S B hx w hg]
    change w.W (-q) (W (x.J (D₁ S.vac))) = x.J (D₂ (K (D₁ S.vac)))
    have hK : x.J (K (D₁ S.vac)) = W (x.J (D₁ S.vac)) :=
      x.J.apply_symm_apply _
    rw [← hK, field_action x A S B hx w (amplitude_neg hq)]
  have hU (a : x.H.E) : U (K a) = F (U a) := by
    simp only [U, K, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    change x.energyMap (x.wait t (x.J a)) = F (x.energyMap (x.J a))
    rw [Realized.wait, ← x.C.time, x.C.translates]
    refine (transportBounded x.Q.charges (charBB c.hbar (-t, 0)) _).trans ?_
    change x.F.charge.bounded (character c.hbar (-t, 0)) (x.energyMap (x.J a)) =
      F (x.energyMap (x.J a))
    rw [hF]
    rfl
  have hFlight : F u = v :=
    (translations_time (S.fock c.hbar) t u).trans (ordinary_vacuum_flight S c.quantum t hg)
  have hK₀ : K S.vac = S.vac := by
    change x.J.symm (x.wait t (x.J S.vac)) = S.vac
    have hW : x.wait t x.o = x.o := x.D.S.stationary t
    rw [hJ, hW, ← hJ, x.J.symm_apply_apply]
  have hF₀ : F S.vac = S.vac := by
    have hz₀ : freeFlight t (0 : Amp) = 0 := by
      funext k i
      simp [freeFlight]
    rw [show F S.vac = (S.fock c.hbar).free t S.vac from translations_time _ _ _, Sectors.vac,
      S.onFreeFlight c.quantum t zero_amplitude, hz₀]
  have hU₀ : F (U S.vac) = U S.vac := by rw [← hU, hK₀]
  have hClock : ‖K u - v‖ ≤ ‖U (u - S.vac) - (u - S.vac)‖ + ‖U (v - S.vac) - (v - S.vac)‖ := by
    rw [← U.norm_map (K u - v), map_sub, hU]
    have hSplit : F (U u) - U v = F (U (u - S.vac) - (u - S.vac)) +
        ((v - S.vac) - U (v - S.vac)) := by
      simp only [map_sub, hU₀, hF₀, hFlight]
      abel
    rw [hSplit]
    exact (norm_add_le _ _).trans (by rw [F.norm_map, norm_sub_rev (v - S.vac) (U (v - S.vac))])
  have hW₁ : ‖D₁ S.vac - u‖ ≤ Real.sqrt ((A.form (shift g)).moment B) * |(-1 : ℝ) / c.hbar| := by
    change ‖S.displacement g ((A.form (shift g)).action S B (-1 / c.hbar) S.vac) -
      S.displacement g S.vac‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (A.form (shift g)).vac_bound S B _
  have hW₂ : ‖D₂ v - S.vac‖ ≤ Real.sqrt ((A.form (shift q)).moment B) * |(-1 : ℝ) / c.hbar| := by
    let Q := A.twist S B (shift q)
    have hvQ : A.W S B q (Q.symm S.vac) = v := by
      rw [A.W_apply]
      change S.displacement q (Q (Q.symm S.vac)) = v
      rw [Q.apply_symm_apply]
    have hD₂ : D₂ v = Q.symm S.vac := by
      rw [← hvQ]
      simpa only [D₂, neg_neg] using A.W_inv S B (amplitude_neg hq) (Q.symm S.vac)
    rw [hD₂, ← Q.norm_map, map_sub, Q.apply_symm_apply, norm_sub_rev]
    exact (A.form (shift q)).vac_bound S B _
  let err := exitRun w (closingPulse c T z hz) L b x.o - x.o
  obtain ⟨y, hy, hyB⟩ := energyBand_graph x.F.energy hp hR (V err)
  refine ⟨y, hy, hyB.trans ?_⟩
  rw [V.norm_map]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  change ‖err‖ ≤ _
  have hErr : err = x.J (D₂ (K (D₁ S.vac))) - x.o := congrArg (fun a => a - x.o) hRun
  rw [hErr, ← hJ, ← map_sub, x.J.norm_map]
  have he : D₂ (K (D₁ S.vac)) - S.vac =
      D₂ (K (D₁ S.vac - u)) + D₂ (K u - v) + (D₂ v - S.vac) := by
    simp only [map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖D₁ S.vac - u‖ + ‖K u - v‖ + ‖D₂ v - S.vac‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using
        (norm_add_le _ _).trans (add_le_add (norm_add_le (D₂ (K (D₁ S.vac - u))) (D₂ (K u - v))) le_rfl)
    _ ≤ _ := by
      have h := add_le_add (add_le_add hW₁ hClock) hW₂
      exact h.trans_eq (by ring)

end QG.Scalar.Fields
