import QG.Scalar.Laboratory.Paths.PathExportWave
import QG.Scalar.Laboratory.Paths.PathExportCollar
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotClipForm
import QG.Scalar.Laboratory.Paths.PathExportInverse

/-! Uniform control of the actual bounded path-meter functions on the cut half graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace FourierTransform

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition QG.Spectral
open private pathExportCollar_section from QG.Scalar.Laboratory.Paths.PathExportCollar
open private schwartzBB stoneFourier_integrable from QG.Scalar.Measurements.Survey.Apparatus.NativePilotClipForm
open private extractionSymbol symbol_borel spectral_add from QG.Scalar.Laboratory.Paths.PathChannels

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}

private theorem meter_rescale (w : Field x) {g : Amp} (hg : Amplitude g)
    (L : ℝ) (f : ℝ → ℂ) (hf : IsBoundedBorel f) :
    (w.Φ g).bounded (fun u => f (u / L)) = (w.Φ (L⁻¹ • g)).bounded f := by
  let P := w.Φ g
  let Q := w.Φ (L⁻¹ • g)
  let scale (u : ℝ) := u / L
  have hm : Measurable scale := measurable_id.div_const L
  have hbb : IsBoundedBorel (fun u => f (scale u)) := by
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨hf.1.comp hm, C, fun u => hC (scale u)⟩
  apply operatorDiag
  intro v
  have hl : Q.law v = (P.law v).map scale := by
    let := P.finite v
    let := Q.finite v
    apply waveDetermines
    intro t
    rw [← boundedDiag Q (waveBB t), integral_map hm.aemeasurable (waveBB t).1.aestronglyMeasurable]
    have hscaled : Q.bounded (wave t) v = P.bounded (wave (t * L⁻¹)) v := by
      refine ((w.physical _ (Fields.line_valid hg L⁻¹)).1 t v).symm.trans ?_
      change w.W (t • (L⁻¹ • g)) v = _
      rw [smul_smul]
      exact (w.physical _ hg).1 _ v
    rw [hscaled, boundedDiag P (waveBB _)]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by simp only [wave, scale, div_eq_mul_inv, mul_assoc, mul_comm L⁻¹]
  rw [boundedDiag P hbb, boundedDiag Q hf, hl, integral_map hm.aemeasurable hf.1.aestronglyMeasurable]

private theorem meter_integral_half {H : Hilbert} (E : Spectrum H)
    {f : ℝ → H.E} {b : ℝ → ℝ} (hf : Integrable f) (hb : Integrable b)
    (hg : ∀ t, E.graphBound (1/2) (f t) (b t)) :
    E.graphBound (1/2) (∫ t, f t) (∫ t, b t) := by
  unfold Spectrum.graphBound at hg
  choose z hz hn using hg
  let q := powerSymbol (1/2)
  have hq : Measurable q := powerMeas _
  have hm : AEStronglyMeasurable z volume := aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n t => E.bounded (cut q n) (f t))
    (fun n => (E.bounded (cut q n)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun t => (graphCuts E hq _ _).mp (hz t))
  have hi := hb.mono' hm (ae_of_all _ hn)
  refine ⟨∫ t, z t, (graphBandIff E hq).mpr ?_,
    MeasureTheory.norm_integral_le_of_norm_le hb (ae_of_all _ hn)⟩
  intro n
  rw [← (E.bounded (cut q n)).integral_comp_comm hf, ← (E.P (band q n)).integral_comp_comm hi]
  exact integral_congr_ae (ae_of_all _ fun t => (graphBandIff E hq).mp (hz t) n)

private theorem collar_seventh (R : Reset l r c) (j : Option (Fin 2)) :
    ∃ K ≥ (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1,
      let m := fun t : ℝ => ‖𝓕 (pathExportCollar R j a) t‖ * (1 + |t| ^ 7)
      Integrable m ∧ (∫ t, m t) ≤ K := by
  obtain ⟨C, hC, hZero⟩ := pathExportCollar_fourier_moment R j 0
  obtain ⟨D, hD, hSeven⟩ := pathExportCollar_fourier_moment R j 7
  refine ⟨C + D, by positivity, fun a ha => ?_⟩
  let f := 𝓕 (pathExportCollar R j a)
  have he : (fun t : ℝ => ‖f t‖ * (1 + |t| ^ 7)) =
      (fun t : ℝ => |t| ^ 0 * ‖f t‖) + (fun t : ℝ => |t| ^ 7 * ‖f t‖) := by
    funext t
    rw [Pi.add_apply]
    ring
  obtain ⟨hI, hI'⟩ := hZero a ha
  obtain ⟨hJ, hJ'⟩ := hSeven a ha
  rw [he]
  exact ⟨hI.add hJ, (integral_add hI hJ).trans_le (add_le_add hI' hJ')⟩

set_option maxHeartbeats 800000 in
private theorem collar_half (w : Field x) (R : Reset l r c) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hs : x.F = S.fock c.hbar) (side : Bool) (j : Option (Fin 2)) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ a ∈ Icc (0 : ℝ) 1, ∀ {v y : x.H.E},
      Graph (x.F.energy.power (1/2)) (x.J.symm v) y →
      x.F.energy.graphBound (1/2)
        (x.J.symm ((pathMeter w R L side).bounded (fun z => pathExportCollar R j a (z/L)) v))
        (K * ‖y‖) := by
  let z := R.q (side, 1)
  obtain ⟨C, hC, hWave⟩ := pathExport_wave_half w S A e hc hs z
  obtain ⟨D, hD, hCollar⟩ := collar_seventh R j
  refine ⟨D * C, by positivity, ?_⟩
  intro L hL a ha v y hy
  let g := dilate L (amplitude c.hbar z)
  have hg : Amplitude g := dilate_valid (zero_lt_one.trans_le hL) (amplitude_valid c.quantum z)
  let f : SchwartzMap ℝ ℂ :=
    (pathExportCollar_section R j a).2.toSchwartzMap (pathExportCollar_section R j a).1
  let U (t : ℝ) := w.W (t • (L⁻¹ • g))
  have hu : Stone (w.Φ (L⁻¹ • g)) U := w.physical _ (Fields.line_valid hg _)
  let T := x.J.symm.toLinearIsometry.toContinuousLinearMap
  change x.F.energy.graphBound (1/2)
    (T ((w.Φ g).bounded (fun u => f (u/L)) v)) _
  rw [meter_rescale w hg L f (schwartzBB f), NativePilotAdmission.bounded_eq_stoneFourier hu,
    ← T.integral_comp_comm (stoneFourier_integrable hu f v)]
  let d (t : ℝ) := ‖(𝓕 f) t‖ * (1 + |t| ^ 7)
  have hd : Integrable d ∧ (∫ t, d t) ≤ D := by
    dsimp only [d]
    simp only [SchwartzMap.fourier_coe]
    exact hCollar a ha
  have hb := hd.1.mul_const (C * ‖y‖)
  have hprice (t : ℝ) : x.F.energy.graphBound (1/2)
      (T ((𝓕 f) t • U (2 * Real.pi * t) v)) (d t * (C * ‖y‖)) := by
    obtain ⟨q, hq, hqn⟩ := hWave hL t hy
    rw [map_smul]
    refine ⟨(𝓕 f) t • q, graphMem.mpr ((x.F.energy.power (1/2)).graph.smul_mem _
      (graphMem.mp hq)), ?_⟩
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hqn (norm_nonneg _)).trans_eq (by dsimp only [d]; ring)
  obtain ⟨p, hp, hpn⟩ := meter_integral_half x.F.energy
    (T.integrable_comp (stoneFourier_integrable hu f v)) hb hprice
  refine ⟨p, hp, hpn.trans ?_⟩
  rw [integral_mul_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.2 hC) (norm_nonneg _)

private theorem symbol_norm (R : Reset l r c) (L a : ℝ) (j : Option (Fin 2)) (u : ℝ) :
    ‖extractionSymbol R L a j u‖ ≤ 1 := by
  cases j with
  | none =>
    rw [extractionSymbol, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.abs_cos_le_one _)
  | some j =>
    rw [extractionSymbol, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

private theorem symbol_half (w : Field x) (R : Reset l r c) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hs : x.F = S.fock c.hbar) (side : Bool) (j : Option (Fin 2)) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ a ∈ Icc (0 : ℝ) 1, ∀ {v y : x.H.E},
      Graph (x.F.energy.power (1/2)) (x.J.symm v) y →
      let T := (pathMeter w R L side).bounded (extractionSymbol R L a j)
      ‖T v‖ ≤ ‖v‖ ∧ x.F.energy.graphBound (1/2) (x.J.symm (T v)) (K * ‖y‖) := by
  obtain ⟨D, hD, hprice⟩ := collar_half w R S A e hc hs side j
  refine ⟨D + 1, le_add_of_nonneg_left hD, ?_⟩
  intro L hL a ha v y hy T
  have hn : ‖T‖ ≤ 1 := boundedNorm _ (symbol_borel R L a j) zero_le_one (symbol_norm R L a j)
  refine ⟨(T.le_of_opNorm_le hn v).trans_eq (one_mul _), ?_⟩
  obtain ⟨z, hz, hzn⟩ := hprice hL a ha hy
  cases j with
  | some j =>
    exact ⟨z, hz, hzn.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))⟩
  | none =>
    let f := fun u => pathExportCollar R none a (u/L)
    let M := pathMeter w R L side
    have hf : IsBoundedBorel f := by
      have hb := schwartzBB ((pathExportCollar_section R none a).2.toSchwartzMap
        (pathExportCollar_section R none a).1)
      obtain ⟨C, hC⟩ := hb.2
      exact ⟨hb.1.comp (measurable_id.div_const L), C, fun u => hC (u/L)⟩
    have he : T v = M.bounded f v + v := by
      have heq : extractionSymbol R L a none = f + 1 := by
        funext u
        simp [extractionSymbol, f, pathExportCollar]
      change M.bounded (extractionSymbol R L a none) v = _
      rw [heq, ← spectral_add M hf bbOne, add_apply, boundedOne]
    rw [he, map_add]
    refine ⟨z + y, graphMem.mpr ((x.F.energy.power (1/2)).graph.add_mem
      (graphMem.mp hz) (graphMem.mp hy)), ?_⟩
    rw [add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add hzn le_rfl)

set_option maxHeartbeats 800000 in
/-- Each local outcome, including refusal with its constant term, is a
contraction and preserves the shifted cut form domain. The inverse leg
is charged after the meter, on its unnormalized output. -/
theorem pathExport_extract_half (w : Field x) (R : Reset l r c) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hs : x.F = S.fock c.hbar) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ∀ (side : Bool) (j : Option (Fin 2)) {v y : x.H.E},
      Graph (x.F.energy.power (1/2)) (x.J.symm v) y →
      let T := extract w R L a b side j
      ‖T v‖ ≤ ‖v‖ ∧ x.F.energy.graphBound (1/2) (x.J.symm (T v))
        (K * (‖y‖ + Real.sqrt L * ‖v‖)) := by
  choose B hB hT using fun p : Bool × Option (Fin 2) => symbol_half w R S A e hc hs p.1 p.2
  let D := ∑ p, B p
  have hBN (p) := zero_le_one.trans (hB p)
  have hD : 0 ≤ D := Finset.sum_nonneg fun p _ => hBN p
  obtain ⟨C, hC, hInv⟩ := pathExport_inverse_half w l r S A e hc hs
  refine ⟨(1 + C) * D, by positivity, ?_⟩
  intro L hL a ha b hb side j v y hy T
  have hd : B (side,j) ≤ D := Finset.single_le_sum (fun p _ => hBN p) (Finset.mem_univ _)
  have hd₁ := (hB (side,j)).trans hd
  obtain ⟨hn, z, hz, hzn⟩ := hT (side,j) hL a ha hy
  let price := D * (‖y‖ + Real.sqrt L * ‖v‖)
  have hp : ‖z‖ + Real.sqrt L * ‖v‖ ≤ price := by
    dsimp only [price]
    rw [mul_add]
    exact add_le_add (hzn.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
      (le_mul_of_one_le_left (by positivity) hd₁)
  have hp₀ : 0 ≤ price := by dsimp only [price]; positivity
  rw [mul_assoc (1 + C)]
  cases j with
  | none =>
    exact ⟨hn, z, hz, (le_add_of_nonneg_right (by positivity : 0 ≤ Real.sqrt L * ‖v‖)).trans
      (hp.trans (le_mul_of_one_le_left hp₀ (le_add_of_nonneg_right hC)))⟩
  | some j =>
    let U := (pathOp (l := l) (r := r) w L b (side,j)).symm
    let M := (pathMeter w R L side).bounded (extractionSymbol R L a (some j))
    change ‖U (M v)‖ ≤ ‖v‖ ∧ x.F.energy.graphBound (1/2) (x.J.symm (U (M v))) _
    rw [LinearIsometryEquiv.norm_map]
    obtain ⟨p, hq, hqn⟩ := hInv hL (side,j) b hb hz
    refine ⟨hn, p, hq, hqn.trans ?_⟩
    have h₁ : ‖z‖ + Real.sqrt L * ‖M v‖ ≤ price :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))).trans hp
    exact (mul_le_mul_of_nonneg_left h₁ hC).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp₀)

end QG.Scalar.Laboratory
