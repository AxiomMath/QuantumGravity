import QG.Scalar.Scattering.Products.PoleCorrelation
import QG.Scalar.Scattering.Products.PoleVacuum
import QG.Scalar.Scattering.Products.ResidueInverse

/-! Annular energy-map control suffices for the physical compact pole tests. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

private theorem inBand_dilate_of_support {L a b : ℝ} (hL : 0 < L) {g : Amp}
    (hg : ∀ k, ‖k‖ ∉ Set.Icc a b → g k = 0) :
    inBand (a / L) (b / L) (dilate L g) := by
  apply Eventually.of_forall
  intro k hk
  have hs : ‖L • k‖ ∉ Set.Icc a b := by
    intro hk'
    rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le] at hk'
    exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hk'.1),
      (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hk'.2)⟩
  funext i
  simp [dilate, hg _ hs]

/-- A uniform decay estimate for the energy-map error on each fixed dilated
annulus extends by amplitude-norm density to the physical pole correlation. -/
theorem poleCorrelation_of_annular {c : Constants} {x : Realized c}
    (p : Packets x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hJ : x.J S.vac = S.vac) (w : Field x)
    (h : ∀ a b : ℝ, 0 < a → a < b → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ g,
      Amplitude g → inBand (a / L) (b / L) g →
        ‖x.energyMap (x.J (p.single g)) - p.single g‖ ≤ L ^ (-1 + ε) * normAmp g) :
    PoleCorrelation w := by
  let V := x.J.trans x.energyMap
  let error (v : x.H.E) := V v - v
  have hLip (v z : x.H.E) : ‖error v - error z‖ ≤ 2 * ‖v - z‖ := by
    have hsub : error v - error z = V (v - z) - (v - z) := by
      dsimp only [error]
      rw [map_sub]
      abel
    rw [hsub]
    calc
      _ ≤ ‖V (v - z)‖ + ‖v - z‖ := norm_sub_le _ _
      _ = _ := by rw [V.norm_map, two_mul]
  have hSingle {f : Amp} (hf : Amplitude f) :
      Tendsto (fun L => ‖error (p.single (dilate L f))‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨g, hg, hfg⟩ := annular_approx_amp hf (show 0 < δ / 4 by positivity)
    obtain ⟨a, b, ha, hab, hgs⟩ := hg.2.2
    have hdecay : Tendsto (fun L : ℝ => L ^ (-1 + (1 / 2 : ℝ)) * normAmp g) atTop (𝓝 0) := by
      simpa only [show -1 + (1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, zero_mul] using
        (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).mul_const (normAmp g)
    filter_upwards [eventually_gt_atTop (0 : ℝ), h a b ha hab (1 / 2) (by norm_num),
      hdecay.eventually_lt_const (show 0 < δ / 2 by positivity)] with L hL hband hsmall
    let vf := p.single (dilate L f)
    let vg := p.single (dilate L g)
    have he : ‖error vg‖ < δ / 2 := by
      have heg := hband (dilate L g) (dilate_valid hL hg.1) (inBand_dilate_of_support hL hgs)
      rw [show normAmp (dilate L g) = normAmp g by simp only [normAmp, dilate_pair hL]] at heg
      exact heg.trans_lt hsmall
    have hdist : ‖vf - vg‖ = normAmp (f - g) := by
      change ‖p.single (dilate L f) - p.single (dilate L g)‖ = _
      have hd : dilate L f - dilate L g = dilate L (f - g) := by
        funext k i
        simp [dilate, mul_sub]
      rw [← single_sub p (dilate_valid hL hf) (dilate_valid hL hg.1), hd,
        single_norm p (dilate_valid hL (amplitude_sub hf hg.1))]
      simp only [normAmp, dilate_pair hL]
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    change ‖error vf‖ < δ
    have htri := (norm_le_norm_sub_add (error vf) (error vg)).trans
      (add_le_add (hLip vf vg) le_rfl)
    rw [hdist] at htri
    exact htri.trans_lt (by linarith only [hfg, he])
  apply poleCorrelation_of_single_limit p w
  intro s
  let f := amplitude c.hbar (0,s)
  have hf : Amplitude f := amplitude_valid c.quantum _
  obtain ⟨u, hu, hNear⟩ := physical_vacuum_single p A S B hx hJ w hf
  refine ⟨u, hu, ?_⟩
  let v (L : ℝ) := p.single (dilate L f)
  let z (L : ℝ) := x.energyMap (u L - ⟪x.o,u L⟫_ℂ • x.o)
  have hNear' : Tendsto (fun L => ‖z L - (-Complex.I) • V (v L)‖) atTop (𝓝 0) := by
    refine hNear.congr fun L => ?_
    change _ = ‖x.energyMap (u L - ⟪x.o,u L⟫_ℂ • x.o) -
      (-Complex.I) • x.energyMap (x.J (v L))‖
    rw [← x.energyMap.map_smul, ← x.energyMap.map_sub, x.energyMap.norm_map]
  have hsum := hNear'.add (hSingle hf)
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum
  apply Eventually.of_forall
  intro L
  change ‖z L - (-Complex.I) • v L‖ ≤ ‖z L - (-Complex.I) • V (v L)‖ + ‖error (v L)‖
  have he : z L - (-Complex.I) • v L =
      (z L - (-Complex.I) • V (v L)) + (-Complex.I) • error (v L) := by
    dsimp only [error]
    rw [smul_sub]
    abel
  rw [he]
  simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using
    norm_add_le (z L - (-Complex.I) • V (v L)) ((-Complex.I) • error (v L))

end QG.Scalar.Scattering
