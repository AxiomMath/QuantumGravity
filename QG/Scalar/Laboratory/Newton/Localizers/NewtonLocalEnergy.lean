import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSpectralBlock
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval

/-! Energy concentration for a unitary with both signed Newton weight bounds. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open Scattering.RadialRegistration (base)
open private colour_weight_bb from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private boundedAdd boundedSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem energy_one_side_of_growth (E : Spectrum completedHilbert)
    {d σ p gap : ℝ} (hd : 0 < d) {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (src : ∀ e ∈ I, σ * min (max 0 e) (4*d) ≤ p)
    (dst : ∀ e ∈ J, p + gap ≤ σ * min (max 0 e) (4*d))
    {v w : completedHilbert.E} (hv : E.P I v = v)
    (hGrowth : ‖E.bounded (newtonColourWeight d σ) w‖ ≤
      Real.exp (d/2000) * ‖E.bounded (newtonColourWeight d σ) v‖) :
    ‖E.P J w‖ ≤ Real.exp (d/2000 - gap) * ‖v‖ := by
  let f := newtonColourWeight d σ
  have hf : IsBoundedBorel f := colour_weight_bb hd σ
  have hW (e : ℝ) : ‖f e‖ = Real.exp (σ * min (max 0 e) (4*d)) := by
    rw [show f e = _ from newtonColourWeight.eq_def d σ e, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hvW : ‖E.bounded f v‖ ≤ Real.exp p * ‖v‖ :=
    wickVertexDyadic_norm_on_event E hI hf (Real.exp_nonneg _) (fun e he =>
      (hW e).trans_le (Real.exp_le_exp.mpr (src e he))) hv
  have hDom (e : ℝ) : ‖ind J e‖ ≤ Real.exp (-(p + gap)) * ‖f e‖ := by
    by_cases he : e ∈ J
    · rw [show ind J e = 1 by simp [ind, he], norm_one, hW, ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [dst e he])
    · rw [show ind J e = 0 by simp [ind, he], norm_zero]
      positivity
  obtain ⟨u,hu,huN⟩ := graphOfDomination (indBB hJ).1 hf.1
    (graphBounded E hf w) (Real.exp_nonneg _) (ae_of_all _ hDom)
  rw [graphUnique hu (graphBounded E (indBB hJ) _), boundedInd E hJ] at huN
  refine huN.trans ?_
  calc
    _ ≤ Real.exp (-(p + gap)) * (Real.exp (d/2000) * (Real.exp p * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (hGrowth.trans
        (mul_le_mul_of_nonneg_left hvW (Real.exp_nonneg _))) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

private theorem energy_band_of_growth (E : Spectrum completedHilbert)
    {d k j : ℝ} (hd : 0 < d) (V : Unitary completedHilbert completedHilbert)
    (hGrowth : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let W := E.bounded (newtonColourWeight d σ)
      ∀ u : completedHilbert.E, ‖W (V u)‖ ≤ Real.exp (d/2000) * ‖W u‖)
    (hk₀ : 0 ≤ k) (hkj : k ≤ j) (hj₄ : j ≤ 4) (v : completedHilbert.E) :
    ‖V v - E.P (newtonColourBand d j) (V v)‖ ≤
      ‖v - E.P (newtonColourBand d k) v‖ + 2*Real.exp (d/2000 - (j-k)*(d/1000))*‖v‖ := by
  let a := d - k * (d/1000)
  let b := d + k * (d/1000)
  let l := d - j * (d/1000)
  let u := d + j * (d/1000)
  let gap := (j-k)*(d/1000)
  have hLeft : l = a-gap := by unfold l a gap; ring
  have hRight : u = b+gap := by unfold u b gap; ring
  let v₀ := E.P (newtonColourBand d k) v
  let Q := E.P ((newtonColourBand d j)ᶜ)
  have hMeas : MeasurableSet (newtonColourBand d j) := measurableSet_Icc
  have h₀ : 0 ≤ k * (d/1000) := by positivity
  have hRadius₀ : 0 ≤ j * (d/1000) := mul_nonneg (hk₀.trans hkj) (by positivity)
  have hRadius₄ : j * (d/1000) ≤ 4 * (d/1000) :=
    mul_le_mul_of_nonneg_right hj₄ (by positivity)
  have hl : 0 ≤ l := by unfold l; linarith only [hRadius₄, hd]
  have hlu : l ≤ u := by unfold l u; linarith only [hRadius₀]
  have hu : u ≤ 4*d := by unfold u; linarith only [hRadius₄, hd]
  have ha : a ≤ 4*d := by unfold a; linarith only [h₀, hd]
  have hv₀ : E.P (Icc a b) v₀ = v₀ :=
    outer_projection_of_subset E measurableSet_Icc measurableSet_Icc Subset.rfl v
  have hLo := energy_one_side_of_growth E hd (σ := -1) (p := -a) (gap := gap)
    measurableSet_Icc (measurableSet_Iio (a := l))
    (fun e he => by
      rw [neg_one_mul, neg_le_neg_iff]
      exact le_min (he.1.trans (le_max_right _ _)) ha)
    (fun e he => by
      rw [neg_one_mul]
      have h : min (max 0 e) (4*d) ≤ l :=
        min_le_of_left_le (max_le hl he.le)
      rw [hLeft] at h
      linarith only [h]) hv₀ (hGrowth (-1) (Or.inr rfl) v₀)
  have hHi := energy_one_side_of_growth E hd (σ := 1) (p := b) (gap := gap)
    measurableSet_Icc (measurableSet_Ioi (a := u))
    (fun e he => by
      rw [one_mul]
      exact min_le_of_left_le (max_le (by unfold b; linarith only [h₀, hd]) he.2))
    (fun e he => by
      rw [one_mul, ← hRight]
      exact le_min (he.le.trans (le_max_right _ _)) hu) hv₀ (hGrowth 1 (Or.inl rfl) v₀)
  have hBand : Icc l u = newtonColourBand d j := rfl
  have hComp (w : completedHilbert.E) : w - E.P (newtonColourBand d j) w = Q w :=
    (eq_sub_of_add_eq' (outer_projection_compl E hMeas w)).symm
  have hSplit : Q (V v₀) = E.P (Iio l) (V v₀) + E.P (Ioi u) (V v₀) := by
    have h : (1 : ℝ → ℂ) - ind (Icc l u) = ind (Iio l) + ind (Ioi u) := by
      funext x
      rcases lt_or_ge x l with hx | hx
      · simp [ind, hx, hx.not_ge, (hx.le.trans hlu).not_gt]
      rcases le_or_gt x u with hy | hy
      · simp [ind, hx, hx.not_gt, hy, hy.not_gt]
      · simp [ind, hx, hx.not_gt, hy, hy.not_ge]
    have h := congrArg (fun f => E.bounded f (V v₀)) h
    simp only [boundedSub E bbOne (indBB measurableSet_Icc), boundedOne, boundedInd E measurableSet_Icc,
      boundedAdd E (indBB measurableSet_Iio) (indBB measurableSet_Ioi),
      boundedInd E measurableSet_Iio, boundedInd E measurableSet_Ioi] at h
    rwa [hBand, hComp] at h
  have hRetained : ‖Q (V v₀)‖ ≤ 2 * Real.exp (d/2000 - gap) * ‖v‖ := by
    rw [hSplit]
    calc
      _ ≤ ‖E.P (Iio l) (V v₀)‖ + ‖E.P (Ioi u) (V v₀)‖ := norm_add_le _ _
      _ ≤ (2 * Real.exp (d/2000 - gap)) * ‖v₀‖ := (add_le_add hLo hHi).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((fromSpectral E).contract (measurableSet_Icc (a := a) (b := b)) v) (by positivity)
  have hIncident : ‖Q (V (v-v₀))‖ ≤ ‖v-v₀‖ := by
    exact ((fromSpectral E).contract hMeas.compl _).trans_eq (V.norm_map _)
  rw [hComp]
  calc
    ‖Q (V v)‖ = ‖Q (V (v-v₀)) + Q (V v₀)‖ := by rw [← map_add, ← map_add, sub_add_cancel]
    _ ≤ ‖Q (V (v-v₀))‖ + ‖Q (V v₀)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hIncident hRetained

/-- One enlargement of the energy band pays a single copy of any incident
tail and the two exponential output tails on the retained input. -/
theorem newton_local_energy (c : Constants) {d : ℝ} (hd : 0 < d)
    (V : Unitary completedHilbert completedHilbert)
    (hGrowth : let E : Spectrum completedHilbert := (base c).F.energy
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let W := E.bounded (newtonColourWeight d σ)
        ∀ u : completedHilbert.E, ‖W (V u)‖ ≤ Real.exp (d/2000) * ‖W u‖) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ {k : ℝ}, 0 ≤ k → k ≤ 3 → ∀ v : completedHilbert.E,
      ‖V v - E.P (newtonColourBand d (k+1)) (V v)‖ ≤
        ‖v - E.P (newtonColourBand d k) v‖ + 2*Real.exp (-d/2000)*‖v‖ := by
  intro E k hk₀ hk₃ v
  have h := energy_band_of_growth E hd V hGrowth hk₀ (by linarith : k ≤ k+1)
    (by linarith : k+1 ≤ 4) v
  rwa [show d/2000 - (k+1-k)*(d/1000) = -d/2000 by ring] at h

/-- The quarter-band preparation fits the first full band with an
exponential error whose rate reflects the three-quarter widening. -/
theorem newton_local_energy_first (c : Constants) {d : ℝ} (hd : 0 < d)
    (V : Unitary completedHilbert completedHilbert)
    (hGrowth : let E : Spectrum completedHilbert := (base c).F.energy
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let W := E.bounded (newtonColourWeight d σ)
        ∀ u : completedHilbert.E, ‖W (V u)‖ ≤ Real.exp (d/2000) * ‖W u‖) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ v : completedHilbert.E, ‖V v - E.P (newtonColourBand d 1) (V v)‖ ≤
      ‖v - E.P (newtonColourBand d (1/4)) v‖ + 2*Real.exp (-d/4000)*‖v‖ := by
  intro E v
  have h := energy_band_of_growth E hd V hGrowth (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) ≤ 1) (by norm_num) v
  rwa [show d/2000 - (1-1/4)*(d/1000) = -d/4000 by ring] at h

end QG.Scalar.Laboratory
