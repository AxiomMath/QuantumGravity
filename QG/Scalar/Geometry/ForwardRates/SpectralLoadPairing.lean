import QG.Scalar.Geometry.Dirichlet.SpectralLoad
import QG.Scalar.Geometry.Dirichlet.SpectralLoadTest
import QG.Scalar.Geometry.ForwardRates.PositionInput
import QG.Scalar.Geometry.ForwardRates.VelocityInput

/-! The smoothed canonical rates represent the unsmoothed spatial L² loads. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

private theorem spatialWeight_append (a b : List Axis) (w : Space3 → ℂ) :
    spatialWeight (a ++ b) w = spatialWeight a (spatialWeight b w) := by
  simp only [spatialWeight, List.foldr_append]

private theorem spatialDerivative_append (a b : List Axis) (f : Function3) :
    spatialDerivative f (a ++ b) = spatialDerivative (spatialDerivative f b) a := by
  simp only [spatialDerivative, List.foldr_append]

private theorem spatialWeight_sq (w : Space3 → ℂ) (i : Axis) (k : Space3) :
    spatialWeight [i, i] w k = -(k i : ℂ) ^ 2 * w k := by
  change (k i : ℂ) * Complex.I * ((k i : ℂ) * Complex.I * w k) = _
  calc
    _ = (k i : ℂ) ^ 2 * Complex.I ^ 2 * w k := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private theorem ellipticSpectrum (w f : Space3 → ℂ) (k : Space3) :
    w k * f k - (∑ i : Axis, spatialWeight [i, i] w k * f k) +
      (∑ i : Axis, ∑ j : Axis, spatialWeight [j, j, i, i] w k * f k) =
      (smoothingSymbol k : ℂ) * (w k * f k) := by
  have hnorm : (∑ i : Axis, (k i : ℂ) ^ 2) = (‖k‖ : ℂ) ^ 2 := by
    exact_mod_cast (EuclideanSpace.real_norm_sq_eq k).symm
  have h2 : (∑ i : Axis, spatialWeight [i, i] w k * f k) = -(‖k‖ : ℂ) ^ 2 * (w k * f k) := by
    simp only [spatialWeight_sq, mul_assoc, ← Finset.sum_mul, Finset.sum_neg_distrib, hnorm]
  have hfour (i j : Axis) : spatialWeight [j, j, i, i] w k = (k i : ℂ) ^ 2 * (k j : ℂ) ^ 2 * w k := by
    change spatialWeight ([j, j] ++ [i, i]) w k = _
    rw [spatialWeight_append, spatialWeight_sq, spatialWeight_sq]
    ring
  have h4 : (∑ i : Axis, ∑ j : Axis, spatialWeight [j, j, i, i] w k * f k) = (‖k‖ : ℂ) ^ 4 * (w k * f k) := by
    calc
      _ = ∑ i : Axis, (k i : ℂ) ^ 2 * ((∑ j : Axis, (k j : ℂ) ^ 2) * (w k * f k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hfour]
        ring
      _ = _ := by rw [← Finset.sum_mul, hnorm]; ring
  rw [h2, h4]
  push_cast [smoothingSymbol]
  ring

private def rateSpectrum (w : Space3 → ℂ) (t : ℝ) (i : Component) (v : Amp) : Space3 → ℂ :=
  fun k => w k * (v k i + t • realMate v k i)

private theorem rateSpectrum_smooth (w : Space3 → ℂ) (t : ℝ) (i : Component) (v : Amp) (k : Space3) :
    rateSpectrum w t i (smoothAmp v) k = ((smoothingSymbol k : ℂ)⁻¹) * rateSpectrum w t i v k := by
  have hneg : smoothingSymbol (-k) = smoothingSymbol k := by simp [smoothingSymbol]
  simp only [rateSpectrum, realMate, smoothAmp, weightedAmp, Pi.smul_apply, Complex.real_smul,
    hneg, map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
  ring

private theorem ellipticField_spectrum (d : Amp → Function3) (w : Space3 → ℂ) (t : ℝ) (i : Component)
    (hs : ∀ {v : Amp}, SmoothEnergy v → ∀ a : List Axis,
      Integrable (rateSpectrum (spatialWeight a w) t i v) ∧
        spatialDerivative (d v) a = inverseReal (rateSpectrum (spatialWeight a w) t i v))
    {v : Amp} (hv : SmoothEnergy v) : ellipticField (d (smoothAmp v)) = d v := by
  funext x
  let s (a : List Axis) := rateSpectrum (spatialWeight a w) t i (smoothAmp v)
  let K (k : Space3) := cis ⟪k, x⟫_ℝ
  let F (a : List Axis) (k : Space3) := K k * s a k
  let L : ℂ →L[ℝ] ℝ := ((2 * Real.pi) ^ (-3 / 2 : ℝ)) • Complex.reCLM
  have hF (a : List Axis) : Integrable (F a) :=
    (hs (smoothAmp_smooth hv) a).1.bdd_mul (show Measurable K by unfold K cis; fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun k => (Complex.norm_exp_I_mul_ofReal _).le)
  have hD (a : List Axis) : spatialDerivative (d (smoothAmp v)) a x = L (∫ k, F a k) :=
    congrFun (hs (smoothAmp_smooth hv) a).2 x
  have hP : (∫ k, F [] k - (∑ j : Axis, F [j, j] k) + ∑ j : Axis, ∑ l : Axis, F [l, l, j, j] k) =
      (∫ k, F [] k) - (∑ j : Axis, ∫ k, F [j, j] k) +
        ∑ j : Axis, ∑ l : Axis, ∫ k, F [l, l, j, j] k := by
    have h2 : Integrable (fun k => ∑ j : Axis, F [j, j] k) :=
      integrable_finsetSum Finset.univ (fun j _ => hF [j, j])
    have h4 (j : Axis) : Integrable (fun k => ∑ l : Axis, F [l, l, j, j] k) :=
      integrable_finsetSum Finset.univ (fun l _ => hF [l, l, j, j])
    have hAdd := integral_add ((hF []).sub h2) (integrable_finsetSum Finset.univ (fun j _ => h4 j))
    simp only [Pi.sub_apply] at hAdd
    rw [hAdd, integral_sub (hF []) h2, integral_finsetSum _ (fun j _ => hF [j, j]),
      integral_finsetSum _ (fun j _ => h4 j)]
    simp_rw [integral_finsetSum _ (fun l _ => hF [l, l, _, _])]
  change spatialDerivative (d (smoothAmp v)) [] x -
    (∑ j : Axis, spatialDerivative (d (smoothAmp v)) [j, j] x) +
      (∑ j : Axis, ∑ l : Axis, spatialDerivative (d (smoothAmp v)) [l, l, j, j] x) =
    spatialDerivative (d v) [] x
  simp_rw [hD]
  rw [(hs hv []).2]
  change _ = L (∫ k, K k * rateSpectrum w t i v k)
  have hPL := congrArg L hP
  simp only [map_add, map_sub, map_sum] at hPL
  rw [← hPL]
  apply congrArg L
  apply integral_congr_ae
  filter_upwards with k
  calc
    _ = K k * (s [] k - (∑ j : Axis, s [j, j] k) + ∑ j : Axis, ∑ l : Axis, s [l, l, j, j] k) := by
      simp only [F, mul_add, mul_sub, Finset.mul_sum]
    _ = _ := by
      have hn : (smoothingSymbol k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
        unfold smoothingSymbol
        positivity)
      simp only [s, rateSpectrum_smooth, ← Finset.mul_sum, ← mul_sub, ← mul_add, rateSpectrum]
      rw [show spatialWeight [] w k = w k from rfl,
        ellipticSpectrum w (fun l => v l i + t • realMate v l i) k,
        ← mul_assoc ((smoothingSymbol k : ℂ)⁻¹), inv_mul_cancel₀ hn, one_mul]

private theorem ratePair_smoothAmp (j : Phase →L[ℝ] Rate) (d : Amp → Function3)
    (hrep : ∀ {v}, SmoothEnergy v → ⇑(rateValue (j (coordinates 2 v))) =ᵐ[volume] d v)
    (hreg : ∀ {v}, SmoothEnergy v → ∀ n : ℕ, ContDiff ℝ n (d v))
    (hell : ∀ {v}, SmoothEnergy v → ellipticField (d (smoothAmp v)) = d v)
    {v : Amp} (hv : X 2 v) (u : Rate) :
    ⟪u, j (coordinates 2 (smoothAmp v))⟫_ℝ = ⟪rateValue u, rateValue (j (coordinates 2 v))⟫_ℝ := by
  let L : Phase →L[ℝ] ℝ := (innerSL ℝ u ∘L j ∘L smoothAmpCoordinates) -
    (innerSL ℝ (rateValue u) ∘L rateValue ∘L j)
  have hL (y : Amp) (hy : SmoothEnergy y) : L (coordinates 2 y) = 0 := by
    change ⟪u, j (smoothAmpCoordinates (coordinates 2 y))⟫_ℝ -
      ⟪rateValue u, rateValue (j (coordinates 2 y))⟫_ℝ = 0
    rw [smoothAmpCoordinates_apply (hy 2), sub_eq_zero]
    exact ratePair_ellipticField u _ _ (hreg (smoothAmp_smooth hy)) (hrep (smoothAmp_smooth hy))
      ((hell hy).symm ▸ hrep hy)
  have he := freeProjection_induction L hL (coordinates 2 v)
  rw [freeProjection_eq hv] at he
  change ⟪u, j (smoothAmpCoordinates (coordinates 2 v))⟫_ℝ -
    ⟪rateValue u, rateValue (j (coordinates 2 v))⟫_ℝ = 0 at he
  rw [smoothAmpCoordinates_apply hv] at he
  exact sub_eq_zero.mp he

private theorem velocity_contDiff_orders {v : Amp} (hv : SmoothEnergy v) (i : Component) (n : ℕ) :
    ContDiff ℝ n (velocity v i) := by
  have h := velocity_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => v)
    (fun _ _ => hv) (fun _ => contDiff_const.contDiffOn) i
  rw [Set.univ_prod_univ, contDiffOn_univ] at h
  have hx : ContDiff ℝ ∞ (fun x : Space3 => ((0 : ℝ), x)) := contDiff_const.prodMk contDiff_id
  exact (h.comp hx).of_le (by simp)

private theorem position_contDiff_orders {v : Amp} (hv : SmoothEnergy v) (i : Component) (n : ℕ) :
    ContDiff ℝ n (position v i) := by
  have h := position_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => v)
    (fun _ _ => hv) (fun _ => contDiff_const.contDiffOn) i
  rw [Set.univ_prod_univ, contDiffOn_univ] at h
  have hx : ContDiff ℝ ∞ (fun x : Space3 => ((0 : ℝ), x)) := contDiff_const.prodMk contDiff_id
  exact (h.comp hx).of_le (by simp)

/-- Inserting the inverse elliptic multiplier in the velocity load converts
its strong rate pairing to the ordinary physical L² pairing. -/
theorem velocityInput_smoothAmp_pair {v : Amp} (hv : X 2 v) (u : Rate) (a : Component) :
    ⟪u, velocityInput a (coordinates 2 (smoothAmp v))⟫_ℝ =
      ⟪rateValue u, rateValue (velocityInput a (coordinates 2 v))⟫_ℝ := by
  apply ratePair_smoothAmp (velocityInput a) (fun y => velocity y a) ?_ ?_ ?_ hv u
  · intro y hy
    exact velocityInput_ae a [] (by simp) hy
  · intro y hy n
    exact velocity_contDiff_orders hy a n
  · refine ellipticField_spectrum (fun y => velocity y a) velocityFourierWeight (-1) a ?_
    intro y hy l
    obtain ⟨hm, he⟩ := velocityDerivative_spectrum (m := l.length + 2) le_rfl hy a
    exact ⟨spectrum_integrable (hy _) hm (-1) a, he⟩

/-- The same elliptic transfer for a spatial gradient of position. -/
theorem positionGradientInput_smoothAmp_pair {v : Amp} (hv : X 2 v) (u : Rate)
    (a : Component) (i : Axis) :
    ⟪u, gradientRate i (positionInput a (coordinates 2 (smoothAmp v)))⟫_ℝ =
      ⟪rateValue u, rateValue (gradientRate i (positionInput a (coordinates 2 v)))⟫_ℝ := by
  apply ratePair_smoothAmp (gradientRate i ∘L positionInput a) (fun y => partialD (position y a) i)
    ?_ ?_ ?_ hv u
  · intro y hy
    have h : (fun x => scalarValue x (positionInput a (coordinates 2 y))) = position y a :=
      funext (positionInput_apply hy a)
    exact (gradientRate_ae i _).trans (EventuallyEq.of_eq (congrArg (fun f => partialD f i) h))
  · intro y hy n
    exact partialD_smooth (position_contDiff_orders hy a (n + 1)) i
  · refine ellipticField_spectrum (fun y => partialD (position y a) i)
      (spatialWeight [i] positionFourierWeight) 1 a ?_
    intro y hy l
    obtain ⟨hm, he⟩ := positionDerivative_spectrum (m := (l ++ [i]).length + 2) le_rfl hy a
    rw [spatialWeight_append] at hm he
    rw [spatialDerivative_append] at he
    exact ⟨spectrum_integrable (hy _) hm 1 a, he⟩

end QG.Scalar.Geometry.Dirichlet
