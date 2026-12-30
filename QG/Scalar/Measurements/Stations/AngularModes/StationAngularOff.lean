import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSmooth
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSmoothFamily
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularStep
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularUniform

/-! Off-characteristic decay with compact normalized frequency parameters.
The denominator is inverted only on the original support on the unit sphere. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 700000

private theorem stationAngularStep_bound {R a b c X Y : ℝ} {r : ℕ}
    (hR : 1 ≤ R) (h : R^2 * a = -(b + R*c))
    (hb : R^r * |b| ≤ X) (hc : R^r * |c| ≤ Y) :
    R^(r+1) * |a| ≤ X + Y := by
  have hr := zero_lt_one.trans_le hR
  apply le_of_mul_le_mul_left _ hr
  calc
    _ = R^r * |R^2 * a| := by rw [abs_mul,abs_of_nonneg (sq_nonneg R),pow_succ]; ring
    _ = R^r * |b + R*c| := by rw [h,abs_neg]
    _ ≤ R^r * (|b| + |R*c|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ R * (R^r * |b| + R^r * |c|) := by
      rw [abs_mul,abs_of_pos hr,mul_add,mul_add R,mul_left_comm (R^r) R]
      exact add_le_add (le_mul_of_one_le_left (by positivity) hR) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hb hc) hr.le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem stationAngularSlice_smooth {A : E → Function3}
    (h : ContDiff ℝ ∞ (Function.uncurry A)) (a : E) : ContDiff ℝ ∞ (A a) :=
  h.comp (contDiff_const.prodMk contDiff_id)

/-- The gap is required only for the parameters, radius and harmonic
under consideration. Each induction step uses the same compact set
and gap, for new smooth amplitudes independent of the large radius. -/
theorem stationAngularOff {U : Set E} (hU : IsCompact U) {K : Set Space3}
    {f : E → Function3} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) {δ : ℝ} (hδ : 0 < δ)
    {A : E → Function3} (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hs : ∀ a, tsupport (A a) ⊆ K) (r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ a ∈ U, ∀ R ≥ (1:ℝ), ∀ (θ : ℝ) (i : QG.Scalar.Laboratory.SolidHarmonicIndex),
      b a = (i.1:ℝ)*(i.1+1)/R^2 →
      (∀ n : Angle, n.val ∈ K → δ ≤ |stationAngularSymbol (f a) n.val - b a|) →
      R^r * |QG.Scalar.Laboratory.solidCoefficient (fun x => A a x * Real.cos (R * f a x + θ)) i| ≤ C := by
  induction r generalizing A with
  | zero =>
    obtain ⟨C,hC,h⟩ := stationAngularUniform hU hA hf
    exact ⟨C,hC,fun a ha R _ θ i _ _ => by simpa only [pow_zero,one_mul] using h a ha R θ i⟩
  | succ r ih =>
    obtain ⟨g,hg,hInv⟩ := stationAngularReciprocal hδ
    let B (a : E) : Function3 := fun x => g (stationAngularSymbol (f a) x - b a) * A a x
    have hB : ContDiff ℝ ∞ (Function.uncurry B) :=
      (hg.comp ((stationAngularSymbol_smooth hf).sub (hb.comp contDiff_fst))).mul hA
    have hS (a : E) : tsupport (B a) ⊆ K :=
      (show tsupport (B a) ⊆ tsupport (A a) from tsupport_mul_subset_right).trans (hs a)
    obtain ⟨X,hX,hL⟩ := ih (A := fun a => QG.Scalar.Laboratory.angularLaplace (B a))
      (stationAngularLaplace_smooth hB)
      (fun a => (stationAngularLaplace_support _).trans (hS a))
    obtain ⟨Y,hY,hT⟩ := ih (A := fun a => stationAngularTransport (B a) (f a))
      (stationAngularTransport_smooth hB hf)
      (fun a => (stationAngularTransport_support _ _).trans (hS a))
    refine ⟨X+Y,add_nonneg hX hY,?_⟩
    intro a ha R hR θ i hi hGap
    have hEq (n : Angle) : (stationAngularSymbol (f a) n.val -
        (i.1:ℝ)*(i.1+1)/R^2) * B a n.val = A a n.val := by
      rw [← hi]
      dsimp only [B]
      by_cases hn : n.val ∈ K
      · rw [← mul_assoc,hInv _ (hGap n hn),one_mul]
      · have h0 : A a n.val = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hs a h))
        rw [h0,mul_zero,mul_zero]
    exact stationAngularStep_bound hR
      (stationAngularStep (stationAngularSlice_smooth hA a) (stationAngularSlice_smooth hB a)
        (stationAngularSlice_smooth hf a) (zero_lt_one.trans_le hR) θ i hEq)
      (hL a ha R hR θ i hi hGap) (hT a ha R hR (θ+Real.pi/2) i hi hGap)

end QG.Scalar.Measurements.Stations
