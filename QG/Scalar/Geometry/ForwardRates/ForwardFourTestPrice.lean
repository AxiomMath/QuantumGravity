import QG.Scalar.Geometry.ForwardRates.ForwardFourPrimalBounds
import QG.Scalar.Geometry.ForwardRates.ForwardFourGraphBounds
import QG.Scalar.Geometry.ForwardRates.ForwardPrimalTest

/-! The physical test is bounded by the value and rate prices of the
completed order-four stationary graph. -/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry QG.Canonical.BH.RegularFlow
open private baseRates_continuous from QG.Scalar.Geometry.Dirichlet.PerturbAction
open private phaseFourAuxiliary_zero from QG.Scalar.Geometry.ForwardRates.ForwardFourDeterminant

set_option maxHeartbeats 1000000

theorem forward_primal_test_le_of_density_bounds {Y y : Amp} {b a : Aux}
    {v r : ℝ}
    (hV : ∀ x, ‖(baseDensityValues units Y b x).coords -
      (baseDensityValues units y a x).coords‖ ≤ v)
    (hR : let D := (fun x => (baseDensityRates units Y b x).coords) -
        (fun x => (baseDensityRates units y a x).coords)
      MemLp D 3 volume ∧ lpNorm D 3 volume ≤ r) :
    forwardPrimalTest Y y b a ≤ 9 * v + 36 * r := by
  let D := (fun x => (baseDensityRates units Y b x).coords) -
    (fun x => (baseDensityRates units y a x).coords)
  have hL {f : Function3} (h : ∀ x, ‖f x‖ ≤ ‖D x‖) : lpNorm f 3 volume ≤ r :=
    (lpNorm_mono_real hR.1.norm h).trans
      ((lpNorm_norm hR.1.aestronglyMeasurable _).trans_le hR.2)
  have hv (i j : Axis) :
      sSup (range fun x => ‖spatialMetric units Y b x i j - spatialMetric units y a x i j‖) ≤ v := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    let V := (baseDensityValues units Y b x).coords - (baseDensityValues units y a x).coords
    have h : ‖V.1 i j‖ ≤ ‖V‖ :=
      (norm_le_pi_norm (V.1 i) j).trans ((norm_le_pi_norm V.1 i).trans (norm_fst_le V))
    exact h.trans (hV x)
  have hg (k i j : Axis) :
      lpNorm (entryD (spatialMetric units Y b) k i j -
        entryD (spatialMetric units y a) k i j) 3 volume ≤ r := by
    apply hL
    intro x
    change ‖(D x).1 k i j‖ ≤ ‖D x‖
    exact (norm_le_pi_norm ((D x).1 k i) j).trans
      ((norm_le_pi_norm ((D x).1 k) i).trans ((norm_le_pi_norm (D x).1 k).trans (norm_fst_le _)))
  have hm (i j : Axis) :
      lpNorm (fun x => spatialMomentum units Y b x i j - spatialMomentum units y a x i j) 3 volume ≤ r := by
    apply hL
    intro x
    have h : ‖(D x).2.1 i j‖ ≤ ‖D x‖ := (norm_le_pi_norm ((D x).2.1 i) j).trans
      ((norm_le_pi_norm (D x).2.1 i).trans ((norm_fst_le _).trans (norm_snd_le _)))
    have he : (D x).2.1 = (spatialMomentum units Y b x - spatialMomentum units y a x : Mat3) := by
      simp only [D,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,DensityRates.coords,baseDensityRates,
        densityRates,Energy.momentum_data]
      rfl
    rw [he, Matrix.sub_apply] at h
    exact h
  unfold forwardPrimalTest
  calc
    _ ≤ ((∑ _i : Axis, ∑ _j : Axis, v) + (∑ _k : Axis, ∑ _i : Axis, ∑ _j : Axis, r)) +
        (∑ _i : Axis, ∑ _j : Axis, r) :=
      add_le_add
        (add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hv i j)
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hg k i j))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hm i j)
    _ = _ := by simp [Axis]; ring

private theorem rates_continuous_of_stationary {y : Amp} {a : Aux} (hy : SmoothEnergy y)
    (ha : Energy.Stationary units y 0 a) :
    Continuous (fun x => (baseDensityRates units y a x).coords) := by
  obtain ⟨hg,hp,hs,hf,hn,hb⟩ := baseRates_continuous
    (Energy.regularPoint_of_stationary ha hy) hy (fun u hu => (ha.regular u hu).1 2)
  exact (continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => hg i j k).prodMk
    ((continuous_pi fun i => continuous_pi fun j => hp i j).prodMk
      (hs.prodMk ((continuous_pi hf).prodMk
        ((continuous_pi hn).prodMk (continuous_pi fun i => continuous_pi fun j => hb i j)))))

/-- On the order-four stationary graph the actual physical primal test
costs one common constant times the free order-four norm. -/
theorem continuation_phaseFour_primal_test_price
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} {r : ℝ} (hr : 0 < r)
    {Z : K → Phase → AuxiliarySlot → ScalarCompletion 4}
    (hZ : UniformFrechetBounds 2 (ball 0 r) Z) (hZero : ∀ t, Z t 0 = 0) :
    ∃ L ≥ (0 : ℝ), ∀ (t : K) (Y : Amp) (b : Aux),
      SmoothEnergy Y → Energy.Stationary units Y 0 b →
      let p := coordinates 4 (Y - A.y t)
      p ∈ ball (0 : Phase) r → phaseFourAuxiliary (A.a t) (p,Z t p) = b →
      forwardPrimalTest Y (A.y t) b (A.a t) ≤ L * xNorm 4 (Y - A.y t) := by
  obtain ⟨Cv,hCv,hValue⟩ := phaseFour_physical_values_difference_le
  obtain ⟨Ck,hCk,hRate⟩ := phaseFour_physical_rates_difference_le
  obtain ⟨S,hS,hBound⟩ := hZ.bounds
  have hLip (t : K) : LipschitzOnWith ⟨S,hS⟩ (Z t) (ball 0 r) := by
    apply (convex_ball (0 : Phase) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => ((hZ.smooth t).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide)
    · intro x hx
      have h := hBound t x hx 1 (by decide)
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx, norm_iteratedFDeriv_one] at h
      exact h
  refine ⟨(9 * Cv + 36 * Ck) * (S+1), by positivity, ?_⟩
  intro t Y b hY hb p hp he
  let y := A.y t
  let a := A.a t
  let z := (p,Z t p)
  have hy : SmoothEnergy y := (A.lift t).2.1
  have ha : Energy.Stationary units y 0 a := (A.lift t).2.2.2.2.2.1
  have hz : coordinates 4 y + z.1 = coordinates 4 Y := by
    change coordinates 4 y + coordinates 4 (Y - y) = coordinates 4 Y
    rw [coordinates_sub (hY 4) (hy 4)]
    abel
  have hV (x : Space3) :
      ‖(baseDensityValues units Y b x).coords - (baseDensityValues units y a x).coords‖ ≤ Cv * ‖z‖ := by
    rw [← he]
    exact hValue hy hY (continuation_centre_value_spatialJetMemLp A t) z hz x
  have hD₀ : MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume :=
    (continuation_centre_rate_spatialJetMemLp A t).memLp []
  have hz₀ : coordinates 4 y + (0 : StrongPhaseFourParameter).1 = coordinates 4 y := by simp
  obtain ⟨hDLp,_,hDPrice⟩ := hRate y Y y a hy hY hy (fun u hu => (ha.regular u hu).1 2) hD₀
    z 0 hz hz₀ (by rw [he]; exact rates_continuous_of_stationary hY hb)
    (by rw [phaseFourAuxiliary_zero]; exact rates_continuous_of_stationary hy ha)
  rw [show phaseFourAuxiliary a z = b from he] at hDLp
  rw [show phaseFourAuxiliary a z = b from he, phaseFourAuxiliary_zero, sub_zero] at hDPrice
  have hTest := forward_primal_test_le_of_density_bounds hV ⟨hDLp.sub hD₀,hDPrice⟩
  have hZp := (hLip t).dist_le_mul p hp 0 (mem_ball_self hr)
  rw [hZero, dist_zero_right, dist_zero_right] at hZp
  have hParam : ‖z‖ ≤ (S+1) * ‖p‖ := by
    rw [show z = (p,Z t p) from rfl, Prod.norm_def, max_le_iff]
    change ‖Z t p‖ ≤ S * ‖p‖ at hZp
    constructor
    · change ‖p‖ ≤ (S+1) * ‖p‖
      nlinarith [mul_nonneg hS (norm_nonneg p)]
    · change ‖Z t p‖ ≤ (S+1) * ‖p‖
      nlinarith [norm_nonneg p]
  calc
    _ ≤ 9 * (Cv * ‖z‖) + 36 * (Ck * ‖z‖) := hTest
    _ = (9 * Cv + 36 * Ck) * ‖z‖ := by ring
    _ ≤ (9 * Cv + 36 * Ck) * ((S+1) * ‖p‖) := mul_le_mul_of_nonneg_left hParam (by positivity)
    _ = ((9 * Cv + 36 * Ck) * (S+1)) * ‖p‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm (x_sub (hY 4) (hy 4))) (by positivity)

end QG.Scalar.Geometry.Dirichlet
