import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenCoherent
import QG.Scalar.Integration.LocalTests.RegisteredBandPosition
import QG.Scalar.Integration.LocalTests.RegisteredBandStep
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeak
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! A bounded operator approximated by band lifts on each total-count square
is itself a band lift on the completed field. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private split_exp from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private join_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredBandStep
open private hit_square_inner from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeak
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem countSquare_matrix {n : ℕ} {u v : completedHilbert.E}
    (hu : newtonHitQ n u = u) (hv : newtonHitQ n v = v)
    {A B : Op completedHilbert} {ε : ℝ}
    (h : ‖newtonHitQ n * A * newtonHitQ n - newtonHitQ n * B * newtonHitQ n‖ ≤ ε) :
    ‖⟪u, A v⟫_ℂ - ⟪u, B v⟫_ℂ‖ ≤ ε * (‖u‖ * ‖v‖) := by
  let D := newtonHitQ n * A * newtonHitQ n - newtonHitQ n * B * newtonHitQ n
  have hD : ⟪u, D v⟫_ℂ = ⟪u, A v⟫_ℂ - ⟪u, B v⟫_ℂ := by
    change ⟪u, (newtonHitQ n * A * newtonHitQ n) v -
      (newtonHitQ n * B * newtonHitQ n) v⟫_ℂ = _
    rw [inner_sub_right, hit_square_inner, hit_square_inner, hu, hv]
  rw [← hD, ← mul_left_comm]
  exact (norm_inner_le_norm u (D v)).trans
    (mul_le_mul_of_nonneg_left
      ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))) (norm_nonneg u))

private theorem bandLift_count_matrix {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) (A : Op completedHilbert) {n : ℕ}
    (hA : ∀ ε > (0 : ℝ), ∃ K : Op (bandSpace c V),
      ‖newtonHitQ n * A * newtonHitQ n - newtonHitQ n * bandLift c hV K * newtonHitQ n‖ ≤ ε)
    {v w v' w' : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    (hv' : InRegion (base c) Vᶜ v') (hw' : InRegion (base c) V w')
    (hj : finiteCount (base c) n (join hV hv hw))
    (hj' : finiteCount (base c) n (join hV hv' hw'))
    (hc : finiteCount (base c) n w) (hc' : finiteCount (base c) n w') :
    ⟪join hV hv hw, A (join hV hv' hw')⟫_ℂ = ⟪v, v'⟫_ℂ * ⟪w, A w'⟫_ℂ := by
  let u := join hV hv hw
  let u' := join hV hv' hw'
  let z := ⟪v, v'⟫_ℂ
  change ⟪u, A u'⟫_ℂ = z * ⟪w, A w'⟫_ℂ
  by_contra hne
  let d := ‖⟪u, A u'⟫_ℂ - z * ⟪w, A w'⟫_ℂ‖
  let C := ‖u‖ * ‖u'‖ + ‖z‖ * (‖w‖ * ‖w'‖)
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hC : 0 < C + 1 := by dsimp only [C]; positivity
  let ε := d / (C + 1)
  have hε : 0 < ε := div_pos hd hC
  obtain ⟨K, hK⟩ := hA ε hε
  let B := bandLift c hV K
  obtain ⟨hz, hjoin⟩ := bandLift_join hV K hv' hw'
  have hB : ⟪u, B u'⟫_ℂ = z * ⟪w, B w'⟫_ℂ := by
    change ⟪join hV hv hw, bandLift c hV K (join hV hv' hw')⟫_ℂ = _
    rw [hjoin]
    exact join_inner hV hv hw hv' hz
  have h1 := countSquare_matrix (n := n) hj hj' hK
  have h2 := countSquare_matrix (n := n) hc hc' hK
  change ‖⟪u, A u'⟫_ℂ - ⟪u, B u'⟫_ℂ‖ ≤ ε * (‖u‖ * ‖u'‖) at h1
  change ‖⟪w, A w'⟫_ℂ - ⟪w, B w'⟫_ℂ‖ ≤ ε * (‖w‖ * ‖w'‖) at h2
  have he : d = ‖(⟪u, A u'⟫_ℂ - ⟪u, B u'⟫_ℂ) +
      z * (⟪w, B w'⟫_ℂ - ⟪w, A w'⟫_ℂ)‖ := by
    unfold d
    rw [hB]
    congr 1
    ring
  have hbound : d ≤ ε * C := by
    calc
      d ≤ ‖⟪u, A u'⟫_ℂ - ⟪u, B u'⟫_ℂ‖ +
          ‖z * (⟪w, B w'⟫_ℂ - ⟪w, A w'⟫_ℂ)‖ := he.le.trans (norm_add_le _ _)
      _ ≤ ε * (‖u‖ * ‖u'‖) + ‖z‖ * (ε * (‖w‖ * ‖w'‖)) := by
        rw [norm_sub_rev] at h2
        rw [norm_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg z))
      _ = ε * C := by unfold C; ring
  have hcancel : ε * (C + 1) = d := div_mul_cancel₀ _ (ne_of_gt hC)
  nlinarith only [hbound, hcancel, hε]

private theorem bandJoin_tendsto {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {v w : (base c).H.E} {vs ws : ℕ → (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    (hvs : ∀ m, InRegion (base c) Vᶜ (vs m))
    (hws : ∀ m, InRegion (base c) V (ws m))
    (hvlim : Tendsto vs atTop (𝓝 v)) (hwlim : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun m => join hV (hvs m) (hws m)) atTop (𝓝 (join hV hv hw)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hs : Tendsto (fun m => dist (join hV (hvs m) (hws m)) (join hV hv hw) ^ 2)
      atTop (𝓝 (dist (join hV hv hw) (join hV hv hw) ^ 2)) := by
    simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), join_norm, join_inner]
    have hinner := (hvlim.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))).mul
      (hwlim.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w)))
    exact (((hvlim.norm.mul hwlim.norm).pow 2).sub
      (tendsto_const_nhds.mul (RCLike.continuous_re.tendsto _ |>.comp hinner))).add
        tendsto_const_nhds
  simpa only [dist_self, Real.sqrt_sq dist_nonneg, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Real.sqrt_zero] using hs.sqrt

private theorem bandLift_join_matrix {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) (A : Op completedHilbert)
    (hA : ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ K : Op (bandSpace c V),
      ‖newtonHitQ n * A * newtonHitQ n - newtonHitQ n * bandLift c hV K * newtonHitQ n‖ ≤ ε)
    {v w v' w' : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    (hv' : InRegion (base c) Vᶜ v') (hw' : InRegion (base c) V w') :
    ⟪join hV hv hw, A (join hV hv' hw')⟫_ℂ = ⟪v, v'⟫_ℂ * ⟪w, A w'⟫_ℂ := by
  let supportedCut {U : Set Space3} {y : (base c).H.E}
      (hy : InRegion (base c) U y) (m : ℕ) : InRegion (base c) U (newtonHitQ m y) :=
    inRegion_project hy ShellObservable.number measurableSet_Iic
  have hCut (y : (base c).H.E) :
      Tendsto (fun m => newtonHitQ m y) atTop (𝓝 y) :=
    spectrum_Iic_tendsto (base c).F.number y
  have hLeft := bandJoin_tendsto hV hv hw (supportedCut hv) (supportedCut hw) (hCut v) (hCut w)
  have hRight := bandJoin_tendsto hV hv' hw' (supportedCut hv') (supportedCut hw') (hCut v') (hCut w')
  have hlimL := hLeft.inner (𝕜 := ℂ) ((A.continuous.tendsto _).comp hRight)
  have hlimR := ((hCut v).inner (𝕜 := ℂ) (hCut v')).mul
    ((hCut w).inner (𝕜 := ℂ) ((A.continuous.tendsto _).comp (hCut w')))
  refine tendsto_nhds_unique hlimL (hlimR.congr ?_)
  intro m
  have hc (y : (base c).H.E) := newtonHitQ_count c m y
  have hle : m ≤ m + m := Nat.le_add_right _ _
  exact (bandLift_count_matrix hV A (hA (m + m))
    (supportedCut hv m) (supportedCut hw m) (supportedCut hv' m) (supportedCut hw' m)
    (join_finiteCount hV _ _ (hc v) (hc w)) (join_finiteCount hV _ _ (hc v') (hc w'))
    (finiteCount_mono hle (hc w)) (finiteCount_mono hle (hc w'))).symm

/-- Arbitrary operator-norm approximation by band lifts on every total-count
square determines a single exact lift on the completed field. -/
theorem broad_band_lift_limit (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (A : Op completedHilbert)
    (hA : ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ K : Op (bandSpace c V),
      ‖newtonHitQ n * A * newtonHitQ n - newtonHitQ n * bandLift c hV K * newtonHitQ n‖ ≤ ε) :
    ∃ K : Op (bandSpace c V), A = bandLift c hV K := by
  apply newton_hidden_coherent_bandLift c hV A
  intro f g hf hg
  obtain ⟨hfo, hfi, hF⟩ := split_exp c hV hf
  obtain ⟨hgo, hgi, hG⟩ := split_exp c hV hg
  change ⟪(base c).F.expVec f, A ((base c).F.expVec g)⟫_ℂ = _
  rw [hF, hG]
  exact bandLift_join_matrix hV A hA hfo hfi hgo hgi

end QG.Scalar.Dynamics.Radiation
