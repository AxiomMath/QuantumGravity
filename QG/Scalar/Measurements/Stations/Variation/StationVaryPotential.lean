import QG.Scalar.Measurements.Stations.Waves.StationWavePotential
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform parameter variation of the wave potential on the closed triangle. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWavePotential_principal
  from QG.Scalar.Measurements.Stations.Waves.StationWavePotential

set_option autoImplicit false

theorem stationVary_lipschitz {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set X} {S : Set Y} (hK : IsCompact K) (hc : Convex ℝ K) (hS : IsCompact S)
    {f : X × Y → Z} (hf : ∀ p ∈ K ×ˢ S, ContDiffAt ℝ 1 f p) :
    ∃ L > (0:ℝ), ∀ x ∈ K, ∀ y ∈ K, ∀ p ∈ S,
      ‖f (x,p) - f (y,p)‖ ≤ L * ‖x-y‖ := by
  have hCont : ContinuousOn (fderiv ℝ f) (K ×ˢ S) :=
    fun q hq => ((hf q hq).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod hS).exists_bound_of_continuousOn hCont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx y hy p hp
  have hIn (q : X × Y) (hq : q ∈ K ×ˢ {p}) : q ∈ K ×ˢ S :=
    ⟨hq.1, (mem_singleton_iff.mp hq.2).symm ▸ hp⟩
  have hMean := (hc.prod (convex_singleton p)).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (fun q hq => (hf q (hIn q hq)).differentiableAt_one)
    (fun q hq => (hC q (hIn q hq)).trans (le_max_left C 1))
    (show (y,p) ∈ K ×ˢ {p} from ⟨hy,rfl⟩) (show (x,p) ∈ K ×ˢ {p} from ⟨hx,rfl⟩)
  simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_left (norm_nonneg (x-y))] using hMean

theorem stationVary_potential {b : ℝ} (hb : 0 < b) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hc : Convex ℝ K) {u v : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (h : ∀ θ ∈ K, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 →
      ContDiffAt ℝ 1 u (θ,p) ∧ ContDiffAt ℝ 1 v (θ,p)) :
    ∃ L > (0:ℝ), ∀ θ ∈ K, ∀ φ ∈ K, ∀ m : ModeIndex, ∀ p : ℝ × ℝ,
      0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      |stationWavePotential id (fun q => u (θ,q)) (fun q => v (θ,q)) m p -
       stationWavePotential id (fun q => u (φ,q)) (fun q => v (φ,q)) m p| ≤
      (1+(m.degree:ℝ))^2 * (L * ‖θ-φ‖) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 + p.2 ≤ b ∧ 0 ≤ p.2}
  have hSClosed : IsClosed S :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
  have hS : IsCompact S := by
    have hInterval : IsCompact (uIcc 0 b) := isCompact_uIcc
    refine (hInterval.prod hInterval).of_isClosed_subset hSClosed ?_
    rw [uIcc_of_le hb.le]
    rintro p ⟨h1,hSum,h2⟩
    exact ⟨⟨h1,by linarith only [hSum,h2]⟩, ⟨h2,by linarith only [hSum,h1]⟩⟩
  have hUV (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ K ×ˢ S) :
      ContDiffAt ℝ 1 (fun t => (u t,v t)) q := by
    obtain ⟨hu,hv⟩ := h q.1 hq.1 q.2 hq.2.1 hq.2.2.1 hq.2.2.2
    exact hu.prodMk hv
  obtain ⟨L,hL,hLip⟩ := stationVary_lipschitz hK hc hS hUV
  refine ⟨L,hL,?_⟩
  intro θ hθ φ hφ m p h1 hSum h2
  have hDif : max |u (θ,p) - u (φ,p)| |v (θ,p) - v (φ,p)| ≤ L * ‖θ-φ‖ := by
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using
      hLip θ hθ φ hφ p ⟨h1,hSum,h2.le⟩
  have hAng : 0 ≤ angular m := by
    unfold angular
    positivity
  have hDegree : angular m + 1 ≤ (1+(m.degree:ℝ))^2 := by
    unfold angular
    nlinarith only [Nat.cast_nonneg (α := ℝ) m.degree]
  have hCancel :
      stationWavePotential id (fun q => u (θ,q)) (fun q => v (θ,q)) m p -
        stationWavePotential id (fun q => u (φ,q)) (fun q => v (φ,q)) m p =
      angular m * (u (θ,p) - u (φ,p)) + (v (θ,p) - v (φ,p)) := by
    simp only [stationWavePotential,id_eq,stationWavePotential_principal _ _ _ h2.ne']
    ring
  rw [hCancel]
  calc
    _ ≤ |angular m * (u (θ,p) - u (φ,p))| + |v (θ,p) - v (φ,p)| := abs_add_le _ _
    _ = angular m * |u (θ,p) - u (φ,p)| + |v (θ,p) - v (φ,p)| := by
      rw [abs_mul,abs_of_nonneg hAng]
    _ ≤ angular m * (L * ‖θ-φ‖) + L * ‖θ-φ‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hDif) hAng)
        ((le_max_right _ _).trans hDif)
    _ = (angular m + 1) * (L * ‖θ-φ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDegree (mul_nonneg hL.le (norm_nonneg _))

end QG.Scalar.Measurements.Stations
