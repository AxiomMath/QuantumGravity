import QG.Scalar.Measurements.Stations.Pulses.StationMomentBare
import QG.Scalar.Measurements.Stations.Pulses.StationMomentBound
import QG.Scalar.Measurements.Stations.Pulses.StationMomentHS
import QG.Scalar.Measurements.Stations.Pulses.StationMomentQuadratic

/-! Ordered products of centred quadratics on vacuum sites and bare letters with idle. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares
open scoped InnerProductSpace Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The constant is chosen before the number of sites, all Hilbert
spaces, coefficients, words of length at most six and idle vectors.
For a word of letters, q only fixes which sites carry letters. -/
theorem stationMomentEstimate {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (0:ℝ), ∀ {ι σ β : Type} [Fintype ι] [Fintype σ] [Fintype β] {H K : Hilbert}
    (V : (ι → ℕ) → K.E → H.E)
    (_hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : ι × Bool → Module.End ℂ H.E), StationMomentLadder V R →
    ∀ (q : ι → Option Bit) (b : σ → ι → Option Bit),
    Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
    ∀ (v : σ → K.E) (l : List β), Fintype.card β ≤ 6 → l.Nodup → (∀ j, j ∈ l) →
    ∀ M : β → Matrix (ι × Bool) (ι × Bool) ℝ,
      let w := stationMomentBare V a b v
      let Q := stationMomentQuadratic R (stationMomentBase a q)
      ‖⟪w,(l.map (fun j => Q (M j))).reverse.prod w⟫_ℂ‖ ≤
        C * (∏ j, ‖M j‖) * ‖w‖^2 := by
  obtain ⟨D,hD,h⟩ := stationMomentBound ha
  let C := 2^12 * 12^12 * D
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro ι σ β _ _ _ H K V hV R hR q b hb hq v l hk hl hc M w Q
  let U := (l.map (fun j => Q (M j))).reverse.prod
  let col := fun t => stationMomentColumn V a (b t) (v t)
  let z := fun t u s x => stationMomentCentered l x s (stationMomentMean (stationMomentBase a q) x s)
    (fun i => stationMomentEntry a (b t i) (b u i))
  have hz (t u : σ) (s : β × Bool → Bool) (x : β × Bool → ι) :
      ‖z t u s x‖ ≤ D ∧ (t ≠ u → z t u s x = 0) ∧
        (¬ stationMomentPaired x → z t u s x = 0) := by
    have hmean : stationMomentMean (stationMomentBase a q) x s =
        stationMomentMean (stationMomentBase a (b t)) x s := by
      funext j
      simp only [stationMomentMean, stationMomentBase_two ha q (b t) (hq t)]
    dsimp only [z]
    rw [hmean]
    have h₀ := h hk l hl hc x s (b t) (b u) (fun i => (hq t i).symm.trans (hq u i))
    exact ⟨h₀.1,fun hne => h₀.2.1 (hb.ne hne),h₀.2.2⟩
  have he (t u : σ) : ⟪col t,U (col u)⟫_ℂ =
      (∑ s : β × Bool → Bool, ∑ x : β × Bool → ι,
        (∏ j, (M j (x (j,true),s (j,true)) (x (j,false),s (j,false)) : ℂ)) *
          z t u s x) * ⟪v t,v u⟫_ℂ :=
    stationMomentQuadraticEntry V hV R hR a (b t) (b u) (v t) (v u)
      (stationMomentBase a q) l hl hc M
  have hsum : ⟪w,U w⟫_ℂ = ∑ t, ⟪col t,U (col t)⟫_ℂ := by
    change ⟪∑ t, col t,U (∑ t, col t)⟫_ℂ = _
    rw [sum_inner, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [inner_sum]
    apply Finset.sum_eq_single t
    · intro u _ hne
      rw [he]
      simp [fun s x => (hz t u s x).2.1 hne.symm]
    · simp
  have hdiag (t : σ) :
      ‖⟪col t,U (col t)⟫_ℂ‖ ≤ C * (∏ j, ‖M j‖) * ‖v t‖^2 := by
    rw [he, norm_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    exact mul_le_mul_of_nonneg_right
      (stationMomentHS hk M (z t t) hD (fun s x => (hz t t s x).1)
        (fun s x => (hz t t s x).2.2)) (sq_nonneg _)
  have hn : ‖w‖^2 = ∑ t, ‖v t‖^2 := stationMomentBare_norm hV hR ha q b hb hq v
  change ‖⟪w,U w⟫_ℂ‖ ≤ _
  rw [hsum,hn,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => hdiag t))

end QG.Scalar.Measurements.Stations
