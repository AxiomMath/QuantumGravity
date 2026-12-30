import QG.Scalar.Scattering.Shifts.SoftShiftTravel
import QG.Scalar.Scattering.Shifts.SoftShiftMove
import QG.Scalar.Scattering.Shifts.SoftShiftReach
import QG.Scalar.Scattering.Products.OrderedCollisionSupport
import QG.Scalar.Scattering.Shifts.SoftShiftMiss

/-! Pure shift paths do not carry a separated hard pair into the observed
window, even after allowing creation and removal at independent times. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {B D δ : ℝ}

theorem softShiftRegion_energy {a : ℝ} {u : x.H.E}
    (hu : CollisionWaveSupported x (softShiftRegion c U a D δ) u) :
    boundedEnergy x (D*a) u := by
  apply (boundedEnergy_iff _ _).mpr
  intro n
  filter_upwards [hu n] with k hk he
  exact not_ne_iff.mp (fun h => he.not_ge (hk h).1)

theorem softShift_step (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ U η, ∀ {u : x.H.E},
      CollisionWaveSupported x (softShiftRegion c U a D η) u →
      ∀ t, CollisionWaveSupported x (softShiftRegion c U a (2*D) (η+δ))
        (delayFreeConjugate x (hardShiftGatedSkew hB hb) t u) := by
  have he : 0 < 2*D := by positivity
  filter_upwards [self_mem_nhdsWithin,softShift_travel c hB hb he hδ,
    softShift_radius c hB he hδ] with a ha ht hr U η u hu t
  exact softShift_reach hB hb (softShiftRegion_perm _ _ _ _ _)
    (softShiftRegion_perm _ _ _ _ _) (softShiftRegion_measurable _ _ _ _ _)
    (softShift_move hB hb ha U η hr ht) hu t

theorem softShift_power (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hD : 0 < D) (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ U, ∀ {u : x.H.E},
      CollisionWaveSupported x (softShiftRegion c U a D δ) u →
      ∀ t, CollisionWaveSupported x (softShiftRegion c U a (2^m*D) ((m+1)*δ))
        ((delayFreeConjugate x (hardShiftGatedSkew hB hb) t ^ m) u) := by
  induction m with
  | zero => exact Eventually.of_forall fun _ _ _ hu _ => by simpa using hu
  | succ m ih =>
    filter_upwards [ih,softShift_step x hB hb (show 0 < 2^m*D by positivity) hδ]
      with a ha hs U u hu t
    rw [pow_succ' (delayFreeConjugate _ _ _),mul_apply_eq_comp,
      pow_succ',mul_assoc,Nat.cast_succ,add_mul _ 1,one_mul]
    exact hs U _ (ha U hu t) t

/-- Uniformly in the two flight times, every Taylor coefficient through
order three vanishes between the actual separated momentum regions. -/
theorem softShift_separated (x : Realized c) (hB : 0 < B) (hb : B ≤ c.mass/2)
    (h : Hard U V) (hD : 0 < D) :
    ∃ δ > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {u v : x.H.E},
      CollisionWaveSupported x (softShiftRegion c U a D δ) u →
      CollisionWaveSupported x (softShiftRegion c V a D δ) v →
      ∀ t s : ℝ,
        let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
        ∀ i j : ℕ, i + j ≤ 3 → ⟪(J s ^ j) v, (J t ^ i) u⟫_ℂ = 0 := by
  obtain ⟨ε,hε,hdis⟩ := softShiftRegion_disjoint h
  have hδ : 0 < ε/4 := by positivity
  refine ⟨_,hδ,?_⟩
  have hle (i : ℕ) (hi : i ≤ 3) : (i+1 : ℝ) * (ε/4) ≤ ε := by
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
    nlinarith
  filter_upwards [(eventually_all_finset (Finset.range 4)).mpr
    (fun i _ => softShift_power x hB hb hD hδ i)] with a ha u v hu hv t s J i j hij
  exact collisionWaveSupported_inner_eq_zero
    (ha i (Finset.mem_range.mpr (by omega)) U hu t)
    (ha j (Finset.mem_range.mpr (by omega)) V hv s)
    (hdis _ _ _ _ _ _ (hle i (by omega)) (hle j (by omega)))

end QG.Scalar.Scattering
