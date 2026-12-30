import QG.Scalar.Scattering.LateTime.Angles.LateCutControl
import QG.Scalar.Scattering.LateTime.Angles.LateCutWeight
import QG.Scalar.Scattering.Collision.Occupation.LateMarkPrice

/-! Slotwise weights are chosen from the physical rest momenta and act
on the original laboratory mark entries. This retains all leg floors
and permits a direct estimate of the difference in laboratory slots. -/

noncomputable section
open Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical ActiveBands

open private late_block_weighted_legs from QG.Scalar.Scattering.Collision.Occupation.LateBlockLegs
open private activeMarkEntry_boost from QG.Scalar.Scattering.Radial.RadialKernelRotation
open private measurable_lowerClock_markEntry from QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable

open private lateMarkRelative_bound lateMarkRelative_eq_iteratedDeriv lateMarkSlotCurve
  from QG.Scalar.Scattering.Collision.Occupation.LateMarkPrice

def lateMarkedKernel (A : CollisionData) (c : Constants) (o : Bool)
    (W : Shell 2 → Shell 3 → Fin 3 → ℝ) : KernelRS 2 3 :=
  fun p q i j => ∑ a, (W p q a : ℂ) * markEntry A c o p q i j a

theorem late_marked_floor (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ (o : Bool) (W : Shell 2 → Shell 3 → Fin 3 → ℝ),
      (∀ a, Measurable (fun z : Shell 2 × Shell 3 => W z.1 z.2 a)) →
      LateCutKernel κ (lateMarkedKernel A c o W) := by
  let κ := min (1/8 : ℝ) (min ((c.mass)⁻¹ ^ (6 : ℕ) / 2) (c.vertex^6/2))
  have hκ : κ ≤ 1/8 := min_le_left _ _
  have hκ₁ : κ ≤ (c.mass)⁻¹ ^ (6 : ℕ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₂ : κ ≤ c.vertex^6/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hp : 0 < κ := by unfold κ; positivity [vertex_pos c,planck_pos c]
  refine ⟨κ,⟨hp,hκ.trans (by norm_num)⟩,?_⟩
  intro o W hW
  have hf := late_block_weighted_legs A c hR hκ hκ₁ hκ₂ o
  constructor
  · intro p q he ht hE i j hn
    exact (hf (W p q) p q i j he ht hE hn).2
  · intro q p he ht hE j i hn
    have h : lateMarkedKernel A c o W p q i j ≠ 0 := by
      intro hz
      exact hn (by rw [lateReverse,hz,map_zero])
    have hl := (hf (W p q) p q i j he.symm (he ▸ ht) (he ▸ hE) h).1
    rwa [he]
  · intro i j
    refine Finset.measurable_sum _ (fun a _ => ?_)
    exact (Complex.continuous_ofReal.measurable.comp (hW a)).mul
      (measurable_lowerClock_markEntry A c o a i j)

private theorem late_marked_boost (A : CollisionData) (c : Constants) (o : Bool) (W : Fin 3 → ℝ)
    (L : Lorentz) (p : Shell 2) (q : Shell 3) (hp : massShell p) (hq : massShell q)
    (he : total p = total q) : KernelBoostAt (lateMarkedKernel A c o (fun _ _ => W)) L p q := by
  intro i j
  simp only [lateMarkedKernel,Finset.mul_sum,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins 3)))
    (t := (Finset.univ : Finset (Fin 3)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins 2)))
    (t := (Finset.univ : Finset (Fin 3)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := activeMarkEntry_boost A c o L p q hp hq he a i j
  dsimp only at h
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem late_marked_transport (A : CollisionData) (c : Constants) (o : Bool)
    (W : Shell 2 → Shell 3 → Fin 3 → ℝ) :
    LateRestTransport (lateMarkedKernel A c o (fun p q => W (latePhysicalRest p) (latePhysicalRest q)))
      (lateMarkedKernel A c o W) := by
  intro p q hp hq he i j
  have ht := future_total_of_massShell hp
  let L := inverseBoost (pairBoost (total p) ht)
  have h := late_marked_boost A c o (W (latePhysicalRest p) (latePhysicalRest q))
    L p q hp hq he i j
  dsimp only [L] at h
  simp only [boostSpin_conj,late_physical_map ht (rfl : total p = total p),
    late_physical_map ht he.symm] at h
  rw [← he]
  exact h

theorem late_marked_distance {p : Shell 2} {q : Shell 3}
    (hp : total p ∈ futureCone) (he : total p = total q) (o : Bool) (a : Fin 3) :
    markDistance o p q a = markDistance o (latePhysicalRest p) (latePhysicalRest q) a := by
  have h := late_mark_distance_boost (inverseBoost (pairBoost (total p) hp)) o p q hp a
  rw [late_physical_map hp rfl,late_physical_map hp he.symm] at h
  exact h.symm

theorem late_marked_entry_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (o : Bool)
      (p : Shell 2) (q : Shell 3), total p ∈ futureCone → total p = total q →
      invariantMass (total p) ∈ Icc δ 1 → ∀ i j a, ‖markEntry A c o p q i j a‖ ≤ C/δ^b := by
  choose C hC b h using fun o => lateMarkRelative_bound A c o 0 hA hR
  refine ⟨b false+b true,C false+C true,add_nonneg (hC _) (hC _),?_⟩
  intro δ hδ o p q hp he hm i j a
  have hb := h o δ hδ.1 p q a i j hp he hm
  rw [lateMarkRelative_eq_iteratedDeriv A c o p q a i j 0 hp,iteratedDeriv_zero] at hb
  simp only [lateMarkSlotCurve,Real.exp_zero,one_smul] at hb
  exact hb.trans (late_lab_enlarge hδ (hC _) (by cases o <;> linarith [hC true,hC false])
    (by cases o <;> omega))

end QG.Scalar.Scattering
