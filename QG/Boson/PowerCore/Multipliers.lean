import QG.Boson.AnnularTests
import QG.Boson.Coherent

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Boson
open ScalarModel

/-- Commuting labels with amplitudes supported in a momentum ball. -/
def BoundedLabel (h : ℝ) (z : Label) : Prop :=
  commutingShift z = 0 ∧ ∃ R : ℝ, ∀ k, R < ‖k‖ → amplitude h z k = 0

namespace BoundedLabel

theorem smul {h : ℝ} {z : Label} (hz : BoundedLabel h z) (t : ℝ) :
    BoundedLabel h (t • z) := by
  obtain ⟨hs, R, hR⟩ := hz
  refine ⟨?_, R, fun k hk => ?_⟩
  · have he : commutingShift (t • z) = t • commutingShift z := by
      funext k a
      by_cases ha : a = sc <;>
        simp [commutingShift, ha, Labels.fourierSlice_smul, Complex.real_smul, mul_left_comm]
    rw [he, hs, smul_zero]
  · rw [amplitude_smul_label, Pi.smul_apply, hR k hk, smul_zero]

end BoundedLabel

namespace PowerCore

def mulSector {n : ℕ} (r : Shell n → ℂ) (v : Sector n) : Sector n :=
  fun k => r k • v k

def box (n : ℕ) (R : ℝ) : Set (Shell n) := {k | ∀ j, ‖k j‖ ≤ R}

private theorem box_perm {n : ℕ} {R : ℝ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ box n R ↔ k ∈ box n R := by
  change (∀ j, ‖k (σ j)‖ ≤ R) ↔ ∀ j, ‖k j‖ ≤ R
  exact ⟨fun h j => by simpa only [Equiv.apply_symm_apply] using h (σ.symm j),
    fun h j => h (σ j)⟩

private theorem measurable_box (n : ℕ) (R : ℝ) : MeasurableSet (box n R) := by
  rw [show box n R = Set.univ.pi (fun _ => Metric.closedBall 0 R) by
    ext k
    simp [box, Metric.mem_closedBall, dist_zero_right]]
  exact MeasurableSet.univ_pi fun _ => measurableSet_closedBall

theorem add_valid {n : ℕ} {v w : Sector n} (hv : SymmetricSector v) (hw : SymmetricSector w) :
    SymmetricSector (v + w) := by
  refine ⟨fun i => (hv.1 i).add (hw.1 i), fun σ => ?_, ?_⟩
  · filter_upwards [hv.2.1 σ, hw.2.1 σ] with k hkv hkw i
    simp only [Pi.add_apply, hkv i, hkw i]
  · filter_upwards [hv.2.2, hw.2.2] with k hkv hkw i j
    exact screen_add (hkv i j) (hkw i j)

theorem box_valid {n : ℕ} (R : ℝ) {v : Sector n} (hv : SymmetricSector v) :
    SymmetricSector ((box n R).indicator v) := by
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · have he : (fun k => (box n R).indicator v k i) =
        (box n R).indicator (fun k => v k i) := by
      funext k
      by_cases hk : k ∈ box n R <;> simp [hk]
    rw [he]
    exact (hv.1 i).indicator (measurable_box n R).nullMeasurableSet
  · filter_upwards [hv.2.1 σ] with k hk i
    by_cases h : k ∈ box n R <;> simp [box_perm, h, hk i]
  · filter_upwards [hv.2.2] with k hk i j
    by_cases h : k ∈ box n R
    · simpa only [Set.indicator_of_mem h] using hk i j
    · simp [h, Screen]

theorem exponential_outside_box {n : ℕ} {R : ℝ} {f : Amp}
    (hf : ∀ k, R < ‖k‖ → f k = 0) {k : Shell n} (hk : k ∉ box n R) :
    exponentialSector f n k = 0 := by
  change ¬ ∀ j, ‖k j‖ ≤ R at hk
  obtain ⟨j, hj⟩ := not_forall.mp hk
  funext i
  have hprod : (∏ l, f (k l) (i l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (congrFun (hf (k j) (lt_of_not_ge hj)) (i j))
  simp [exponentialSector, hprod]

theorem mulSector_valid {n : ℕ} {r : Shell n → ℂ} {v : Sector n} (hv : SymmetricSector v)
    (hm : Measurable r) (hp : ∀ σ : Equiv.Perm (Fin n), ∀ k, r (k ∘ σ) = r k)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, C < ‖r k‖ → v k = 0) :
    SymmetricSector (mulSector r v) := by
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · refine ((hv.1 i).const_mul (C : ℂ)).mono
      (hm.aestronglyMeasurable.mul (hv.1 i).aestronglyMeasurable) ?_
    refine ae_of_all _ fun k => ?_
    change ‖r k * v k i‖ ≤ ‖(C : ℂ) * v k i‖
    by_cases hk : C < ‖r k‖
    · simp [hb k hk]
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (not_lt.mp hk) (norm_nonneg _)
  · filter_upwards [hv.2.1 σ] with k hk i
    simp only [mulSector, Pi.smul_apply, hp σ k, hk i]
  · filter_upwards [hv.2.2] with k hk i j
    exact screen_smul (r k) (hk i j)

theorem weighted_box_valid {n : ℕ} {r : Shell n → ℂ} {v w : Sector n}
    (hv : SymmetricSector v) (hw : SymmetricSector w) (R : ℝ)
    (hm : Measurable r) (hp : ∀ σ : Equiv.Perm (Fin n), ∀ k, r (k ∘ σ) = r k)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k ∈ box n R, ‖r k‖ ≤ C) :
    SymmetricSector ((box n R).indicator (v + mulSector (fun k => conj (r k)) w)) := by
  have he : (box n R).indicator (v + mulSector (fun k => conj (r k)) w) =
      (box n R).indicator v + mulSector (fun k => conj (r k)) ((box n R).indicator w) := by
    funext k
    by_cases hk : k ∈ box n R <;> simp [hk, mulSector]
  rw [he]
  refine add_valid (box_valid R hv) (mulSector_valid (box_valid R hw)
    (Complex.continuous_conj.measurable.comp hm) (fun σ k => congrArg conj (hp σ k)) hC ?_)
  intro k hk
  have hout : k ∉ box n R := fun inside =>
    (not_le_of_gt hk) (by simpa only [Complex.norm_conj] using hb k inside)
  exact Set.indicator_of_notMem hout _

private theorem sector_self_re {n : ℕ} (u : Sector n) :
    (sectorInner u u).re = ∫ k, ∑ i, ‖u k i‖ ^ 2 := by
  simp only [sectorInner, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re]

private theorem mulSector_self_le {n : ℕ} {r : Shell n → ℂ} {u : Sector n}
    (hu : SymmetricSector u) (hr : SymmetricSector (mulSector r u)) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ k, C < ‖r k‖ → u k = 0) :
    (sectorInner (mulSector r u) (mulSector r u)).re ≤ C ^ 2 * (sectorInner u u).re := by
  rw [sector_self_re, sector_self_re, ← integral_const_mul]
  apply integral_mono
  · exact integrable_finsetSum _ fun i _ => (hr.1 i).integrable_norm_pow (by decide)
  · exact (integrable_finsetSum _ fun i _ => (hu.1 i).integrable_norm_pow (by decide)).const_mul _
  · intro k
    change (∑ i, ‖mulSector r u k i‖ ^ 2) ≤ C ^ 2 * ∑ i, ‖u k i‖ ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ‖r k * u k i‖ ^ 2 ≤ C ^ 2 * ‖u k i‖ ^ 2
    by_cases hk : C < ‖r k‖
    · simp [hb k hk]
    · rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hC).2 (not_lt.mp hk)) (sq_nonneg _)

theorem expVec_graph {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (A : PartialOp H) (r : ∀ n, Shell n → ℂ) (hm : ∀ n, Measurable (r n))
    (hp : ∀ n (σ : Equiv.Perm (Fin n)) k, r n (k ∘ σ) = r n k)
    (hb : ∀ R : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n),
      (∀ j, ‖k j‖ ≤ R) → ‖r n k‖ ≤ C ^ (n + 1))
    (hg : ∀ v w, Graph A v w ↔ ∀ n, ∀ᵐ k ∂volume, S.wave n w k = r n k • S.wave n v k)
    {z : Label} (hz : BoundedLabel h z) :
    ∃ w, Graph A (S.expVec (amplitude h z)) w := by
  obtain ⟨_, R, hR⟩ := hz
  obtain ⟨C, hC, hCR⟩ := hb R
  let f := amplitude h z
  have hf := amplitude_valid hh z
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let u n := exponentialSector f n
  let g n := mulSector (r n) (u n)
  have hbound (n : ℕ) (k : Shell n) (hk : C ^ (n + 1) < ‖r n k‖) : u n k = 0 :=
    exponential_outside_box hR (fun h => (not_le_of_gt hk) (hCR n k h))
  have hvalid (n : ℕ) : SymmetricSector (g n) :=
    mulSector_valid (exponential_valid hf n) (hm n) (hp n) (pow_nonneg hC0 _) (hbound n)
  have hsum : Summable (fun n => (sectorInner (g n) (g n)).re) := by
    have hmajor := (Real.summable_pow_div_factorial (C ^ 2 * (pairAmp f f).re)).mul_left (C ^ 2)
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmajor
    · rw [sector_self_re]
      exact integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hpair : pairAmp f f = ((∫ k, ∑ i, ‖f k i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
          integral_complex_ofReal]
      have hdiag : (sectorInner (u n) (u n)).re = (pairAmp f f).re ^ n / n.factorial := by
        simp only [u, exponential_inner, hpair, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
          ← Complex.ofReal_div, Complex.ofReal_re]
      have hc : (C ^ (n + 1)) ^ 2 = C ^ 2 * (C ^ 2) ^ n := by
        rw [pow_succ' C n, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      calc
        _ ≤ (C ^ (n + 1)) ^ 2 * (sectorInner (u n) (u n)).re :=
          mulSector_self_le (exponential_valid hf n) (hvalid n) (pow_nonneg hC0 _) (hbound n)
        _ = _ := by
          rw [hc, hdiag, mul_pow]
          ring
  obtain ⟨w, hw⟩ := S.full g hvalid hsum
  refine ⟨w, (hg _ _).2 fun n => ?_⟩
  filter_upwards [hw n, S.exponential hf n] with k hwk hek
  exact hwk.trans (congrArg (r n k • ·) hek.symm)

theorem transfer_mulSector {n : ℕ} {r : Shell n → ℂ} {u v w : Sector n}
    (hu : SymmetricSector u) (hv : SymmetricSector v) (hw : SymmetricSector w)
    (hr : ∀ i, MemLp (fun k => mulSector r u k i) 2 volume) :
    sectorInner u v + sectorInner (mulSector r u) w =
      sectorInner u (v + mulSector (fun k => conj (r k)) w) := by
  unfold sectorInner
  rw [← integral_add (sector_integrable hu.1 hv.1) (sector_integrable hr hw.1)]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [mulSector, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, mul_add,
    Finset.sum_add_distrib, mul_assoc, mul_left_comm (conj (r k))]

end PowerCore
end QG.Boson
