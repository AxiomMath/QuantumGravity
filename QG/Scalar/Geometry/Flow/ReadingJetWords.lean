import QG.Scalar.Geometry.Flow.ReadingJetTranslation
import QG.Scalar.Geometry.Flow.WordNorm

/-! Uniform commuted estimates with exactly one weak direction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem smooth_spatialWord {n : ℕ} {y : Amp} (hy : SmoothEnergy y) (a : Fin n → Axis) :
    SmoothEnergy (spatialWord a y) :=
  fun m => (spatialWord_bound m a (hy (m + n))).1

theorem normAmp_ae_congr {y z : Amp} (h : y =ᵐ[volume] z) : normAmp y = normAmp z := by
  unfold normAmp
  rw [realFrame_pair_congr h h]

theorem spatialWord_ae_congr {n : ℕ} (a : Fin n → Axis) {y z : Amp}
    (h : y =ᵐ[volume] z) : spatialWord a y =ᵐ[volume] spatialWord a z := by
  induction n with
  | zero => exact h
  | succ n ih =>
    filter_upwards [ih (Fin.tail a)] with k hk
    funext i
    simp only [spatialWord, spatialAxis]
    rw [hk]

theorem spatialWord_add {n : ℕ} (a : Fin n → Axis) (y z : Amp) :
    spatialWord a (y + z) = spatialWord a y + spatialWord a z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k i
    simp only [spatialWord, ih, spatialAxis, Pi.add_apply, mul_add]

theorem spatialWord_sum {n : ℕ} {ι : Type*} (a : Fin n → Axis) (s : Finset ι)
    (z : ι → Amp) :
    spatialWord a (∑ i ∈ s, z i) = ∑ i ∈ s, spatialWord a (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using spatialWord_smul a 0 (0 : Amp)
  | insert i s hi ih => rw [Finset.sum_insert hi, spatialWord_add, ih, Finset.sum_insert hi]

private theorem normAmp_add_le {y z : Amp} (hy : X 0 y) (hz : X 0 z) :
    normAmp (y + z) ≤ normAmp y + normAmp z := by
  simpa only [xNorm_zero_eq_normAmp] using xNorm_add_le hy hz

private theorem normAmp_sum_le {ι : Type*} (s : Finset ι) {z : ι → Amp}
    (hz : ∀ i, X 0 (z i)) :
    normAmp (∑ i ∈ s, z i) ≤ ∑ i ∈ s, normAmp (z i) := by
  simpa only [xNorm_zero_eq_normAmp] using (coordinates_sum s hz).2.2

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The weak slot pays for at most the length of the word. The other
directions and the base carry the fixed stronger coefficient bounds. -/
theorem jet_word_weak_bound {N : ℕ} {M C : ℝ} (_hM : 0 ≤ M) (hC : 0 ≤ C) (m : ℕ) :
    ∃ K ≥ 0, ∀ {n : ℕ}, n + m ≤ N → ∀ {y : Amp}, inBall G.radius y →
      SmoothEnergy y → xNorm (m + 3) y ≤ M →
      (∀ k ≤ N, ‖iteratedFDeriv ℝ k (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C) →
      ∀ {u : Fin n → Amp}, (∀ i, SmoothEnergy (u i)) → ∀ e : Fin n,
      (∀ i, i ≠ e → xNorm (m + 2) (u i) ≤ M) → ∀ a : Fin m → Axis,
      normAmp (spatialWord a (G.jet y u)) ≤ K * xNorm m (u e) := by
  induction m with
  | zero =>
    let K := C * (max 1 M) ^ N
    refine ⟨K, mul_nonneg hC (pow_nonneg (zero_le_one.trans (le_max_left ..)) _), ?_⟩
    intro n hn y hy hys hyM hjet u hu e he a
    rw [spatialWord_zero, xNorm_zero_eq_normAmp]
    have hei (i : Fin n) (hi : i ≠ e) : ‖coordinates 2 (u i)‖ ≤ max 1 M :=
      (coordinates_norm_le_xNorm (hu i 2)).trans ((he i hi).trans (le_max_right ..))
    apply (G.jet_weak hy (fun i => hu i 2) e hei).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul (hjet n (by omega)) (pow_le_pow_right₀ (le_max_left ..) (by omega))
      (pow_nonneg (zero_le_one.trans (le_max_left ..)) _) hC
  | succ m ih =>
    obtain ⟨K, hK, hword⟩ := ih
    let L := ((N : ℝ) + 1) * K
    refine ⟨L, mul_nonneg (by positivity) hK, ?_⟩
    intro n hn y hy hys hyM hjet u hu e he a
    let d := Fin.init a
    let j := a (Fin.last m)
    have ha : a = Fin.snoc d j := (Fin.snoc_init_self a).symm
    let us : Fin (n + 1) → Amp := Fin.cons (spatialAxis j y) u
    let p := G.jet y us
    let q (i : Fin n) := G.jet y (Function.update u i (spatialAxis j (u i)))
    have hus (i : Fin (n + 1)) : SmoothEnergy (us i) := by
      cases i using Fin.cases with
      | zero => exact fun k => (spatialAxis_bound k j (hys (k + 1))).1
      | succ i => exact hu i
    have hp : SmoothEnergy p := G.jet_smoothEnergy hy hys hus
    have hu' (i k : Fin n) : SmoothEnergy (Function.update u i (spatialAxis j (u i)) k) := by
      by_cases hk : k = i
      · subst k
        rw [Function.update_self]
        exact fun l => (spatialAxis_bound l j (hu i (l + 1))).1
      · simpa only [Function.update_of_ne hk] using hu k
    have hq (i : Fin n) : SmoothEnergy (q i) := G.jet_smoothEnergy hy hys (hu' i)
    have hyM' : xNorm (m + 3) y ≤ M := ((lower_X (by omega) (hys (m + 1 + 3))).2).trans hyM
    have hpB : normAmp (spatialWord d p) ≤ K * xNorm m (u e) := by
      have hk (i : Fin (n + 1)) (hi : i ≠ e.succ) :
          xNorm (m + 2) (us i) ≤ M := by
        cases i using Fin.cases with
        | zero =>
          change xNorm (m + 2) (spatialAxis j y) ≤ M
          exact (spatialAxis_bound (m + 2) j (hys (m + 3))).2.trans hyM'
        | succ i =>
          change xNorm (m + 2) (u i) ≤ M
          exact ((lower_X (by omega) (hu i (m + 1 + 2))).2).trans
              (he i (fun e' => hi (congrArg Fin.succ e')))
      simpa only [p, us, Fin.cons_succ] using
        hword (by omega : n + 1 + m ≤ N) hy hys hyM' hjet hus e.succ hk d
    have hqB (i : Fin n) : normAmp (spatialWord d (q i)) ≤ K * xNorm (m+1) (u e) := by
      have hk (k : Fin n) (hk : k ≠ e) :
          xNorm (m + 2) (Function.update u i (spatialAxis j (u i)) k) ≤ M := by
        by_cases hki : k = i
        · subst k
          simpa only [Function.update_self] using
            ((spatialAxis_bound (m + 2) j (hu i (m + 1 + 2))).2.trans (he i hk))
        · simpa only [Function.update_of_ne hki] using
            ((lower_X (by omega) (hu k (m + 1 + 2))).2).trans (he k hk)
      refine (hword (by omega : n + m ≤ N) hy hys hyM' hjet (hu' i) e hk d).trans ?_
      apply mul_le_mul_of_nonneg_left _ hK
      by_cases hei : e = i
      · subst e
        simpa only [Function.update_self] using (spatialAxis_bound m j (hu i (m + 1))).2
      · simpa only [Function.update_of_ne hei] using (lower_X (Nat.le_succ m) (hu e (m + 1))).2
    rw [ha, spatialWord_snoc,
      normAmp_ae_congr (spatialWord_ae_congr d (G.jet_spatialAxis hy hys hu j)),
      spatialWord_add, spatialWord_sum]
    have hqX := (coordinates_sum Finset.univ (fun i => smooth_spatialWord (hq i) d 0)).1
    have hpB' := hpB.trans
      (mul_le_mul_of_nonneg_left (lower_X (Nat.le_succ m) (hu e (m+1))).2 hK)
    calc
      _ ≤ normAmp (spatialWord d p) + normAmp (∑ i, spatialWord d (q i)) :=
        normAmp_add_le (smooth_spatialWord hp d 0) hqX
      _ ≤ K * xNorm (m+1) (u e) + ∑ _i : Fin n, K * xNorm (m+1) (u e) :=
        add_le_add hpB' ((normAmp_sum_le _ (fun i => smooth_spatialWord (hq i) d 0)).trans
          (Finset.sum_le_sum fun i _ => hqB i))
      _ ≤ L * xNorm (m+1) (u e) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnR : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
        calc
          _ = ((n : ℝ) + 1) * (K * xNorm (m+1) (u e)) := by ring
          _ ≤ ((N : ℝ) + 1) * (K * xNorm (m+1) (u e)) :=
            mul_le_mul_of_nonneg_right (add_le_add_left hnR 1) (mul_nonneg hK (xNorm_nonneg _ _))
          _ = _ := by rw [mul_assoc]

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
