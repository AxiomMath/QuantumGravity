import QG.Scalar.Scattering.LateTime.Waves.LateManyWave
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellFourier

/-! The shift row in Cartesian momenta at fixed spatial total. Bounds
are required only on the conservation plane, in either orientation. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {m l n : ℕ} {E B D L : ℝ}

structure LateSpatialBound (K : Shell l → Shell m → ℂ) (B : ℝ) : Prop where
  size : ∀ q p, (∑ i, p i) = ∑ i, q i → ‖K q p‖ ≤ B
  lip : ∀ q p q' p', (∑ i, p i) = ∑ i, q i → (∑ i, p' i) = ∑ i, q' i →
    ‖K q p - K q' p'‖ ≤ B * max ‖q-q'‖ ‖p-p'‖
  energy : ∀ q p, (∑ i, p i) = ∑ i, q i → K q p ≠ 0 → (∑ i, ‖q i‖) ≤ 2 * ∑ i, ‖p i‖

def lateSpatialPoint (q : Shell l) (y : Shell m) : Shell (m+1) :=
  trialWaveVectorChart m (∑ j, q j, y)

def lateSpatialInput (k : Shell n × Shell l) (y : Shell m) : Shell (m+1+n) :=
  Fin.append (lateSpatialPoint k.2 y) k.1

def lateSpatialProduct (K : Shell l → Shell (m+1) → ℂ) (f : Shell (m+1+n) → ℂ)
    (k : Shell n × Shell l) (y : Shell m) : ℂ :=
  K k.2 (lateSpatialPoint k.2 y) * f (lateSpatialInput k y)

def lateSpatialRow (K : Shell l → Shell (m+1) → ℂ) (f : Shell (m+1+n) → ℂ)
    (k : Shell n × Shell l) : ℂ :=
  ∫ y, lateSpatialProduct K f k y

theorem lateSpatialPoint_sum (q : Shell l) (y : Shell m) :
    (∑ i, lateSpatialPoint q y i) = ∑ j, q j := trialWaveVectorChart_sum _ _ _

private theorem late_spatial_leg_sum (k : Shell m) (h : (freeTotal c.hbar k).1 ≤ E) (he : E ≤ c.hbar) :
    (∑ i, ‖k i‖) ≤ 1 := by
  rw [freeTotal_time,← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left ((h.trans he).trans_eq (mul_one _).symm) c.quantum

private theorem late_spatial_norm (k : Shell m) (h : (∑ i, ‖k i‖) ≤ 1) : ‖k‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ i)).trans h

theorem late_spatial_support {K : Shell l → Shell (m+1) → ℂ} (hK : LateSpatialBound K B)
    {f : Sector (m+1+n)} (hf : LateManyProfile c E D L f) (he : 2*E ≤ c.hbar)
    (i : Spins (m+1+n)) (k : Shell n × Shell l) (y : Shell m)
    (h : lateSpatialProduct K (fun p => f p i) k y ≠ 0) :
    ‖y‖ ≤ 1 ∧ (∑ j, ‖lateSpatialInput k y j‖) ≤ 1 ∧
      ‖Fin.append k.2 k.1‖ ≤ 1 ∧ (freeTotal c.hbar (Fin.append k.2 k.1)).1 ≤ 2*E := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  have hp := (hf.support _ i h₂).2
  have hi := late_spatial_leg_sum _ hp (by linarith [c.quantum])
  have hy : ‖y‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    have hle := (norm_le_pi_norm (lateSpatialInput k y) (j.castSucc.castAdd n)).trans
      (late_spatial_norm _ hi)
    simpa only [lateSpatialInput,Fin.append_left,lateSpatialPoint,trialWaveVectorChart,
      MeasurableEquiv.coe_mk,Equiv.coe_fn_mk,Fin.snoc_castSucc] using hle
  have hchange := hK.energy k.2 _ (lateSpatialPoint_sum _ y) h₁
  have hq : (freeTotal c.hbar (Fin.append k.2 k.1)).1 ≤ 2*E := by
    simp only [freeTotal_time,← Finset.mul_sum,lateSpatialInput,Fin.sum_univ_add,Fin.append_left,
      Fin.append_right] at hp hchange ⊢
    have hnn : 0 ≤ c.hbar * ∑ j, ‖k.1 j‖ :=
      mul_nonneg c.quantum.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith only [hp,hnn,mul_le_mul_of_nonneg_left hchange c.quantum.le]
  exact ⟨hy,hi,late_spatial_norm _ (late_spatial_leg_sum _ hq he),hq⟩

theorem late_spatial_input_lip (m l n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (k k' : Shell n × Shell l) (y y' : Shell m),
      let d := C * max ‖k-k'‖ ‖y-y'‖
      max ‖k.2-k'.2‖ ‖lateSpatialPoint k.2 y-lateSpatialPoint k'.2 y'‖ ≤ d ∧
        ‖lateSpatialInput k y-lateSpatialInput k' y'‖ ≤ d := by
  let V := (Shell n × Shell l) × Shell m
  let A : V →L[ℝ] Shell m := .snd ℝ _ _
  let Q : V →L[ℝ] Shell l := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let R : V →L[ℝ] Space3 := (∑ i, (ContinuousLinearMap.proj i).comp Q) -
    (∑ i, (ContinuousLinearMap.proj i).comp A)
  let C := max 1 ‖R‖
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro k k' y y' d
  have hd : max ‖k-k'‖ ‖y-y'‖ ≤ d := le_mul_of_one_le_left (by positivity) hC
  have hk := (le_max_left _ _).trans hd
  have hy := (le_max_right _ _).trans hd
  have hv : ‖k.2-k'.2‖ ≤ d := (le_max_right ‖k.1-k'.1‖ _).trans hk
  have hw : ‖k.1-k'.1‖ ≤ d := (le_max_left _ ‖k.2-k'.2‖).trans hk
  have hp : ‖lateSpatialPoint k.2 y-lateSpatialPoint k'.2 y'‖ ≤ d := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hy)).mpr fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have he (a : Shell n × Shell l) (b : Shell m) :
          lateSpatialPoint a.2 b (Fin.last m) = R (a,b) := by
        simp only [lateSpatialPoint,trialWaveVectorChart,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk,
          Fin.snoc_last,R,sub_apply,sum_apply]
        rfl
      rw [Pi.sub_apply,he,he,← map_sub]
      exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · simpa only [Pi.sub_apply,lateSpatialPoint,trialWaveVectorChart,MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk,Fin.snoc_castSucc] using (norm_le_pi_norm (y-y') j).trans hy
  refine ⟨max_le hv hp,(pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hy)).mpr fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Pi.sub_apply,lateSpatialInput,Fin.append_left] using
      (norm_le_pi_norm (lateSpatialPoint k.2 y-lateSpatialPoint k'.2 y') j).trans hp
  · simpa only [Pi.sub_apply,lateSpatialInput,Fin.append_right] using
      (norm_le_pi_norm (k.1-k'.1) j).trans hw

end QG.Scalar.Scattering
