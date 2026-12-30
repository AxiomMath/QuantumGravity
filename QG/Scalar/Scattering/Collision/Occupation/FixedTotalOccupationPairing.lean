import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialForm

/-! The fixed-total Wick forms respect equivalence classes of screened Bose
occupation waves. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

theorem fixedTotalSpectatorMeasure_fst_quasi (a b n : ℕ) (P : Four) :
    QuasiMeasurePreserving (Prod.fst : SpectatorShells a b n → Shell (2+(a+n)))
      (fixedTotalSpectatorMeasure a b n P) (occupationFibreMeasure (a+n) P) := by
  refine ⟨measurable_fst, Measure.AbsolutelyContinuous.mk fun B hB hnull => ?_⟩
  let J (p : Shell (2+a)) := occupationFibreMeasure b (total p) univ
  have ht : Measurable (total (n := 2+a)) := by unfold total nullVec; fun_prop
  have hJ : Measurable J := (Measure.measurable_coe MeasurableSet.univ).comp
    ((measurable_occupationFibreMeasure b).comp ht)
  have hrow (Q : Four) (_ : Q.1 ≤ P.1) : ∀ᵐ p ∂occupationFibreMeasure a Q,
      (∫⁻ _ : Shell (2+b), (1 : ℝ≥0∞) ∂occupationFibreMeasure b Q) ≤ J p := by
    filter_upwards [ae_occupationFibreMeasure_total a Q] with p hp
    simp [J, hp]
  let F : Shell (2+(a+n)) → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  have hW : Measurable (fun p => J (spectatorActiveShell a n p) * F p) :=
    (hJ.comp (measurable_spectatorActiveShell a n)).mul hF
  have he : occupationFibreIntegral (a+n) P (fun p => J (spectatorActiveShell a n p) * F p) = 0 := by
    rw [← lintegral_occupationFibreMeasure (a+n) P hW]
    refine (lintegral_eq_zero_iff hW).mpr ?_
    have hB' : ∀ᵐ p ∂occupationFibreMeasure (a+n) P, p ∉ B := by
      rw [ae_iff]
      simpa using hnull
    exact hB'.mono fun p hp => by simp [F, hp]
  have hle := fixedTotalSpectatorIntegral_incoming_le a b n (P := P) le_rfl
    (K := fun _ => 1) measurable_const hJ hrow hF
  simp only [one_mul, he, nonpos_iff_eq_zero] at hle
  calc
    _ = ∫⁻ p, F p ∂(fixedTotalSpectatorMeasure a b n P).map Prod.fst := (lintegral_indicator_one hB).symm
    _ = ∫⁻ z, F z.1 ∂fixedTotalSpectatorMeasure a b n P := lintegral_map hF measurable_fst
    _ = _ := (lintegral_fixedTotalSpectatorMeasure a b n P (hF.comp measurable_fst)).trans hle

theorem fixedTotalSpectatorMeasure_snd_quasi (a b n : ℕ) (P : Four) :
    QuasiMeasurePreserving (Prod.snd : SpectatorShells a b n → Shell (2+(b+n)))
      (fixedTotalSpectatorMeasure a b n P) (occupationFibreMeasure (b+n) P) := by
  have hs : MeasurePreserving (Prod.swap : SpectatorShells a b n → SpectatorShells b a n)
      (fixedTotalSpectatorMeasure a b n P) (fixedTotalSpectatorMeasure b a n P) :=
    ⟨measurable_swap, fixedTotalSpectatorMeasure_swap b a n P⟩
  exact (fixedTotalSpectatorMeasure_fst_quasi b a n P).comp hs.quasiMeasurePreserving

theorem fixedTotalEntry_congr_ae (M : BlockLaw) (a b n : ℕ) (P : Four)
    {u v u' v' : ∀ m, Sector (2+m)}
    (hu : u (a+n) =ᵐ[occupationFibreMeasure (a+n) P] u' (a+n))
    (hv : v (b+n) =ᵐ[occupationFibreMeasure (b+n) P] v' (b+n)) (i j) :
    fixedTotalEntry M a b n u v i j =ᵐ[fixedTotalSpectatorMeasure a b n P]
      fixedTotalEntry M a b n u' v' i j := by
  filter_upwards [(fixedTotalSpectatorMeasure_fst_quasi a b n P).ae hu,
    (fixedTotalSpectatorMeasure_snd_quasi a b n P).ae hv] with z huz hvz
  simp only [fixedTotalEntry, huz, hvz]

theorem fixedTotalLifted_congr_ae (M : BlockLaw) (a b n : ℕ) (P : Four)
    {u v u' v' : ∀ m, Sector (2+m)}
    (hu : u (a+n) =ᵐ[occupationFibreMeasure (a+n) P] u' (a+n))
    (hv : v (b+n) =ᵐ[occupationFibreMeasure (b+n) P] v' (b+n)) :
    fixedTotalLifted M P a b n u v = fixedTotalLifted M P a b n u' v' := by
  simp_rw [fixedTotalLifted, fun i j => integral_congr_ae (fixedTotalEntry_congr_ae M a b n P hu hv i j)]

private theorem fixedTotalLifted_eq_zero_of_incoming (M : BlockLaw) (a b n : ℕ) (P : Four)
    (u v : ∀ m, Sector (2+m)) (hu : u (a+n) =ᵐ[occupationFibreMeasure (a+n) P] 0) :
    fixedTotalLifted M P a b n u v = 0 := by
  rw [fixedTotalLifted_congr_ae M a b n P (u' := fun _ => 0) hu (EventuallyEq.rfl)]
  simp [fixedTotalLifted, fixedTotalEntry]

private theorem fixedTotalLifted_eq_zero_of_outgoing (M : BlockLaw) (a b n : ℕ) (P : Four)
    (u v : ∀ m, Sector (2+m)) (hv : v (b+n) =ᵐ[occupationFibreMeasure (b+n) P] 0) :
    fixedTotalLifted M P a b n u v = 0 := by
  rw [fixedTotalLifted_congr_ae M a b n P (v' := fun _ => 0) (EventuallyEq.rfl) hv]
  simp [fixedTotalLifted, fixedTotalEntry]

/-- The finite-count Wick pairing stabilizes once its cutoff contains the
supports of the two occupation waves. -/
theorem fixedTotalLiftElement_eq_of_ae_support (M : BlockLaw) (P : Four) {N L : ℕ} (hNL : N ≤ L)
    (u v : ∀ m, Sector (2+m))
    (hu : ∀ m > N, u m =ᵐ[occupationFibreMeasure m P] 0)
    (hv : ∀ m > N, v m =ᵐ[occupationFibreMeasure m P] 0) :
    fixedTotalLiftElement M P N u v = fixedTotalLiftElement M P L u v := by
  unfold fixedTotalLiftElement
  have hsub (n : ℕ) : Finset.range (N-n+1) ⊆ Finset.range (L-n+1) := by
    rw [Finset.range_subset_range]
    omega
  calc
    _ = ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (L-n+1), ∑ b ∈ Finset.range (L-n+1),
        fixedTotalLifted M P a b n u v := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      calc
        _ = ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (L-n+1), fixedTotalLifted M P a b n u v := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_subset (hsub n)
          intro b _ hb
          exact fixedTotalLifted_eq_zero_of_outgoing M a b n P u v (hv (b+n) (by
            rw [Finset.mem_range, not_lt] at hb
            omega))
        _ = _ := by
          apply Finset.sum_subset (hsub n)
          intro a _ ha
          have ha' : N < a+n := by rw [Finset.mem_range, not_lt] at ha; omega
          exact Finset.sum_eq_zero fun b _ => fixedTotalLifted_eq_zero_of_incoming M a b n P u v (hu _ ha')
    _ = _ := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hNL))
      intro n _ hn
      have hn' : N < n := by rw [Finset.mem_range, not_lt] at hn; omega
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        fixedTotalLifted_eq_zero_of_incoming M a b n P u v (hu _ (by omega))

theorem fixedTotalLiftElement_finiteOccupations_stable {P : Four} {hP : P ∈ futureCone}
    (M : BlockLaw) (u v : FixedTotalOccupationSum P hP) {N L : ℕ} (hNL : N ≤ L)
    (hu : ∀ m > N, u m = 0) (hv : ∀ m > N, v m = 0) :
    fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) =
      fixedTotalLiftElement M P L (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) := by
  have hz (w : FixedTotalOccupationSum P hP) (h : ∀ m > N, w m = 0) (m : ℕ) (hm : N < m) :
      fixedTotalOccupationSumWave w m =ᵐ[occupationFibreMeasure m P] 0 := by
    refine (fixedTotalOccupationWave_ae (show fixedTotalOccupation m P hP from w m)).trans ?_
    have hz' : (show fixedTotalOccupation m P hP from w m) = 0 := h m hm
    rw [hz']
    exact (Lp.coeFn_zero (FixedTotalSpin m) 2 (occupationFibreMeasure m P)).mono fun q hq =>
      congrArg WithLp.ofLp hq
  exact fixedTotalLiftElement_eq_of_ae_support M P hNL _ _ (hz u hu) (hz v hv)

end QG.Scalar.Scattering
