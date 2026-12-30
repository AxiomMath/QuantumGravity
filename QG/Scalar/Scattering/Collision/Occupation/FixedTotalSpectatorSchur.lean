import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

/-! Absolute active row bounds lift to all spectator occupations at the
same conserved total before applying the finite removal sum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

/-- Discard the last `n` slots, which are unchanged by the active kernel. -/
def spectatorActiveShell (a : ℕ) : (n : ℕ) → Shell (2+(a+n)) → Shell (2+a)
  | 0, q => q
  | n+1, q => spectatorActiveShell a n (Fin.init q)

theorem measurable_spectatorActiveShell (a n : ℕ) : Measurable (spectatorActiveShell a n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have h : Measurable (fun q : Shell (2+(a+n)+1) => Fin.init q) := by
      rw [measurable_pi_iff]
      exact fun i => measurable_pi_apply i.castSucc
    exact ih.comp h

@[simp] theorem spectatorActiveShell_snoc (a n : ℕ) (q : Shell (2+(a+n))) (k : Space3) :
    spectatorActiveShell a (n+1) (Fin.snoc q k) = spectatorActiveShell a n q := by
  rw [spectatorActiveShell, Fin.init_snoc]

theorem fixedTotalSpectatorIntegral_swap (a b n : ℕ) (P : Four)
    {F : SpectatorShells a b n → ℝ≥0∞} (hF : Measurable F) :
    fixedTotalSpectatorIntegral b a n P (fun z => F z.swap) =
      fixedTotalSpectatorIntegral a b n P F := by
  induction n generalizing P with
  | zero =>
    let : IsFiniteMeasure (occupationFibreMeasure a P) := occupationFibreMeasure_finite a P
    let : IsFiniteMeasure (occupationFibreMeasure b P) := occupationFibreMeasure_finite b P
    exact (lintegral_lintegral_swap (f := fun u v => F (u,v)) hF.aemeasurable).symm
  | succ n ih =>
    rw [fixedTotalSpectatorIntegral, fixedTotalSpectatorIntegral]
    refine lintegral_congr fun k => ?_
    have hG : Measurable (fun z => F (snocSharedSpectator a b n z k)) :=
      hF.comp ((measurable_snocSharedSpectator a b n).comp (measurable_id.prodMk measurable_const))
    exact ih (P - nullVec k) hG

/-- Exchanging the shells also exchanges the active arities. The spectator
measure itself is unchanged, including for number-changing blocks. -/
theorem fixedTotalSpectatorMeasure_swap (a b n : ℕ) (P : Four) :
    (fixedTotalSpectatorMeasure b a n P).map Prod.swap = fixedTotalSpectatorMeasure a b n P := by
  ext B hB
  let F : SpectatorShells a b n → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  change (∫⁻ z, F z ∂(fixedTotalSpectatorMeasure b a n P).map Prod.swap) =
    ∫⁻ z, F z ∂fixedTotalSpectatorMeasure a b n P
  rw [lintegral_map hF measurable_swap]
  have hswapF : Measurable (fun z : SpectatorShells b a n => F z.swap) :=
    hF.comp measurable_swap
  rw [lintegral_fixedTotalSpectatorMeasure b a n P hswapF,
    lintegral_fixedTotalSpectatorMeasure a b n P hF]
  exact fixedTotalSpectatorIntegral_swap a b n P hF

/-- Removing the shared spectator legs from both sides leaves the same
active four-total. This is the conservation condition in block adjointness. -/
theorem ae_fixedTotalSpectatorMeasure_active_total (a b n : ℕ) (P : Four) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure a b n P,
      total (spectatorActiveShell a n z.1) = total (spectatorActiveShell b n z.2) := by
  let B (n : ℕ) : Set (SpectatorShells a b n) :=
    {z | total (spectatorActiveShell a n z.1) = total (spectatorActiveShell b n z.2)}
  have ht (m : ℕ) : Measurable (total (n := m)) := by unfold total nullVec; fun_prop
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_eq_fun
    ((ht _).comp ((measurable_spectatorActiveShell a n).comp measurable_fst))
    ((ht _).comp ((measurable_spectatorActiveShell b n).comp measurable_snd))
  have hzero (n : ℕ) (P : Four) :
      fixedTotalSpectatorIntegral a b n P ((B n)ᶜ.indicator 1) = 0 := by
    induction n generalizing P with
    | zero =>
      rw [fixedTotalSpectatorIntegral, ← lintegral_zero (μ := occupationFibreMeasure a P)]
      apply lintegral_congr_ae
      filter_upwards [ae_occupationFibreMeasure_total a P] with u hu
      rw [← lintegral_zero (μ := occupationFibreMeasure b P)]
      apply lintegral_congr_ae
      filter_upwards [ae_occupationFibreMeasure_total b P] with v hv
      exact indicator_of_notMem (show ((u,v) : SpectatorShells a b 0) ∉ (B 0)ᶜ from
        fun h => h (hu.trans hv.symm)) _
    | succ n ih =>
      have he (k : Space3) (z : SpectatorShells a b n) :
          ((B (n+1))ᶜ.indicator (1 : SpectatorShells a b (n+1) → ℝ≥0∞))
              (snocSharedSpectator a b n z k) = (B n)ᶜ.indicator 1 z := by
        have hiff : snocSharedSpectator a b n z k ∈ B (n+1) ↔ z ∈ B n := by
          simp only [B, mem_ofPred_eq, snocSharedSpectator, spectatorActiveShell_snoc]
        simp only [indicator, Pi.one_apply, mem_compl_iff, hiff]
      simp only [fixedTotalSpectatorIntegral, he, ih, lintegral_zero]
  rw [ae_iff]
  change fixedTotalSpectatorMeasure a b n P (B n)ᶜ = 0
  rw [← lintegral_indicator_one (hB n).compl,
    lintegral_fixedTotalSpectatorMeasure a b n P (measurable_one.indicator (hB n).compl), hzero]

/-- Carry the active row multiplier through the exact fixed-total measure,
with the same constant for every spectator occupation. -/
theorem fixedTotalSpectatorIntegral_incoming_le (a b n : ℕ) {E : ℝ} {P : Four} (hP : P.1 ≤ E)
    {K : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hK : Measurable K)
    {L : Shell (2+a) → ℝ≥0∞} (hL : Measurable L)
    (hrow : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ u ∂occupationFibreMeasure a Q,
      (∫⁻ v, K (u,v) ∂occupationFibreMeasure b Q) ≤ L u)
    {F : Shell (2+(a+n)) → ℝ≥0∞} (hF : Measurable F) :
    fixedTotalSpectatorIntegral a b n P (fun z =>
      K (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) * F z.1) ≤
      occupationFibreIntegral (a+n) P (fun u => L (spectatorActiveShell a n u) * F u) := by
  induction n generalizing P with
  | zero =>
    change (∫⁻ u, ∫⁻ v, K (u,v) * F u ∂occupationFibreMeasure b P
        ∂occupationFibreMeasure a P) ≤ occupationFibreIntegral a P (fun u => L u * F u)
    have he : (∫⁻ u, L u * F u ∂occupationFibreMeasure a P) =
        occupationFibreIntegral a P (fun u => L u * F u) :=
      lintegral_occupationFibreMeasure a P (hL.mul hF)
    rw [← he]
    apply lintegral_mono_ae
    filter_upwards [hrow P hP] with u hu
    have hKu : Measurable (fun v => K (u,v)) := hK.comp (measurable_prodMk_left (x := u))
    rw [lintegral_mul_const'' _ hKu.aemeasurable]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  | succ n ih =>
    rw [fixedTotalSpectatorIntegral]
    change (∫⁻ k, fixedTotalSpectatorIntegral a b n (P - nullVec k) (fun z =>
      K (spectatorActiveShell a (n+1) (Fin.snoc z.1 k),
        spectatorActiveShell b (n+1) (Fin.snoc z.2 k)) * F (Fin.snoc z.1 k)) ∂occupationLegMeasure) ≤
      occupationFibreIntegral (a+n+1) P (fun u => L (spectatorActiveShell a (n+1) u) * F u)
    rw [occupationFibreIntegral]
    apply lintegral_mono
    intro k
    simp only [spectatorActiveShell_snoc]
    have hk : (P - nullVec k).1 ≤ E := (sub_le_self _ (norm_nonneg k)).trans hP
    have hFk : Measurable (fun u : Shell (2+(a+n)) => F (Fin.snoc u k)) :=
      hF.comp ((measurable_shell_snoc _).comp (measurable_id.prodMk measurable_const))
    exact ih hk hFk

/-- The outgoing version uses the same invariant measure with its two
active configurations interchanged. -/
theorem fixedTotalSpectatorIntegral_outgoing_le (a b n : ℕ) {E : ℝ} {P : Four} (hP : P.1 ≤ E)
    {K : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hK : Measurable K)
    {L : Shell (2+b) → ℝ≥0∞} (hL : Measurable L)
    (hrow : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ v ∂occupationFibreMeasure b Q,
      (∫⁻ u, K (u,v) ∂occupationFibreMeasure a Q) ≤ L v)
    {F : Shell (2+(b+n)) → ℝ≥0∞} (hF : Measurable F) :
    fixedTotalSpectatorIntegral a b n P (fun z =>
      K (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) * F z.2) ≤
      occupationFibreIntegral (b+n) P (fun v => L (spectatorActiveShell b n v) * F v) := by
  have hm : Measurable (fun z : SpectatorShells a b n =>
      K (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) * F z.2) :=
    (hK.comp (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell b n).comp measurable_snd))).mul (hF.comp measurable_snd)
  rw [← fixedTotalSpectatorIntegral_swap a b n P hm]
  exact fixedTotalSpectatorIntegral_incoming_le b a n hP (hK.comp measurable_swap) hL hrow hF

end QG.Scalar.Scattering
