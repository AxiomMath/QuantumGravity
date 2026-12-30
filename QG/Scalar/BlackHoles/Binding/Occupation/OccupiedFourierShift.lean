import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The centre translation law of the installed positive release transform. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.ReleasedColumn
open scoped InnerProductSpace Topology

namespace QG.Scalar.Binding.OccupiedFourierShift

open QG.Scalar.Barriers (transferCut measurableSet_transferCut tendsto_eLpNorm_transferCut_sub)
open QG.Scalar.Records (releasedFourier_test)
open private prod_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions

set_option maxHeartbeats 1000000

private def pullCentre (Y : Space3) (p : ReleaseIndex) : ReleaseIndex :=
  (p.1, p.2.1, p.2.2 - Y)

private theorem pullCentre_preserving (labels : Measure Front.Fine) (Y : Space3) :
    MeasurePreserving (pullCentre Y) (labels.prod (volume : Measure (ℝ × Space3)))
      (labels.prod (volume : Measure (ℝ × Space3))) :=
  prod_preserving (MeasurePreserving.id labels)
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_sub_right (volume : Measure Space3) Y))

private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem momentumFourier_shift {H : Hilbert} (Y : Space3) (g : Space3 → H.E)
    (p : Space3) : momentumFourier (H := H) (fun X => g (X - Y)) p =
      cis (-⟪Y, p⟫_ℝ) • momentumFourier (H := H) g p := by
  let f (X : Space3) := cis (-⟪X, p⟫_ℝ) • g (X - Y)
  have h : (∫ X, f X) = cis (-⟪Y, p⟫_ℝ) • ∫ X, cis (-⟪X, p⟫_ℝ) • g X := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure Space3)) f Y, ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun X => by
      simp only [f, add_sub_cancel_right, inner_add_left, neg_add, cis_add, ← smul_smul, mul_comm]
  unfold momentumFourier
  rw [h, smul_comm]

private theorem releaseFourier_shift {H : Hilbert} (bump : ℝ → ℝ) (shear : ℝ)
    (Y : Space3) (v : ReleaseIndex → H.E) (p : JointIndex) :
    releaseFourier bump shear (v ∘ pullCentre Y) p =
      cis (-⟪Y, p.2.2.2⟫_ℝ) • releaseFourier bump shear v p := by
  let window (s : ℝ) := (Real.sqrt (K p.1.1))⁻¹ * bump (s / K p.1.1)
  let g (X : Space3) := shiftedWindow (H := H) window (fun u => v (p.1, u, X))
    shear p.2.1 p.2.2.1
  exact momentumFourier_shift Y g p.2.2.2

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (R : ℝ)

local notation "labels" => (Placement.labelMeasure (I.released.placement R))
local notation "ν" => (Measure.prod labels (volume : Measure (ℝ × Space3)))
local notation "μ" => (Measure.prod labels (volume : Measure (ℝ × ℝ × Space3)))

private theorem fourier_pullCentre (Y : Space3) (v : Lp x.H.E 2 ν) :
    ∀ᵐ p : JointIndex ∂μ,
      (I.released.fourier R true
        (Lp.compMeasurePreserving (pullCentre Y) (pullCentre_preserving labels Y) v)) p =
        cis (-⟪Y, p.2.2.2⟫_ℝ) • (I.released.fourier R true v) p := by
  let U := I.released.fourier R true
  let P := Lp.compMeasurePreservingₗᵢ (E := x.H.E) (p := 2) ℂ (pullCentre Y)
    (pullCentre_preserving labels Y)
  let g (N : ℕ) := (transferCut N).indicator (⇑v)
  have hg (N : ℕ) : MemLp (g N) 2 ν :=
    (Lp.memLp v).indicator (measurableSet_transferCut N).nullMeasurableSet
  let vN (N : ℕ) := (hg N).toLp (g N)
  have hlim : Tendsto vN atTop (𝓝 v) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg _ (Lp.memLp v)).2
      (tendsto_eLpNorm_transferCut_sub (Lp.memLp v))
    rwa [Lp.toLp_coeFn] at h
  have hcompact (N : ℕ) : ∀ᵐ p : JointIndex ∂μ,
      (U (P (vN N))) p = cis (-⟪Y, p.2.2.2⟫_ℝ) • (U (vN N)) p := by
    let gY := g N ∘ pullCentre Y
    have hgY : MemLp gY 2 ν := (hg N).comp_measurePreserving (pullCentre_preserving labels Y)
    have hc (q : Front.Fine) (u : ℝ) (X : Space3) (h : (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖) :
        g N (q, u, X) = 0 :=
      indicator_of_notMem
        (fun hin : (q, u, X) ∈ transferCut N => h.elim (not_lt_of_ge hin.1) (not_lt_of_ge hin.2)) _
    let M := N + ⌈‖Y‖⌉₊
    have hM : (N : ℝ) + ‖Y‖ ≤ (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add]
      exact add_le_add (le_refl _) (Nat.le_ceil ‖Y‖)
    have hcY (q : Front.Fine) (u : ℝ) (X : Space3)
        (h : (M : ℝ) < |u| ∨ (M : ℝ) < ‖X‖) : gY (q, u, X) = 0 := by
      apply hc q u (X - Y)
      rcases h with h | h
      · exact Or.inl (by linarith [norm_nonneg Y])
      · have htriangle : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (X - Y) Y
        exact Or.inr (by linarith)
    have hP : P (vN N) = hgY.toLp gY := rfl
    rw [hP]
    filter_upwards [I.released.fourierCompact R gY hgY M hcY,
      I.released.fourierCompact R (g N) (hg N) N hc] with p hp hv
    exact hp.trans ((releaseFourier_shift _ _ Y (g N) p).trans
      (congrArg (cis (-⟪Y, p.2.2.2⟫_ℝ) • ·) hv.symm))
  have hleft := (U.continuous.comp P.continuous).continuousAt.tendsto.comp hlim
  have hright := U.continuous.continuousAt.tendsto.comp hlim
  obtain ⟨s, hs, hleft_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hleft).exists_seq_tendsto_ae
  obtain ⟨t, ht, hright_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hright.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hleft_ae, hright_ae, ae_all_iff.mpr hcompact] with p hl hr he
  exact tendsto_nhds_unique ((hl.comp ht.tendsto_atTop).congr fun n => he (s (t n)))
    (hr.const_smul (cis (-⟪Y, p.2.2.2⟫_ℝ)))

/-- Translating the physical centre by `Y` gives the character exp(−i Y·P),
including a constant operator on the fibre. -/
theorem fourier_covariance (Y : Space3) (A : Op x.H) (v w : Lp x.H.E 2 ν)
    (hw : ∀ᵐ p : ReleaseIndex ∂ν, w p = A (v (p.1, p.2.1, p.2.2 - Y))) :
    ∀ᵐ p : JointIndex ∂μ,
      (I.released.fourier R true w) p =
        cis (-⟪Y, p.2.2.2⟫_ℝ) • A ((I.released.fourier R true v) p) := by
  let U := I.released.fourier R true
  let P := Lp.compMeasurePreserving (pullCentre Y) (pullCentre_preserving labels Y) v
  have hP : w = A.compLpL 2 ν P := by
    apply Lp.ext
    filter_upwards [hw, A.coeFn_compLpL P,
      Lp.coeFn_compMeasurePreserving v (pullCentre_preserving labels Y)] with p hp hA hv
    exact hp.trans ((congrArg A hv.symm).trans hA.symm)
  have hU : U w = A.compLpL 2 μ (U P) := by
    rw [hP]
    exact releasedFourier_test I R A P
  change ∀ᵐ p ∂μ, U w p = cis (-⟪Y, p.2.2.2⟫_ℝ) • A (U v p)
  rw [hU]
  filter_upwards [A.coeFn_compLpL (U P), fourier_pullCentre I R Y v] with p hA hp
  exact hA.trans ((congrArg A hp).trans (A.map_smul _ _))

end QG.Scalar.Binding.OccupiedFourierShift
