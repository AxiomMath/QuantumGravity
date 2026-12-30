import QG.Scalar.Integration.ClockLines.RegisteredLinePull
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

/-! The compact release identity determines the spatial translation action
of the positive Fourier isometry on the full line. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH ScalarModel.Null
open Canonical.ReleasedColumn (JointIndex ReleaseIndex releaseFourier)
open Barriers (transferCut measurableSet_transferCut tendsto_eLpNorm_transferCut_sub)
open private pullCentre pullCentre_preserving releaseFourier_shift
  from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)

local notation "inputMeasure" => (μ.prod (volume : Measure (ℝ × Space3)))
local notation "jointMeasure" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

private theorem lineFourier_pullCentre
    (bump : ℝ → ℝ) (shear : ℝ)
    (U : Lp x.H.E 2 inputMeasure →ₗᵢ[ℂ] Lp x.H.E 2 jointMeasure)
    (hCompact : ∀ (g : ReleaseIndex → x.H.E) (hg : MemLp g 2 inputMeasure) (N : ℕ),
      (∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → g (q, u, X) = 0) →
        U (hg.toLp g) =ᵐ[jointMeasure] releaseFourier (H := x.H) bump shear g)
    (Y : Space3) (v : Lp x.H.E 2 inputMeasure) :
    ∀ᵐ p : JointIndex ∂jointMeasure,
      U (Lp.compMeasurePreserving (pullCentre Y) (pullCentre_preserving μ Y) v) p =
        cis (-⟪Y, p.2.2.2⟫_ℝ) • U v p := by
  let P := Lp.compMeasurePreservingₗᵢ (E := x.H.E) (p := 2) ℂ (pullCentre Y)
    (pullCentre_preserving μ Y)
  let g (N : ℕ) := (transferCut N).indicator (⇑v)
  have hg (N : ℕ) : MemLp (g N) 2 inputMeasure :=
    (Lp.memLp v).indicator (measurableSet_transferCut N).nullMeasurableSet
  let vN (N : ℕ) := (hg N).toLp (g N)
  have hlim : Tendsto vN atTop (𝓝 v) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg _ (Lp.memLp v)).2
      (tendsto_eLpNorm_transferCut_sub (Lp.memLp v))
    rwa [Lp.toLp_coeFn] at h
  have hcompact (N : ℕ) : ∀ᵐ p : JointIndex ∂jointMeasure,
      U (P (vN N)) p = cis (-⟪Y, p.2.2.2⟫_ℝ) • U (vN N) p := by
    let gY := g N ∘ pullCentre Y
    have hgY : MemLp gY 2 inputMeasure :=
      (hg N).comp_measurePreserving (pullCentre_preserving μ Y)
    have hc (q : Front.Fine) (u : ℝ) (X : Space3)
        (h : (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖) : g N (q, u, X) = 0 :=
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
    filter_upwards [hCompact gY hgY M hcY, hCompact (g N) (hg N) N hc] with p hp hv
    exact hp.trans ((releaseFourier_shift bump shear Y (g N) p).trans
      (congrArg (cis (-⟪Y, p.2.2.2⟫_ℝ) • ·) hv.symm))
  have hleft := (U.continuous.comp P.continuous).continuousAt.tendsto.comp hlim
  have hright := U.continuous.continuousAt.tendsto.comp hlim
  obtain ⟨s, hs, hleft_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hleft).exists_seq_tendsto_ae
  obtain ⟨t, ht, hright_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hright.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hleft_ae, hright_ae, ae_all_iff.mpr hcompact] with p hl hr he
  exact tendsto_nhds_unique ((hl.comp ht.tendsto_atTop).congr fun n => he (s (t n)))
    (hr.const_smul (cis (-⟪Y, p.2.2.2⟫_ℝ)))

/-- Translating the physical centre by Y gives the Fourier character with
negative phase and commutes with a constant operator on the fibre. -/
theorem lineFourier_shift [IsFiniteMeasure μ]
    (bump : ℝ → ℝ) (shear : ℝ)
    (U : Lp x.H.E 2 inputMeasure →ₗᵢ[ℂ] Lp x.H.E 2 jointMeasure)
    (hCompact : ∀ (g : ReleaseIndex → x.H.E) (hg : MemLp g 2 inputMeasure) (N : ℕ),
      (∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → g (q, u, X) = 0) →
        U (hg.toLp g) =ᵐ[jointMeasure] releaseFourier (H := x.H) bump shear g)
    (Y : Space3) (A : Op x.H) (v w : Lp x.H.E 2 inputMeasure)
    (hw : ∀ᵐ p : ReleaseIndex ∂inputMeasure, w p = A (v (p.1, p.2.1, p.2.2 - Y))) :
    ∀ᵐ p : JointIndex ∂jointMeasure, U w p = cis (-⟪Y, p.2.2.2⟫_ℝ) • A (U v p) := by
  let P := Lp.compMeasurePreserving (pullCentre Y) (pullCentre_preserving μ Y) v
  have hwP : ∀ᵐ p : ReleaseIndex ∂inputMeasure, w p = A (P p) := by
    filter_upwards [hw, Lp.coeFn_compMeasurePreserving v (pullCentre_preserving μ Y)]
      with p hp hP
    exact hp.trans (congrArg A hP.symm)
  have hU := lineFourier_covariance x μ bump shear U hCompact id (MeasurePreserving.id μ)
    (fun _ => rfl) (LinearIsometryEquiv.refl ℝ Space3) A P w hwP
  filter_upwards [hU, lineFourier_pullCentre x μ bump shear U hCompact Y v] with p hp hshift
  exact hp.trans ((congrArg A hshift).trans (A.map_smul _ _))

end QG.Scalar.Integration.RegisteredClockBlocks
