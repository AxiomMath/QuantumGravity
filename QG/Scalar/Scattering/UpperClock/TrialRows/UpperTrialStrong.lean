import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Canonical.CellFrame
import QG.Spectral.Events
import QG.Spectral.Transport
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

/-! On one bounded trial block, free dispersion implies strong convergence
of the sharp cuts at every non-atomic free boundary. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition

private theorem free_conjugate_selfAdjoint {c : Constants} (x : Realized c)
    {T : Op x.H} (hT : IsSelfAdjoint T) (t : ℝ) :
    IsSelfAdjoint (delayFreeConjugate x T t) := by
  have hfree (s : ℝ) : star (x.F.free s) = x.F.free (-s) := by
    change (x.F.free s).adjoint = x.F.free (-s)
    rw [Fock.free, Fock.free, boundedAdj x.F.energy (forwardBB _ _)]
    simpa only [neg_neg] using congrArg x.F.energy.bounded (forward_star c.hbar (-s))
  unfold IsSelfAdjoint at hT ⊢
  rw [delayFreeConjugate, star_mul, star_mul, hfree, hfree, neg_neg, hT, mul_assoc]

/-- The original spectral projections transported by the actual Fock free group. -/
private def freeTrialResolution {c : Constants} (x : Realized c) (S : Spectrum x.H)
    (t : ℝ) : Spectrum x.H :=
  (show PVM x.H ℝ from {
    P := fun D => delayFreeConjugate x (S.P D) t
    unit := by
      ext v : 1
      rw [S.unit, delayFreeConjugate_apply, one_apply_eq_self]
      simpa only [neg_neg, one_apply_eq_self] using delay_free_cancel x (-t) v
    symm := fun D hD => free_conjugate_selfAdjoint x (S.symm D hD) t
    inter := by
      intro D F hD hF
      ext v : 1
      rw [S.inter D F hD hF]
      simp only [delayFreeConjugate_apply, mul_apply_eq_comp, delay_free_cancel]
    add := by
      intro D hD hd v
      exact (S.add D hD hd (x.F.free t v)).mapL (x.F.free (-t))
    law := fun v => S.law (x.F.free t v)
    finite := fun v => S.finite _
    mass := by
      intro v D hD
      rw [S.mass _ _ hD, delayFreeConjugate_apply, free_norm] }).spectral

private theorem freeTrialResolution_transport {c : Constants} (x : Realized c)
    (S : Spectrum x.H) (t : ℝ) :
    ∃ U : Unitary x.H x.H, (∀ v, U v = x.F.free (-t) v) ∧
      Transported S (freeTrialResolution x S t) U := by
  let U : Unitary x.H x.H :=
    { toLinearEquiv :=
        { toLinearMap := (x.F.free (-t)).toLinearMap
          invFun := x.F.free t
          left_inv := delay_free_cancel x t
          right_inv := fun v => by
            change x.F.free (-t) (x.F.free t v) = v
            simpa only [neg_neg] using delay_free_cancel x (-t) v }
      norm_map' := free_norm (-t) }
  refine ⟨U, fun _ => rfl, fun D _ v => ?_⟩
  change x.F.free (-t) (S.P D v) = x.F.free (-t) (S.P D (x.F.free t (x.F.free (-t) v)))
  rw [delay_free_cancel]

private theorem freeTrialResolution_resolvent {c : Constants} (x : Realized c)
    (S : Spectrum x.H) (t : ℝ) (v : x.H.E) :
    (freeTrialResolution x S t).bounded (inverseShift id) v =
      delayFreeConjugate x (S.bounded (inverseShift id)) t v := by
  obtain ⟨U, hU, hS⟩ := freeTrialResolution_transport x S t
  have h := (QG.Spectral.transportBounded hS (inverseBB continuous_id) (x.F.free t v)).symm
  have hc : x.F.free (-t) (x.F.free t v) = v := by
    simpa only [neg_neg] using delay_free_cancel x (-t) v
  simpa only [hU, hc, delayFreeConjugate_apply] using h

private theorem bounded_resolvent_identity {H : Hilbert} (S B : Spectrum H)
    (T E : Op H) (hS : S.operator = everywhere T) (hB : B.operator = everywhere E)
    (v : H.E) :
    let r := inverseShift id
    S.bounded r v - B.bounded r v = S.bounded r ((E - T) (B.bounded r v)) := by
  let r := inverseShift id
  let u := B.bounded r v
  have hE : E u = v + Complex.I • u := by
    apply (everywhereGraph E).mp
    rw [← hB]
    exact inverseGraph B continuous_id v
  have hT : S.bounded r (T u - Complex.I • u) = u := by
    apply (graphResolvent S continuous_id _ _).mp
    change Graph S.operator u (T u)
    rw [hS, everywhereGraph]
  have he : v = (E - T) u + (T u - Complex.I • u) := by
    rw [sub_apply, hE]
    abel
  change S.bounded r v - u = S.bounded r ((E - T) u)
  nth_rw 1 [he]
  rw [map_add, hT, add_sub_cancel_right]

/-- Norm control of the resolvent is uniform in time. Only the perturbation
on the freely moved input at the limiting resolvent is used. -/
theorem freeTrialProjection_tendsto {c : Constants} (x : Realized c)
    {S B : Spectrum x.H} {T E : Op x.H}
    (hS : S.operator = everywhere T) (hB : B.operator = everywhere E)
    (hE : ∀ t, delayFreeConjugate x E t = E)
    (out : Bool) (hdisp : Canonical.CellFrame.decaysOnFree x (T - E))
    {D : Set ℝ} (hD : MeasurableSet D)
    (v : x.H.E) (hnull : B.law v (frontier D) = 0) :
    Tendsto (fun t => delayFreeConjugate x (S.P D) t v)
      (times out) (𝓝 (B.P D v)) := by
  apply QG.Spectral.spectralProjectionLimits
    (A := freeTrialResolution x S) (B := B) _ hD v hnull
  intro w
  let r := inverseShift id
  let u := B.bounded r w
  have hRB (t : ℝ) : delayFreeConjugate x (B.bounded r) t w = u := by
    have hE' : E u = w + Complex.I • u := by
      apply (everywhereGraph E).mp
      rw [← hB]
      exact inverseGraph B continuous_id w
    have hu : E (x.F.free t u) = x.F.free t w + Complex.I • x.F.free t u := by
      have h := DFunLike.congr_fun (hE t) u
      rw [delayFreeConjugate_apply] at h
      have hp := congrArg (x.F.free t) h
      rw [delay_free_cancel, hE', map_add, map_smul] at hp
      exact hp
    have hx : B.bounded r (x.F.free t w) = x.F.free t u := by
      have h := (graphResolvent B continuous_id _ _).mp
        (show Graph B.operator (x.F.free t u) (E (x.F.free t u)) by rw [hB, everywhereGraph])
      rwa [hu, add_sub_cancel_right] at h
    rw [delayFreeConjugate_apply, hx]
    simpa only [neg_neg] using delay_free_cancel x (-t) u
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hb : ‖S.bounded r‖ ≤ 1 :=
    boundedNorm S (inverseBB continuous_id) zero_le_one (inverseBound id)
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun t => ‖(T-E) (x.F.free t u)‖)
  · intro t
    rw [freeTrialResolution_resolvent]
    change ‖delayFreeConjugate x (S.bounded r) t w - u‖ ≤ _
    have hn : ‖delayFreeConjugate x (S.bounded r) t w - u‖ =
        ‖S.bounded r (x.F.free t w) - B.bounded r (x.F.free t w)‖ := by
      have he := hRB t
      rw [delayFreeConjugate_apply] at he ⊢
      rw [← he, ← map_sub, free_norm]
    rw [hn, bounded_resolvent_identity S B T E hS hB]
    have hu : B.bounded r (x.F.free t w) = x.F.free t u := by
      have h := congrArg (x.F.free t) (hRB t)
      rwa [delayFreeConjugate_apply, delay_free_cancel] at h
    change ‖S.bounded r ((E - T) (B.bounded r (x.F.free t w)))‖ ≤ _
    rw [hu]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [show E - T = -(T-E) by abel, neg_apply, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  · exact tendsto_zero_iff_norm_tendsto_zero.mp (hdisp out u)

end QG.Scalar.Scattering
