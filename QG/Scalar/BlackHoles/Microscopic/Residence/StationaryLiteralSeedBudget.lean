import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOccupiedSeed
import QG.Scalar.BlackHoles.Microscopic.Residence.OccupiedResidenceCapacity

/-! The half-normalized seed obeys the original squared first-zero
allowance for a menu on the full ordered finite coordinate entrance. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroEffect StationaryFirstZeroTrace StationaryFirstZeroSelection
open private firstUpperZeroOp firstUpperZeroOp_apply from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer

variable {s : IdleLaw.Setting} {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {d : Mesh s} {initial n : ℕ} (root : UpperLevel (d := d) initial)
  {L : Canonical.BH.IdleLaw.Frames s n (dimension d root.val)} {D : PartnerFrame.Data s L.μ}
  {P : PartnerPorts.Data x H F d D} {W : PartnerSplit.Data P} {S : QG.Canonical.BH.OldSource.Sections x L}
  (admission : PartnerEntry.Admission W S)
  (G G' : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))

/-- The actual seed's squared first-zero mass is one quarter of the
ordinary loss at the inverse-rotated input. -/
theorem literalSeed_loss_eq
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g) (v : (Dits n).E) (N : ℕ) :
    let u := WithLp.ofLp (L.enter ((admission.rotate g a).symm v))
    (∑ i ∈ Finset.range N, ‖firstUpperZero G' A K E hmargin decay
        (PartnerEntry.seed admission (data G' A K E hmargin decay) g a v) i‖ ^ 2) =
      (1/4 : ℝ) * (dotProduct (star u) (effect x H G' A F E root.val N *ᵥ u)).re := by
  let u := WithLp.ofLp (L.enter ((admission.rotate g a).symm v))
  let w := placedSeed root admission a hg hroot v
  change _ = (1/4 : ℝ) * (dotProduct (star u) (effect x H G' A F E root.val N *ᵥ u)).re
  rw [seed_eq_placedInitial root admission G' A K E hmargin decay g a v]
  change (∑ i ∈ Finset.range N,
    ‖firstUpperZero G' A K E hmargin decay ((1/2 : ℂ) • w) i‖ ^ 2) = _
  simp_rw [← firstUpperZeroOp_apply, map_smul, norm_smul, mul_pow]
  rw [← Finset.mul_sum]
  norm_num only [norm_div, norm_one, Complex.norm_two]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range N, ‖firstUpperZero G' A K E hmargin decay w i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (fun z => ‖z‖ ^ 2) (firstUpperZeroOp_apply G' A K E hmargin decay w i)
    _ = _ := placedSeed_loss_eq root admission G' A K E hmargin decay hsep hroot a hg v N

variable (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

/-- A single fixed menu for the actual finite occupied entrance pays
the literal seed bound uniformly for every frame and sign preserving it. -/
theorem literalSeed_firstZero_le_of_occupiedMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {V : Hilbert} (enter : Iso V (Dits n))
    {Q : Finset V.E} (hQ : Q.Nonempty)
    (hnet : ∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2)
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t : ℝ} (ht : 0 ≤ t)
    (hpass : letI : Nonempty Q := hQ.to_subtype
      logicalMenuError x H A root (F := F) G E J hJ (fun i : Q => L.enter (enter i)) z ≤ t)
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hInvariant : ∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter)
    (v : V.E) (hv : ‖v‖ ≤ 1) :
    (∑ i ∈ Finset.range (root.val + 1), ‖firstUpperZero G' A K E hmargin decay
      (PartnerEntry.seed admission (data G' A K E hmargin decay) g a (enter v)) i‖ ^ 2) ≤ t := by
  rw [literalSeed_loss_eq root admission G' A K E hmargin decay hsep hroot a hg]
  obtain ⟨w, hw⟩ := hInvariant v
  have hwn : ‖w‖ ≤ 1 := by
    rw [← enter.norm_map w, hw, (admission.rotate g a).symm.norm_map, enter.norm_map]
    exact hv
  rw [← hw]
  let _ : Nonempty Q := hQ.to_subtype
  have hquad := occupiedQuadratic_le_of_halfNet (L.enter.comp enter)
    (effect x H G' A F E root.val (root.val+1)) (effect_pos x H G' A F E _ _)
    hnet ht (fun i hi => logicalEffect_le_of_menuError x H A root G E J hJ hsep
      (fun i : Q => L.enter (enter i)) z G' hmix hpass ⟨i, hi⟩) w
  have h := hquad.trans (mul_le_of_le_one_right (by positivity : 0 ≤ 4*t)
    (pow_le_one₀ (norm_nonneg _) hwn))
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by ring)

end QG.Scalar.Microscopic.StationaryExterior
