import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedResidence
import QG.Scalar.BlackHoles.Microscopic.Residence.OccupiedResidenceNet

/-! One body menu pays the original seed on the full occupied logical
entrance, uniformly over the proper frame and both signs. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroEffect StationaryFirstZeroTrace StationaryFirstZeroSelection
open private U Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail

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
  (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

/-- The whole occupied entrance pays the coherent bound using a half-net.
Only the radius and visit count enter the residual price. -/
theorem residual_of_occupiedSeedMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    {V : Hilbert} (enter : Iso V (Dits n)) {Q : Finset V.E} (hQ : Q.Nonempty)
    (hnet : ∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2)
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t ρ ε : ℝ} (ht : 0 ≤ t)
    (hpass : letI : Nonempty Q := hQ.to_subtype
      logicalMenuError x H A root (F := F) G E J hJ (fun i : Q => L.enter (enter i)) z ≤ t)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ l (hl : boundary d l) j, terminalRetention G' F hl j ≤ ρ)
    (hbudget : 4 * t ≤ ε^2 / ((root.val + 1 : ℕ) : ℝ))
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hInvariant : ∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter)
    (k : ℕ) (u : V.E) (hu : ‖u‖ ≤ 1) :
    let T := U G' A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D))
        (T^[root.val+1+k] (placedSeed root admission a hg hroot (enter u)))‖ ≤ ε + ρ^k := by
  let W' := data G' A K E hmargin decay
  let v := placedSeed root admission a hg hroot (enter u)
  have hnorm : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rwa [LinearIsometry.norm_map, LinearIsometry.norm_map]
  have hmem : v ∈ PartnerComparison.initialBall W' root.val :=
    ⟨placedSeed_mem_initial root admission G' A K E hmargin decay a hg hroot (enter u), hnorm⟩
  apply residual_of_firstUpperZero G' A K E hmargin decay hρ hε hret root.val k hmem
  dsimp only [v]
  rw [placedSeed_loss_eq root admission G' A K E hmargin decay hsep hroot a hg]
  obtain ⟨w, hw⟩ := hInvariant u
  have hwn : ‖w‖ ≤ 1 := by
    rw [← enter.norm_map w, hw, (admission.rotate g a).symm.norm_map, enter.norm_map]
    exact hu
  rw [← hw]
  let _ : Nonempty Q := hQ.to_subtype
  have hcost := occupiedQuadratic_le_of_halfNet (L.enter.comp enter)
    (effect x H G' A F E root.val (root.val+1)) (effect_pos x H G' A F E _ _)
    hnet ht (fun i hi => logicalEffect_le_of_menuError x H A root G E J hJ hsep
      (fun i : Q => L.enter (enter i)) z G' hmix hpass ⟨i, hi⟩) w
  exact hcost.trans ((mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) hwn)).trans hbudget)

end QG.Scalar.Microscopic.StationaryExterior
