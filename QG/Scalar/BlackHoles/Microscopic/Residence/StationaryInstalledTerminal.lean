import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningTerminal
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryRoundedExit
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOccupiedEntrance

/-! The same selected contact and early cutoff serve the opening and the
whole occupied unit ball on the two installed exterior-completed walks. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open StationaryFirstZeroTrace StationaryFirstZeroSelection

set_option maxHeartbeats 800000 in
/-- The strong tests on the basis-augmented entrance supply the original
terminal data and the rapid two-walk exit on the occupied ball with the
same chosen early visit. The signed restriction uses the original
admission and keeps both tested point sets in their original embeddings. -/
theorem eventually_terminal_and_occupied_finished
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J₀ : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J₀ F}
    {Cmax x₀ Kmax Cp q : ℝ} (hx : 0 < x₀) (hCp : 1 < Cp) (b : ℕ) (hq : 0 ≤ q) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ (d : Mesh l.val), d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ Kmax →
      ∀ (root : UpperLevel (d := d) (QG.Canonical.BH.IdleLaw.entry d B)),
      root.val = QG.Canonical.BH.IdleLaw.entry d B →
      ∀ {n : ℕ} {L : Canonical.BH.IdleLaw.Frames l.val n (dimension d root.val)} {D : PartnerFrame.Data l.val L.μ}
        {P : PartnerPorts.Data x B.H F d D}, P.C ≤ Cp → P.pairs ≤ b →
      ∀ {W : PartnerSplit.Data P} {S : QG.Canonical.BH.OldSource.Sections x L}
        (admission : PartnerEntry.Admission W S)
        (G G' : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
        (E : ExteriorFallbackMargins d)
        (hmargin : 3 * (P.C * PartnerPorts.bandScale l.val) + (7/2 : ℝ) * spacing l.val ≤ threshold l.val)
        (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
          ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0)),
      d.C * Real.sqrt (length₂ l.val) < d.x₀ * l.val.2.1 →
      ∀ {V : Hilbert} (enter : Iso V (Dits n)) {Q : Finset V.E} (hQ : Q.Nonempty),
      (∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2) →
      ∀ (N : ℕ), N + 1 ≤ root.val →
      ∀ (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) (QG.Canonical.BH.IdleLaw.entry d B), m.val ∈ J)
        (z : MixerTuple (fun j : J => dimension d j.val)),
        (∀ j : J, G'.mix j.val = (z j).val) →
        (letI : Nonempty Q := hQ.to_subtype
         logicalMenuError x B.H A root (F := F) G E J hJ
           (entranceTestRows (fun i : Q => L.enter (enter i))) z ≤
           r j ^ (-6 : ℝ) * stationaryResidenceThreshold (r j)) →
        (letI : Nonempty Q := hQ.to_subtype
         survivalMenuError A root (F := F) G E N J hJ
           (entranceTestRows (fun i : Q => L.enter (enter i))) z ≤
           r j ^ (-2 : ℝ) * stationaryResidenceThreshold (r j)) →
      ∃ T : Terminal B G' A E, T.cutoff = N + 1 ∧
        ((T.cutoff + terminalExtraSlots (r j) : ℕ) : ℝ) * period d ≤
          ((N + 1 : ℕ) : ℝ) * period d + (r j)^2 ∧
        ∀ {g : Mat3} (a : PartnerFrame.Signs), spinFrame g →
          (∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter) →
          ∀ u : V.E, ‖u‖ ≤ 1 →
          let Y := StationaryExterior.data G' A K E hmargin decay
          PartnerComparison.Finished Y (T.cutoff + terminalExtraSlots (r j))
            (r j ^ (-q)) (PartnerEntry.seed admission Y g a (enter u)) := by
  filter_upwards [eventually_openingTerminal_of_firstHitMenu (B := B) Cmax x₀ Kmax hx,
    StationaryExterior.eventually_roundedFirstHit_finished (B := B) (H := B.H)
      (Cmax := Cmax) (Kmax := Kmax) hx hCp b hq,
    eventually_stationaryFinishBudget (S := B) Cmax x₀ Kmax q hx] with j hterminal hfinished hcost
  intro l hl d hCd hxd hK root hr n L D P hPC hPb W S admission G G' A K E hmargin decay
    hsep V enter Q hQ hnet N hN levels hlevels z hmix hfirst hsurv
  let : Nonempty Q := hQ.to_subtype
  let rows (i : Q) := L.enter (enter i)
  obtain ⟨T,hcut⟩ := hterminal l hl d hCd hxd hK A root hr G G' E hsep N hN
    levels hlevels z hmix _ (entranceTestRows rows) (fun i => ⟨Sum.inr i, rfl⟩)
    (by simpa only [hl, rows] using hfirst) (by simpa only [hl, rows] using hsurv)
  have ht : 0 ≤ stationaryResidenceThreshold (r j) := sq_nonneg _
  have hR : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨hres₀,hres₁⟩ := entranceTestRows_restrict x B.H A root G E levels hlevels z N rows
  have hfirst' : logicalMenuError x B.H A root (F := F) G E levels hlevels rows z ≤
      r j ^ (-4 : ℝ) * stationaryResidenceThreshold (r j) :=
    hres₀.trans (hfirst.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) ht))
  have hsurv' : survivalMenuError A root (F := F) G E N levels hlevels rows z ≤
      stationaryResidenceThreshold (r j) :=
    hres₁.trans (hsurv.trans (mul_le_of_le_one_left ht (by
      rw [← Real.rpow_zero (r j)]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num))))
  have hN' : N + 1 ≤ QG.Canonical.BH.IdleLaw.entry d B + 1 := hr ▸ hN.trans (Nat.le_succ _)
  have hdate := (hcost l hl d hCd hxd hK N hN').2.1
  refine ⟨T, hcut, ?_, ?_⟩
  · rw [hcut, Nat.cast_add, add_mul]
    exact add_le_add_right hdate _
  · intro g a hg hInv u hu
    rw [hcut]
    exact (hfinished l hl hCd hxd hK root hr hPC hPb admission G G' A K E hmargin decay
      hsep enter hQ hnet N (hN.trans (Nat.le_succ _)) levels hlevels z hmix hfirst' hsurv'
      (g := g) a hg hInv u hu).2

end QG.Scalar.Microscopic.PhysicalStationaryOpening
