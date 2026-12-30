import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySelectedExit
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFinishBudget

/-! Strong physical exits at the selected first-hit visit followed by
the canonical logarithmic drain. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace StationaryFirstZeroSelection

set_option maxHeartbeats 800000 in
/-- When the common mixer passes the two literal coherent first-hit tests,
both strong exits and all terminal residuals are rapid on the same
admitted signed seed. The original logarithmic drain adds at most
(R^2) to the physical age of the chosen visit. -/
theorem eventually_roundedFirstHit_finished
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J₀ : ℝ} {H : Harmonics} {F : Barrier} {B : QG.Canonical.BH.System w f J₀ F}
    {Cmax x₀ Kmax Cp q : ℝ} (hx : 0 < x₀) (hCp : 1 < Cp) (b : ℕ) (hq : 0 ≤ q) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ {d : Mesh l.val}, d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ Kmax →
      ∀ {initial n : ℕ} (root : UpperLevel (d := d) initial),
      root.val = QG.Canonical.BH.IdleLaw.entry d B →
      ∀ {L : Canonical.BH.IdleLaw.Frames l.val n (dimension d root.val)} {D : PartnerFrame.Data l.val L.μ}
        {P : PartnerPorts.Data x H F d D}, P.C ≤ Cp → P.pairs ≤ b →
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
      ∀ (N : ℕ), N + 1 ≤ root.val + 1 →
      ∀ (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)
        (z : MixerTuple (fun j : J => dimension d j.val)),
      (∀ j : J, G'.mix j.val = (z j).val) →
      (letI : Nonempty Q := hQ.to_subtype
       logicalMenuError x H A root (F := F) G E J hJ (fun i : Q => L.enter (enter i)) z ≤
         r j ^ (-4 : ℝ) * stationaryResidenceThreshold (r j)) →
      (letI : Nonempty Q := hQ.to_subtype
       survivalMenuError A root (F := F) G E N J hJ (fun i : Q => L.enter (enter i)) z ≤
         stationaryResidenceThreshold (r j)) →
      ∀ {g : Mat3} (a : PartnerFrame.Signs), spinFrame g →
      (∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter) →
      ∀ u : V.E, ‖u‖ ≤ 1 →
      let k := terminalExtraSlots (r j)
      let Y := data G' A K E hmargin decay
      ((N + 1 + k : ℕ) : ℝ) * period d ≤ ((N + 1 : ℕ) : ℝ) * period d + (r j)^2 ∧
      PartnerComparison.Finished Y (N + 1 + k)
        (r j ^ (-q)) (PartnerEntry.seed admission Y g a (enter u)) := by
  filter_upwards [eventually_stationaryFinishBudget (S := B) Cmax x₀ Kmax q hx,
    eventually_stationaryOpeningEntry (B := B) Cmax x₀ hx,
    eventually_finished_of_occupiedFirstHitMenu (x := x) (H := H) (F := F)
      hCp b (show 0 < q+2 by linarith only [hq]) (show (0 : ℝ) ≤ 4 by norm_num)] with
    j hcost hentry hfinish l hl d hCd hxd hK initial n root hr L D P hPC hPb
    W S admission G G' A K E hmargin decay hsep V enter Q hQ hnet N hN J hJ z hmix hfirst hsurv
    g a hg hinv u hu
  let k := terminalExtraSlots (r j)
  let t := stationaryResidenceThreshold (r j)
  let ρ := (Real.log (r j)) ^ (-1/4 : ℝ)
  let Y := data G' A K E hmargin decay
  let v := PartnerEntry.seed admission Y g a (enter u)
  obtain ⟨hcount, hdate, hbudget, hρ, hret, hrapid⟩ :=
    hcost l hl d hCd hxd hK N (by simpa only [hr] using hN)
  have hroot : threshold l.val < mass l.val root.val := hr ▸ (hentry l hl d hCd hxd).2.2.1
  have ht : 0 ≤ t := sq_nonneg _
  have ht' : 0 ≤ r j ^ (-4 : ℝ) * t :=
    mul_nonneg (Real.rpow_nonneg (by unfold r; positivity) _) ht
  have h := hfinish l.val hl root (P := P) hPC hPb admission G G' A K E hmargin decay
    hsep hroot enter hQ hnet N k hN J hJ z hmix ht' ht hfirst hsurv
    hρ (Real.sqrt_nonneg t) hbudget (hret G') a hg hinv u hu hcount
  change PartnerComparison.Finished Y (N+1+k)
    (2 * (r j ^ (-(q+2)) + (Real.sqrt t + Real.sqrt t + ρ^k))) v at h
  refine ⟨?_, h.1.trans hrapid, fun j hj => ⟨(h.2 j hj).1.trans hrapid, (h.2 j hj).2.trans hrapid⟩⟩
  change ((N+1+k : ℕ) : ℝ) * period d ≤ _
  rw [Nat.cast_add, add_mul]
  exact add_le_add_right hdate _

end QG.Scalar.Microscopic.StationaryExterior
