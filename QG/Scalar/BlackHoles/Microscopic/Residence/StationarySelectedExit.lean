import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySelectedFirstHit
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerRapidComparison

/-! The selected first-hit test on both original installed walks. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace StationaryFirstZeroSelection

/-- The scalar transmission estimate supplies the physical prefix error
for the same mixer, original signed seed and completed first-hit visit.
Both strong exits and both terminal tails use the stated common
residence and terminal-reflection budgets. -/
theorem eventually_finished_of_occupiedFirstHitMenu
    {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {C a₀ k₀ : ℝ} (hC : 1 < C) (b : ℕ) (ha₀ : 0 < a₀) (hk₀ : 0 ≤ k₀) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j →
    ∀ {d : Mesh s} {initial n : ℕ} (root : UpperLevel (d := d) initial)
      {L : Canonical.BH.IdleLaw.Frames s n (dimension d root.val)} {D : PartnerFrame.Data s L.μ}
      {P : PartnerPorts.Data x H F d D}, P.C ≤ C → P.pairs ≤ b →
    ∀ {W : PartnerSplit.Data P} {S : QG.Canonical.BH.OldSource.Sections x L}
      (admission : PartnerEntry.Admission W S)
      (G G' : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
      (E : ExteriorFallbackMargins d)
      (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
      (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
        ‖visitVacuumMatrix d (stationaryGates G' A F) m ^ n‖) atTop (𝓝 0))
    , ∀ (_hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (_hroot : threshold s < mass s root.val)
    {V : Hilbert} (enter : Iso V (Dits n)) {Q : Finset V.E} (hQ : Q.Nonempty)
    (_hnet : ∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2)
    (N k : ℕ) (_hshort : N + 1 ≤ root.val + 1)
    (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)
    (z : MixerTuple (fun j : J => dimension d j.val)) (_hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {t₀ t₁ ρ ε : ℝ} (_ht₀ : 0 ≤ t₀) (_ht₁ : 0 ≤ t₁)
    (_hfirst : letI : Nonempty Q := hQ.to_subtype
      logicalMenuError x H A root (F := F) G E J hJ (fun i : Q => L.enter (enter i)) z ≤ t₀)
    (_hsurvival : letI : Nonempty Q := hQ.to_subtype
      survivalMenuError A root (F := F) G E N J hJ (fun i : Q => L.enter (enter i)) z ≤ t₁)
    (_hρ : 0 ≤ ρ) (_hε : 0 ≤ ε) (_hbudget : ((N+1 : ℕ) : ℝ) * t₀ ≤ ε^2)
    (_hret : ∀ m (hm : boundary d m) j, terminalRetention G' F hm j ≤ ρ)
    {g : Mat3} (a : PartnerFrame.Signs) (_hg : spinFrame g)
    (_hInvariant : ∀ u, (admission.rotate g a).symm (enter u) ∈ Set.range enter)
    (u : V.E) (_hu : ‖u‖ ≤ 1)
    (_hwindow : ((N + 1 + k : ℕ) : ℝ) ≤ r j ^ k₀),
    let Y := data G' A K E hmargin decay
    PartnerComparison.Finished Y (N + 1 + k)
      (2 * (r j ^ (-a₀) + (Real.sqrt t₁ + ε + ρ^k))) (PartnerEntry.seed admission Y g a (enter u)) := by
  filter_upwards [eventually_compareVisit (x := x) (H := H) (F := F) hC b ha₀ hk₀] with
    j hcompare s hs d initial n root L D P hPC hPB W S admission G G' A K E hmargin decay
    hsep hroot V enter Q hQ hnet N k hshort J hJ z hmix t₀ t₁ ρ ε ht₀ ht₁
    hfirst hsurvival hρ hε hbudget hret g a hg hInvariant u hu hwindow
  let Y := data G' A K E hmargin decay
  let v := PartnerEntry.seed admission Y g a (enter u)
  have hseed : v = (1 / 2 : ℂ) • placedSeed root admission a hg hroot (enter u) :=
    seed_eq_placedInitial root admission G' A K E hmargin decay g a (enter u)
  have hnorm : ‖v‖ ≤ 1 := by
    rw [hseed]
    change ‖(1 / 2 : ℂ) • placedSeed root admission a hg hroot (enter u)‖ ≤ 1
    rw [norm_smul, LinearIsometry.norm_map, LinearIsometry.norm_map]
    norm_num only [norm_div, norm_one, Complex.norm_two]
    exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans (by norm_num)
  have hrpos : 0 < r j := by unfold r; positivity
  have hprefix := (hcompare s hs P hPC hPB G' A K E hmargin decay v (N+1+k) hwindow).1
  exact finished_of_occupiedFirstHitMenu root admission G G' A K E hmargin decay
    hsep hroot enter hQ hnet N k hshort J hJ z hmix ht₀ ht₁ hfirst hsurvival hρ hε hbudget hret
    a hg hInvariant u hu (hprefix.trans
      (mul_le_of_le_one_right (Real.rpow_nonneg hrpos.le _) hnorm))

end QG.Scalar.Microscopic.StationaryExterior
