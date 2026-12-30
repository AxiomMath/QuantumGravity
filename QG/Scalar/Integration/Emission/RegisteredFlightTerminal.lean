import QG.Scalar.Integration.Emission.RegisteredDrawSelection

/-! The first-hit terminal on the supplied contact at one live setting. -/

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Live entry)
open scoped Classical Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening
open QG.Scalar.Microscopic.StationaryFirstZeroTrace QG.Scalar.Microscopic.StationaryFirstZeroSelection
open private eventually_rawTerminalMargins from QG.Scalar.Integration.Emission.RegisteredDrawSelection
open private bare_firstHit_price from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningTerminal
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
/-- At every sufficiently late live setting, the two early costs certify the terminal
of the supplied contact at the original rounded cutoff. -/
theorem eventually_flightTerminal (k : ℕ) (D : StageDesign) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
      {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F) (l : Live B), l.val.1 = j →
      ∀ (L : LivePartnerLayout B.clock.s l.val),
        let d := D.mesh L k
        ∀ (R : ReadyContact B d L rfl) (U : Entrance B d) {V : Hilbert}
          (enter : Iso V (Dits U.orient)) (levels : Finset ℕ) {q : ℝ}
          (A : EarlyEntrance R U enter levels q) (G : StationaryContactData d),
          let z : MixerTuple (fun m : levels => dimension d m.val) :=
            fun m => ⟨G.mix m.val, G.unitary m.val⟩
          (∀ b, A.cost b z < EarlyEntrance.outer l.val b) →
            ∃ T : Terminal B G R.allocation R.exterior, T.cutoff = A.cutoff + 1 := by
  have ha := half_pos (meshReciprocal_bounds k).1
  let K := 1 + D.A * D.C ^ 2 / 2
  filter_upwards [eventually_rawTerminalMargins K,
    eventually_entry_cutoff_growth D.C (meshReciprocal k / 2) ha (ε := 1) (by norm_num)]
    with j hmargin hentry c x w f J F B l hl L d R U V enter levels q A G z hcost
  obtain ⟨hradius, hlog, hmass, hcompare, hret, hp⟩ := hmargin l.val hl l.property.2.1.1
  have hslots : Real.sqrt (((A.cutoff + 1 : ℕ) : ℝ) + 1) ≤ r l.val.1 ^ (2 : ℝ) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    have hN : (((A.cutoff + 1 + 1 : ℕ) : ℝ)) ≤ ((entry d B + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_succ A.early)
    calc
      _ ≤ ((entry d B + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hN
      _ ≤ r l.val.1 ^ (2 + 1 : ℝ) := by
        rw [hl]
        exact hentry B l hl d le_rfl le_rfl
      _ ≤ (r l.val.1 ^ (2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 2).trans hradius) (by norm_num)
  let _ : Nonempty A.net := A.nonempty.to_subtype
  let rows := entranceTestRows (fun i : A.net => U.frames.enter (enter i))
  have h := bare_terminalCutoff_of_firstHitMenu x B.H R.allocation
    (EarlyEntrance.root (R := R)) R.base G R.exterior R.separation
    A.cutoff (A.early.trans (Nat.le_succ _)) hslots levels A.upper
    z (fun _ => rfl) rows (fun i => ⟨Sum.inr i, rfl⟩)
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
    (hcost false).le (hcost true).le (bare_firstHit_price hradius)
  exact ⟨⟨A.cutoff + 1, K, 2, le_rfl, hradius, hlog, hmass, hcompare, hret, hp, h⟩, rfl⟩

end QG.Scalar.Integration.RegisteredEmission
