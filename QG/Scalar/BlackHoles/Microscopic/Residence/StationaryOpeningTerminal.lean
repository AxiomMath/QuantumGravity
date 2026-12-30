import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryBareFirstHit
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! The early first-hit visit supplies the terminal field in the
original physical opening. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open StationaryFirstZeroTrace StationaryFirstZeroSelection

private theorem bare_firstHit_price {R : ℝ} (hR : 2 ≤ R) :
    Real.sqrt (R ^ (-6 : ℝ) * stationaryResidenceThreshold R) +
      Real.sqrt (R ^ (-2 : ℝ) * stationaryResidenceThreshold R) ≤
      R ^ (-Real.log (Real.log R)) / 2 := by
  let t := stationaryResidenceThreshold R
  have ht : 0 ≤ t := sq_nonneg _
  have hR₀ : 0 < R := by linarith
  have ht₀ : R ^ (-6 : ℝ) * t ≤ R ^ (-2 : ℝ) * t :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) ht
  have hsmall : Real.sqrt (R ^ (-2 : ℝ) * t) ≤ Real.sqrt t / 2 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt ht, show (2 : ℝ)^2 = 4 by norm_num, div_eq_mul_inv, mul_comm t]
    apply mul_le_mul_of_nonneg_right _ ht
    rw [Real.rpow_neg hR₀.le, Real.rpow_two]
    exact (inv_le_inv₀ (sq_pos_of_pos hR₀) (by norm_num)).mpr (by nlinarith only [hR, sq_nonneg (R-2)])
  have hsqrt : Real.sqrt t = R ^ (-Real.log (Real.log R)) / 2 :=
    Real.sqrt_sq (div_nonneg (Real.rpow_nonneg hR₀.le _) (by norm_num))
  exact (add_le_add ((Real.sqrt_le_sqrt ht₀).trans hsmall) hsmall).trans
    (by rw [hsqrt]; ring_nf; rfl)

set_option maxHeartbeats 800000 in
/-- With the original basis among the tested rows, a mixer passing both
first-hit tests supplies the actual earlier terminal decomposition of
the physical opening. The cutoff is the chosen visit, and its
logarithmic drain is the one in the opening constructor. -/
theorem eventually_openingTerminal_of_firstHitMenu_uniform
    {c : Constants} {x : Realized c}
    (Cmax x₀ K : ℝ) (hx : 0 < x₀) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ (d : Mesh l.val), d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ K →
      ∀ (A : Allocation d) (root : UpperLevel (d := d) (QG.Canonical.BH.IdleLaw.entry d B)),
        root.val = QG.Canonical.BH.IdleLaw.entry d B →
      ∀ (G G' : StationaryContactData d) (E : ExteriorFallbackMargins d),
      d.C * Real.sqrt (length₂ l.val) < d.x₀ * l.val.2.1 →
      ∀ (N : ℕ), N + 1 ≤ root.val →
      ∀ (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) (QG.Canonical.BH.IdleLaw.entry d B), m.val ∈ J)
        (z : MixerTuple (fun j : J => dimension d j.val)),
        (∀ j : J, G'.mix j.val = (z j).val) →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι]
        (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        (∀ i : Fin (dimension d root.val), ∃ j, rows j = ket i) →
        logicalMenuError x B.H A root (F := F) G E J hJ rows z ≤
          r l.val.1 ^ (-6 : ℝ) * stationaryResidenceThreshold (r l.val.1) →
        survivalMenuError A root (F := F) G E N J hJ rows z ≤
          r l.val.1 ^ (-2 : ℝ) * stationaryResidenceThreshold (r l.val.1) →
        ∃ T : Terminal B G' A E, T.cutoff = N + 1 := by
  filter_upwards [eventually_terminalMargins_uniform (x := x) K,
    StationaryUpperResidence.eventually_entry_cutoff_growth_uniform x Cmax x₀ hx
      (ε := 1) (by norm_num)] with j hmargin hentry w f J F B l hl d hCd hxd hK A root hr G G' E
    hsep N hN J hJ z hmix ι instFintype instNonempty rows hbasis hfirst hsurv
  obtain ⟨hR, hlog, hmass, hcompare, hret, hp⟩ := hmargin B l hl
  have hR₁ : 1 ≤ r l.val.1 := (by norm_num : (1 : ℝ) ≤ 2).trans hR
  have hslots : Real.sqrt (((N+1 : ℕ) : ℝ) + 1) ≤ r l.val.1 ^ (2 : ℝ) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    have hN' : (((N+1)+1 : ℕ) : ℝ) ≤ ((QG.Canonical.BH.IdleLaw.entry d B+1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hr ▸ hN)
    calc
      _ ≤ ((QG.Canonical.BH.IdleLaw.entry d B+1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hN'
      _ ≤ r l.val.1 ^ (2+1 : ℝ) := by simpa only [hl] using hentry B l hl d hCd hxd
      _ ≤ (r l.val.1 ^ (2 : ℝ))^2 := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num)
  have h := bare_terminalCutoff_of_firstHitMenu x B.H A root G G' E hsep N
    (hN.trans (Nat.le_succ _)) hslots J hJ z hmix rows hbasis
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) hfirst hsurv
    (bare_firstHit_price hR)
  rw [hr] at h
  exact ⟨⟨N+1, K, 2, hK, hR, hlog, hmass, hcompare, hret, hp, h⟩, rfl⟩

/-- First-hit terminal on the specified physical system. -/
theorem eventually_openingTerminal_of_firstHitMenu
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J₀ : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J₀ F}
    (Cmax x₀ K : ℝ) (hx : 0 < x₀) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ (d : Mesh l.val), d.C ≤ Cmax → x₀ ≤ d.x₀ → 1 + d.A * d.C^2 / 2 ≤ K →
      ∀ (A : Allocation d) (root : UpperLevel (d := d) (QG.Canonical.BH.IdleLaw.entry d B)),
        root.val = QG.Canonical.BH.IdleLaw.entry d B →
      ∀ (G G' : StationaryContactData d) (E : ExteriorFallbackMargins d),
      d.C * Real.sqrt (length₂ l.val) < d.x₀ * l.val.2.1 →
      ∀ (N : ℕ), N + 1 ≤ root.val →
      ∀ (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) (QG.Canonical.BH.IdleLaw.entry d B), m.val ∈ J)
        (z : MixerTuple (fun j : J => dimension d j.val)),
        (∀ j : J, G'.mix j.val = (z j).val) →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι]
        (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))),
        (∀ i : Fin (dimension d root.val), ∃ j, rows j = ket i) →
        logicalMenuError x B.H A root (F := F) G E J hJ rows z ≤
          r l.val.1 ^ (-6 : ℝ) * stationaryResidenceThreshold (r l.val.1) →
        survivalMenuError A root (F := F) G E N J hJ rows z ≤
          r l.val.1 ^ (-2 : ℝ) * stationaryResidenceThreshold (r l.val.1) →
        ∃ T : Terminal B G' A E, T.cutoff = N + 1 :=
  (eventually_openingTerminal_of_firstHitMenu_uniform (x := x) Cmax x₀ K hx).mono fun _ h => h B

end QG.Scalar.Microscopic.PhysicalStationaryOpening
