import QG.Scalar.Scattering.LateTime.Groups.LateExternal
import QG.Scalar.Scattering.LateTime.Groups.LateHardSign
import QG.Scalar.Scattering.LowerClock.LowerClockBareEnds

/-! The full active vertex on a pair of dilated hard trials, summed
over precisely the lower-clock bands. All masses, widths and times
are physical. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

variable {c : Constants} {x : Realized c} {r s : ℕ}

private theorem late_bare_sum (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) {P : Set (Shell r)} {Q : Set (Shell s)} (hard : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
      Ordered (cartesian c u) → Ordered (cartesian c v) →
      let f := fun (K : KernelRS r s) => RadialForms.lifted x (RadialForms.entry p K) 0
        (p.trial a u) (p.trial a v)
      HasSum (fun j => f (ActiveBands.block d A c j r s)) (f (prescribedBlock A c true r s)) := by
  obtain ⟨B,hB,hEnv⟩ := lowerClock_bareEnvelope p A d hA hS hrows
  obtain ⟨δ,hδ,hp,hq,_⟩ := hard.2.2
  filter_upwards [fastTrial_free_cut p hr hard.1 hδ (fun k hk => (hp k hk).1) hB,
    fastTrial_free_cut p hs hard.2.1 hδ (fun k hk => (hq k hk).1) hB] with a hU hV
  intro u v hu hv huo hvo f
  let L := max r s
  have he := hEnv B ⟨hB,le_rfl⟩ L (p.trial a u) (p.trial a v) r s 0 hr hs
  have huc := ((hU u hu huo 0).2.2 L (le_max_left _ _)).2
  have hvc := ((hV v hv hvo 0).2.2 L (le_max_right _ _)).2
  rw [lowerClock_free_zero] at huc hvc
  change LowerClock.cut x B L (p.trial a u) = p.trial a u at huc
  change LowerClock.cut x B L (p.trial a v) = p.trial a v at hvc
  rw [huc,hvc] at he
  exact lowerClock_bareLift_hasSum p A d hr hs _ _ (activeBands_offPairPoles p r s hr hs) he

private theorem late_sum_error {f g : ℕ → ℂ} {D : ℕ → ℝ} {z : ℂ} {M : ℝ}
    (hg : HasSum g z) (hD : Summable D) (h : ∀ j, ‖f j - g j‖ ≤ D j * M) :
    ∃ y, HasSum f y ∧ ‖y-z‖ ≤ (∑' j, D j) * M := by
  have hs := hD.mul_right M
  have ht : Summable (fun j => ‖f j - g j‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) h
  let e := ∑' j, (f j - g j)
  have he : HasSum (fun j => f j - g j) e := ht.of_norm.hasSum
  refine ⟨e+z,(he.add hg).congr_fun fun j => (sub_add_cancel _ _).symm,?_⟩
  rw [add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm ht).trans
    ((ht.tsum_le_tsum h hs).trans_eq (hD.hasSum.mul_right M).tsum_eq)

/-- At every arity the signed one-vertex answer holds at both dates,
uniformly over the hard smooth families, with exponent eight independent
of the arity. No angular or radial remainder is assumed. -/
theorem late_hard_full_vertex (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) {P : Set (Shell r)} {Q : Set (Shell s)}
    {F : Set (Sector r)} {G : Set (Sector s)}
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| →
      let U := p.trial a u
      let V := p.trial a v
      let σ := if 0 < t then Complex.I else -Complex.I
      ∃ y, HasSum (fun j => RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d j))
          (ActiveBands.block d A c j r s)) 0 (x.F.free t U) (x.F.free t V)) y ∧
        ‖y - (-σ/2) * RadialForms.lifted x
          (RadialForms.entry p (prescribedBlock A c true r s)) 0 U V‖ ≤ C / (a^8 * N) := by
  obtain ⟨m,rfl⟩ : ∃ m, r = 2+m := ⟨r-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, s = 2+l := ⟨s-2,by omega⟩
  obtain ⟨B,hB,h⟩ := late_lifts p A d hA hS hrows
  obtain ⟨H,hH⟩ := h B ⟨hB,le_rfl⟩ m l 0
  obtain ⟨δ,hδ,hp,hq,_⟩ := hard.2.2
  obtain ⟨C,hC,he⟩ := late_external p ϑ hB hard.1 hard.2.1 hδ hδ hp hq hF hG
  obtain ⟨D,hD,hsgn⟩ := late_hard_sign p A d ϑ hB hard hF hG
  let R := ∑' j, (H j).price
  have hR : 0 ≤ R := tsum_nonneg (fun j => (H j).nonneg)
  refine ⟨R * (C+D),by positivity,?_⟩
  filter_upwards [he,hsgn,late_bare_sum p A d hA hS hrows hr hs hard] with a ha hsign hsum
  intro u hu v hv t N hN ht U V σ
  have hbare := hsum u v (hF.1 u hu).1 (hG.1 v hv).1 (hF.1 u hu).2.1 (hG.1 v hv).2.1
  rw [mul_div_assoc]
  apply late_sum_error (hbare.mul_left (-σ/2)) hH
  intro j
  have h₁ := ha u hu v hv t N hN ht _ (ActiveBands.width_bounds d j) (H j)
  have h₂ := hsign u hu v hv t N hN ht j (H j)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

end QG.Scalar.Scattering
