import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularExplicitSeeds
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerTransmissionRapid

/-! Relative band room from the two occupied angular lines. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.ScalarModel.BH hiding count
open scoped Classical

namespace QG.Scalar.Microscopic.StoredAngularScaledBands

open StoredPartnerColumns (count)
open private usedWord_encode from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerTransmissionRapid
open private center_mem_partnerPort from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}

/-- The literal occupied word contains both angular-line frequencies. -/
theorem original_price_two_ports (P : QG.Canonical.BH.IdleLaw.Opening B s) :
    2 * (PartnerPorts.bandScale s / P.ports.C) ≤ P.d.partner := by
  obtain ⟨ν, hν⟩ := P.ports.usedNonempty
  obtain ⟨j, α, hα, σ, henc⟩ := usedWord_encode P.ports hν
  obtain ⟨l, _, i₀, i₁, hαread⟩ := P.ports.angleSupport j.1 α hα
  let L := P.ports.layout
  have hl (q : Fin 2) : L.angularLines q ∈ P.ports.lines := by
    apply P.ports.layoutLines j.2
    unfold PartnerPorts.Layout.lineList
    simp only [List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inl ⟨q, rfl⟩))
  have hport (q : Fin 2) : PartnerPorts.bandScale s / P.ports.C ≤ IdleLaw.mass s (L.angularLines q) :=
    (P.ports.bands _ (hl q) (center_mem_partnerPort (d := P.d) _)).1
  have hindex : L.angularLines 0 + L.angularLines 1 ≤ index ν := by
    rw [← henc, PartnerPorts.Layout.encode, hαread]
    simp only [index_add]
    have hs (z : Bin) : index (Finsupp.single z 1) = z.2 := by
      simp only [index, Finsupp.sum_single_index, mul_zero, mul_one]
    simp only [hs, L]
    omega
  rw [← P.ports.price ν hν]
  have hmass := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hindex) P.ports.spacingPositive.le
  simp only [IdleLaw.mass, Nat.cast_add, add_mul] at hmass hport ⊢
  linarith [hport 0, hport 1]

/-- The original strict bounds give a fixed relative collar in each
scalar sector. The lower edge uses both angular lines and the upper edge
uses the original design price. -/
theorem collar (P : QG.Canonical.BH.IdleLaw.Opening B s) {C : ℝ}
    (hports : 7 * P.ports.C < C) (hdesign : P.d.C < C) (odd : Bool) :
    Icc (P.d.partner/count odd/2) (2*(P.d.partner/count odd)) ⊆
      BodyPlacement.partnerBand s C := by
  let N : ℝ := count odd
  let e : ℝ := P.d.partner
  let h : ℝ := PartnerPorts.bandScale s
  have hN : 0 < N := by cases odd <;> norm_num [N, count]
  have hN₂ : 2 ≤ N := by cases odd <;> norm_num [N, count]
  have hN₇ : N ≤ 7 := by cases odd <;> norm_num [N, count]
  have hp : 0 < P.ports.C := zero_lt_one.trans P.ports.large
  have hC : 0 < C := (mul_pos (by norm_num) hp).trans hports
  have hh : 0 < h := by unfold h PartnerPorts.bandScale r; positivity
  have he : 0 < e := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hu : e ≤ P.d.C * h := P.d.allowed.2.2.2.2.2.2.2.2.2
  have hl : 2*(h/P.ports.C) ≤ e := original_price_two_ports P
  have hNp : N * P.ports.C ≤ C :=
    (mul_le_mul_of_nonneg_right hN₇ hp.le).trans hports.le
  have hlo : h/C ≤ e/N/2 := by
    calc
      h/C ≤ h/(N*P.ports.C) := div_le_div_of_nonneg_left hh.le (mul_pos hN hp) hNp
      _ = (2*(h/P.ports.C))/N/2 := by field_simp
      _ ≤ e/N/2 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hl hN.le) (by norm_num)
  have hhi : 2*(e/N) ≤ C*h := by
    calc
      2*(e/N) = e*(2/N) := by ring
      _ ≤ e := mul_le_of_le_one_right he.le ((div_le_iff₀ hN).mpr (by simpa using hN₂))
      _ ≤ P.d.C*h := hu
      _ ≤ C*h := mul_le_mul_of_nonneg_right hdesign.le hh.le
  exact fun _ hv => ⟨hlo.trans hv.1, hv.2.trans hhi⟩

/-- One fixed dimensionless perturbation works at every original opening
with the same strict band hypotheses. -/
theorem seed_collar (P : QG.Canonical.BH.IdleLaw.Opening B s) {C : ℝ}
    (hports : 7 * P.ports.C < C) (hdesign : P.d.C < C) (odd : Bool) :
    ∀ i, frequency c (StoredAngularExplicitSeeds.physicalSeed c P.d.partner odd (1/10000) i) ∈
      BodyPlacement.partnerBand s C := by
  intro i
  have he : 0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hN : 0 < (count odd : ℝ) := by cases odd <;> norm_num [StoredPartnerColumns.count]
  have hq := div_pos he hN
  have h := abs_le.mp (StoredAngularExplicitSeeds.physicalSeed_frequency c he
    (by norm_num : (0 : ℝ) ≤ 1/10000) le_rfl i)
  apply collar P hports hdesign odd
  exact ⟨by linarith only [h.1, hq], by linarith only [h.2, hq]⟩

end QG.Scalar.Microscopic.StoredAngularScaledBands
