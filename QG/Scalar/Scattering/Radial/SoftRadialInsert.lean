import QG.Scalar.Scattering.Radial.SoftRadialSeries
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFreeSplice
import QG.Scalar.Scattering.Radial.SoftAngularEntry
import QG.Scalar.Scattering.Shifts.HardShiftDomain
import QG.Scalar.Scattering.PairComparison.PairLossSupport

/-! The marked insertion at either sign of the physical date. The ordered
test only has essential support in the observation window. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private softPacket_pullback softDilation_symm_qmp from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Canonical.LogMass.Cutoff} {d : Canonical.ActiveBands.Data} {B : ℝ}
  {U V : Set (Shell 2)} {F : Set (Sector 2)} {r R : ℝ}

theorem softTest_supported (c : Constants) {m : ℕ} {Q : Set (Shell m)} {v : Sector m}
    (hv : supported Q v) :
    ∃ w, v =ᵐ[volume] w ∧ supported Q w ∧ (∀ k ∉ Q, ∀ j, w k j = 0) ∧
      normSector (cartesian c w) = normSector (cartesian c v) := by
  let w := Q.indicator v
  have he : v =ᵐ[volume] w := by
    filter_upwards [hv.2] with k hk
    by_cases hm : k ∈ Q
    · exact (indicator_of_mem hm v).symm
    exact (hk hm).trans (indicator_of_notMem hm v).symm
  have hz (k) (hk : k ∉ Q) : w k = 0 := indicator_of_notMem hk v
  refine ⟨w,he,⟨ordered_of_ae_eq hv.1 he,ae_of_all _ hz⟩,fun k hk j => congrFun (hz k hk) j,?_⟩
  have hc := hardShift_cartesian_congr c he
  rw [normSector,normSector,Boson.sectorInner_congr hc hc]

theorem softTest_inject (p : Packets x) {m : ℕ} {v w : Sector m}
    (hv : Ordered (cartesian c v)) (he : v =ᵐ[volume] w) :
    p.inject m v = p.inject m w := by
  have hc := hardShift_cartesian_congr c he
  have hw := ordered_of_ae_eq hv hc
  apply wave_extensionality x.F
  intro l
  by_cases hl : m = l
  · subst l
    exact (p.same m v hv).trans ((symmetrize_ae_congr hc).trans (p.same m w hw).symm)
  exact (p.others m v hv l hl).trans (p.others m w hw l hl).symm

private theorem softRadial_divide {y e z b : ℂ} {a ε : ℝ} (ha : 0 < a)
    (hz : ‖z‖ = 1) (hy : ‖y + z/2 * e‖ < ε/2 * a^3)
    (he : ‖e / ((a^3 : ℝ) : ℂ) - b‖ < ε) :
    ‖y / ((a^3 : ℝ) : ℂ) + z/2 * b‖ < ε := by
  have hy' : ‖(y + z/2 * e) / ((a^3 : ℝ) : ℂ)‖ < ε/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (pow_pos ha 3).le,
      div_lt_iff₀ (pow_pos ha 3)]
    exact hy
  have he' : ‖z/2 * (e / ((a^3 : ℝ) : ℂ) - b)‖ < ε/2 := by
    rw [norm_mul,norm_div,hz,Complex.norm_ofNat]
    linarith
  calc
    _ = ‖(y + z/2 * e) / ((a^3 : ℝ) : ℂ) - z/2 * (e / ((a^3 : ℝ) : ℂ) - b)‖ := by
      congr 1
      ring
    _ ≤ _ := norm_sub_le _ _
    _ < _ := (add_lt_add hy' he').trans_eq (add_halves ε)

/-- The dated derivative paired against the full ordered unit ball
recovers the signed stationary half of the soft formation formula. -/
theorem softRadial_insert_limit (D : Canonical.LowerClock.Data p A ϑ d B)
    (hA : A.Rs ≤ 1/2) (h : Hard U V) (hF : SmoothPackets c F U)
    (hr : 0 < r) (hR : r < R) {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (out : Bool) (ht : Tendsto (fun n => a n * t n) atTop (times out))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v,
      supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
      let X := x.F.free (t n) (p.trial (a n) u)
      let Y := x.F.free (t n) (p.inject 3 (softPacket (a n) v))
      let σ := if out then Complex.I else -Complex.I
      ∃ g f, HasDerivAt (fun s => D.insert.run s X) g 0 ∧
        HasDerivAt (fun s => D.insert.run s Y) f 0 ∧ ⟪X,f⟫_ℂ = -conj ⟪Y,g⟫_ℂ ∧
        ‖⟪Y,g⟫_ℂ / ((a n ^ 3 : ℝ) : ℂ) + σ/2 * softRead v (formed c (a n) none u)‖ < ε := by
  let s (n : ℕ) := t n / c.hbar
  have hs : Tendsto (fun n => a n * s n) atTop (times out) := by
    simp only [s,← mul_div_assoc]
    cases out
    · exact (show Tendsto _ _ atBot from ht).atBot_div_const c.quantum
    · exact (show Tendsto _ _ atTop from ht).atTop_div_const c.quantum
  obtain ⟨hQ,⟨δ,hδ,hlegs⟩,hcone,_⟩ := softBand_data (R := R) h hr
  have hleg := fun k hk b => norm_pos_iff.mp (hδ.trans_le (hlegs k hk b))
  obtain ⟨_,hC,_,hB⟩ := softPoleImage_bound A c hA (softInput_enclosure h) hr (hr.trans hR)
  obtain ⟨_,_,hU⟩ := softAngularInput_smooth h.1 hF
  have hsum := softRadial_series p A hA d ϑ h hF hr R ha out hs (half_pos hε)
  filter_upwards [ha.eventually self_mem_nhdsWithin,ha.eventually hB,hsum,
    ha.eventually (softFree_splice D h hF hr R),
    softPoleImage_uniform hA h hF hr (hr.trans hR) ha hε] with n hn hb hseries hfree hlim
  intro u hu v hv hv₁ X Y σ
  have han : 0 < a n := hn
  obtain ⟨w,he,hw,hz,hnorm⟩ := softTest_supported c hv
  have ho := ordered_cartesian_supported c hQ hleg hw
  have hw₁ := hnorm.trans_le hv₁
  obtain ⟨y,hy,hprice⟩ := hseries u hu w hz ho hw₁
  obtain ⟨g,f,hg,hf,hg',hf'⟩ := hfree u hu w hw (t n) y hy
  have he' : softPacket (a n) v =ᵐ[volume] softPacket (a n) w := by
    rw [softPacket_pullback han,softPacket_pullback han]
    filter_upwards [(softDilation_symm_qmp han).ae he] with k hk
    simp only [hk]
  have hY := softTest_inject p
    (ordered_softPacket c han v (ordered_cartesian_supported c hQ hleg hv)) he'
  have hread : softRead v (formed c (a n) none u) = softRead w (formed c (a n) none u) := by
    apply integral_congr_ae
    filter_upwards [he] with k hk
    simp only [hk]
  unfold Y
  rw [hY,hread]
  refine ⟨g,f,hg,hf,by rw [hg']; exact hf',?_⟩
  rw [hg']
  obtain ⟨_,hentry⟩ := softAngular_entry p han hQ (fun k hk => (hcone k hk).1) hleg
    (measurable_prescribedBlock A c true) hC hb (hU _ hu) hw
  apply softRadial_divide han (show ‖σ‖ = 1 by cases out <;> simp [σ]) hprice
  rw [hentry]
  exact (hlim u hu).2 w hw hw₁

end QG.Scalar.Scattering
