import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBands
import QG.Scalar.Scattering.Shifts.SoftShiftLinear
import QG.Scalar.Scattering.DatedPackets.DatedGapFirst

/-! A single raising cannot connect either restored singleton
to the opposite injection, uniformly in the free date. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson
open private flight_count_inject from QG.Scalar.Scattering.DatedPackets.DatedGapFirst
open private softShift_countTwo_raise from QG.Scalar.Scattering.Shifts.SoftShiftLinear

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {Γ : Fin 2 → Spectrum x.H} {P Q : Set (Shell 2)} {B r L b : ℝ}

theorem softMark_injection_miss (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u : Sector 2, ∀ v : Sector 3,
      supported {k | c.hbar • k ∈ (fun q => a • q) '' P} (cartesian c u) →
      supported {k | c.hbar • k ∈ softMarkBand Q r R a} (cartesian c v) →
      ∀ t, ⟪p.inject 3 v,delayFreeConjugate x (hardShiftGatedRaising hB hb) t
        (p.inject 2 u)⟫_ℂ = 0 := by
  obtain ⟨D,hD,hband⟩ := softMark_bands c hard hr R
  obtain ⟨δ,hδ,hex⟩ := softShift_separated x hB hb hard hD
  filter_upwards [hex,hband δ hδ] with a ha h u v hu hv t
  have h₂ : x.F.number.P {2} (p.inject 2 u) = p.inject 2 u := by
    rw [hF]
    exact flight_count_inject p hF hu.1
  have h₁ := softMark_inject p hu h.1
  have h₃ := softMark_inject p hv h.2
  have he := ha (u := p.inject 2 u) (v := p.inject 3 v)
    (fun n => (h₁ n).mono fun _ hg hn => softMarkRegion_subset _ (hg hn))
    (fun n => (h₃ n).mono fun _ hg hn => softMarkRegion_subset _ (hg hn)) t t 1 0 (by decide)
  simpa only [pow_zero,pow_one,one_apply_eq_self,(softShift_countTwo_raise hB hb h₂ t).1] using he

namespace DatedFlightColumns

theorem bare_shifted (D : ∀ j : Fin 2 → MarkKind, DatedFlightColumns z S T j)
    (D' : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (Y : DatedResidueFamily z 2 L b)
    (Y' : DatedResidueFamily z 3 L b) (i : EndKind 2) (j : EndKind 3)
    (t s : ℝ) (hF : x.F = S.fock c.hbar)
    {U : Set (Shell 2)} {V : Set (Shell 3)} (hU : IsCompact U) (hV : IsCompact V)
    {u : Sector 2} {v : Sector 3} (hu : supported U u) (hv : supported V v)
    (ho : Ordered (cartesian c u)) (ho' : Ordered (cartesian c v))
    (J : Op x.H) (hJ : ∀ b : Sector 2, ∀ d : Sector 3,
      supported {q | c.hbar • q ∈ U} (cartesian c b) →
      supported {q | c.hbar • q ∈ V} (cartesian c d) →
      ⟪p.inject 3 d,J (p.inject 2 b)⟫_ℂ = 0) :
    datedSecond (fun k => J (bareCoefficient D Γ Y i t u k)) (bareCoefficient D' Γ Y' j s v) =
      datedSecond (fun k => J (cubicEnd D Γ Y i t u k)) (cubicEnd D' Γ Y' j s v) := by
  obtain ⟨I,b,hb,hx,hx'⟩ := restored_closed_end (Γ := Γ) D Y i t hU hu ho
  obtain ⟨K,d,hd,hy,hy'⟩ := restored_closed_end (Γ := Γ) D' Y' j s hV hv ho'
  have hleft (l) : ⟪p.inject 3 v,J (bareCoefficient D Γ Y i t (b l) 0)⟫_ℂ = 0 := by
    rw [bare_zero D Γ Y i t hF (hb l).1]
    exact hJ _ _ (hb l) (softMark_supported hv ho')
  have hright (l) : ⟪bareCoefficient D' Γ Y' j s (d l) 0,J (p.inject 2 u)⟫_ℂ = 0 := by
    rw [bare_zero D' Γ Y' j s hF (hd l).1]
    exact hJ _ _ (softMark_supported hu ho) (hd l)
  rw [datedSecond,datedSecond,hx 0 (by decide),hy 0 (by decide),hx 1 le_rfl,hy 1 le_rfl,
    hx' 0 (by decide),hy' 0 (by decide),bare_zero D Γ Y i t hF ho,bare_zero D' Γ Y' j s hF ho',
    map_add,map_sum,inner_add_right,inner_add_left,inner_sum,sum_inner]
  simp only [hleft,hright,Finset.sum_const_zero,add_zero]

end DatedFlightColumns

end QG.Scalar.Scattering
