import QG.Scalar.Scattering.Radial.SoftRadialInsert
import QG.Scalar.Scattering.Radial.FastDirectError

/-! The physical difference of the two signed derivatives. The dates
are independent and the normalization agrees with transition. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private fastDirect_norm_div_sub from QG.Scalar.Scattering.Radial.FastDirectError

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Canonical.LogMass.Cutoff} {d : Canonical.ActiveBands.Data} {B : ℝ}

def datedInsertion (L : Canonical.RadialGroup.Flow x) (t : Dates) (X Y : x.H.E) : ℂ :=
  let e (s : ℝ) := ⟪x.F.free s Y, deriv (fun r => L.run r (x.F.free s X)) 0⟫_ℂ
  (e t.incoming - e t.outgoing) / Complex.I

theorem datedInsertion_halves {L : Canonical.RadialGroup.Flow x} {t : Dates}
    {X Y g f : x.H.E} {ε : ℝ} {a b : ℂ}
    (hg : HasDerivAt (fun r => L.run r (x.F.free t.incoming X)) g 0)
    (hf : HasDerivAt (fun r => L.run r (x.F.free t.outgoing X)) f 0)
    (hi : ‖⟪x.F.free t.incoming Y,g⟫_ℂ / a + -Complex.I/2 * b‖ < ε/2)
    (ho : ‖⟪x.F.free t.outgoing Y,f⟫_ℂ / a + Complex.I/2 * b‖ < ε/2) :
    ‖datedInsertion L t X Y / a - b‖ < ε := by
  dsimp only [datedInsertion]
  rw [hg.deriv,hf.deriv,div_right_comm,fastDirect_norm_div_sub,sub_div]
  let u := ⟪x.F.free t.incoming Y,g⟫_ℂ / a
  let v := ⟪x.F.free t.outgoing Y,f⟫_ℂ / a
  rw [show u - v - Complex.I * b =
    (u + -Complex.I/2 * b) - (v + Complex.I/2 * b) by ring]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add hi ho).trans_eq (add_halves ε))

/-- The ΔX₅ term in the two-date marked row, divided by i and a³.
It gives the stationary part of the prediction at every fast pair of dates. -/
theorem softRadial_difference (D : Canonical.LowerClock.Data p A ϑ d B)
    (hA : A.Rs ≤ 1/2) {U V : Set (Shell 2)} (h : Hard U V)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U)
    {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v,
      supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
        ‖datedInsertion D.insert (t n) (p.trial (a n) u) (p.inject 3 (softPacket (a n) v)) /
          ((a n ^ 3 : ℝ) : ℂ) - softRead v (formed c (a n) none u)‖ < ε := by
  obtain ⟨hi,ho⟩ := fastDates_both ht
  have hin := softRadial_insert_limit D hA h hF hr hR ht.1 false
    (t := fun n => (t n).incoming) hi (half_pos hε)
  have hout := softRadial_insert_limit D hA h hF hr hR ht.1 true
    (t := fun n => (t n).outgoing) ho (half_pos hε)
  filter_upwards [hin,hout] with n hn hm u hu v hv hv₁
  obtain ⟨_,_,hg,_,_,hin'⟩ := hn u hu v hv hv₁
  obtain ⟨_,_,hf,_,_,hout'⟩ := hm u hu v hv hv₁
  exact datedInsertion_halves hg hf hin' hout'

end QG.Scalar.Scattering
