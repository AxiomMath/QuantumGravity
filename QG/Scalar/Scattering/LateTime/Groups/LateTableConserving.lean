import QG.Scalar.Scattering.LateTime.Groups.LateTableStep
import QG.Scalar.Scattering.LateTime.Groups.LatePrincipalPrice
import QG.Scalar.Scattering.LateTime.Groups.LateLoopPair
import QG.Scalar.Scattering.LateTime.Groups.LateReplacePair

/-! Conserving comparison of every step of the two polynomials.
The sum over angular bands has exactly the same degree price as
the actual step. The support law survives this whole sum. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.LateTable
open ScalarModel Canonical LogMass ActiveBands

open private liftSectors from QG.Scalar.Scattering.LowerClock.LiftCoreForm

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ} (T : LateTable p A ϑ d L B R)

def conserving (N : ℕ) (t : ℝ) (z : ↥(lateIndices L)) : Op x.H :=
  if z.val ∈ lateIndices N then
    ∑' j, (T.lift z.val.1 z.val.2.1 z.val.2.2 j).principal ϑ (width d j) N t
  else 0

theorem conserving_series (m l n N : ℕ) (t : ℝ) :
    let X := fun j => (T.lift m l n j).principal ϑ (width d j) N t
    Summable X ∧ ((m,l,n) ∈ lateIndices L → ‖∑' j, X j‖ ≤ R * B^(lateExcess (m,l,n)+2)) :=
  T.series m l n _ fun j => (T.lift m l n j).principal_norm ϑ (width d j) N t

theorem conserving_norm (hB : 0 < B) (hR : 0 ≤ R) (N : ℕ) (t : ℝ) (z : ↥(lateIndices L)) :
    ‖T.conserving N t z‖ ≤ R * B^(lateExcess z.val + 2) := by
  unfold conserving
  split
  · exact (T.conserving_series z.val.1 z.val.2.1 z.val.2.2 N t).2 z.property
  · rw [norm_zero]
    positivity

private theorem zero_transfer (k : ℕ) : LateTransfer x k 0 := by
  intro N P _ _ u _ n
  have hz : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul,liftSectors] using (liftSectors x).wave_smul n (0 : ℂ) (0 : x.H.E)
  exact hz.mono fun _ h hn => (hn h).elim

theorem transfer (N : ℕ) (t : ℝ) (z : ↥(lateIndices L)) :
    LateTransfer x (lateExcess z.val + 2 + 2) (T.conserving N t z) ∧
    LateTransfer x (lateExcess z.val + 2 + 2) (T.conserving N t z).adjoint := by
  unfold conserving
  split
  · rw [show lateExcess z.val + 2 + 2 = 2 + z.val.1 + (2 + z.val.2.1) by unfold lateExcess; omega]
    have hs := (T.conserving_series z.val.1 z.val.2.1 z.val.2.2 N t).1
    exact ⟨LateTransfer.tsum hs (fun j => (T.lift _ _ _ j).principal_transfer ϑ (width d j) N t),
      LateTransfer.adjoint_tsum hs
        (fun j => (T.lift _ _ _ j).principal_adjoint_transfer ϑ (width d j) N t)⟩
  · rw [map_zero]
    exact ⟨zero_transfer _,zero_transfer _⟩

theorem conserving_price (hB : B ∈ Ioc 0 1) (hR : 0 ≤ R) {r s : ℕ}
    {U : Set (Shell r)} {V : Set (Shell s)} (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard U V)
    {u : Sector r} {v : Sector s} (hu : supported U u) (hv : supported V v)
    {a : ℝ} (ha : 0 < a) (M : ℕ → ℕ) (t₀ t₁ : ℝ) {i j : ℕ} (hk : 2 ≤ i+j) :
    ‖⟪latePrefix (fun k => ∑ z, T.conserving (M k) t₁ z) j (p.trial a v),
      latePrefix (fun k => ∑ z, T.conserving (M k) t₀ z) i (p.trial a u)⟫_ℂ‖ ≤
      ((Fintype.card ↥(lateIndices L) : ℝ) * R)^(i+j) * B^(r+s) *
        ‖p.trial a u‖ * ‖p.trial a v‖ :=
  late_loop_pair p hr hs hard hu hv ha (fun z : ↥(lateIndices L) => lateExcess z.val + 2)
    (fun k : Fin i => T.conserving (M k.val) t₀) (fun k : Fin j => T.conserving (M k.val) t₁)
    hB hR (fun _ => T.conserving_norm hB.1 hR _ _) (fun _ => T.conserving_norm hB.1 hR _ _)
    (fun _ z => (T.transfer _ _ z).1) (fun _ z => (T.transfer _ _ z).2) hk

end QG.Scalar.Scattering.LateTable
