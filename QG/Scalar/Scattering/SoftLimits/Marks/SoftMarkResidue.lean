import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkInverse
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketBounds
import QG.Scalar.Scattering.PhaseSpace.SpectatorSupport
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg
import QG.Scalar.Scattering.Collision.Angular.PacketNorm

/-! The two-vertex coefficient on separated pairs sees no singleton
residue. The restored ordered packets keep the original joint support. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private cartesian_leg_le_of_supported from QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketBounds

def datedSecond {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : ℕ → E) : ℂ :=
  ⟪v 0,u 2⟫_ℂ + ⟪v 1,u 1⟫_ℂ + ⟪v 2,u 0⟫_ℂ

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {Γ : Fin 2 → Spectrum x.H} {L r : ℝ} {n : ℕ}

theorem softMark_supported {P : Set (Shell n)} {u : Sector n} (hu : supported P u)
    (ho : Ordered (cartesian c u)) :
    supported {q | c.hbar • q ∈ P} (cartesian c u) := by
  refine ⟨ho,?_⟩
  have hs := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne'
  filter_upwards [hs.ae hu.2] with q hq h
  funext i
  simp only [cartesian,hq h,Pi.zero_apply,zero_div]

namespace DatedFlightColumns

theorem restored_closed_end (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Y : DatedResidueFamily z n L r) (i : EndKind n) (t : ℝ) {P : Set (Shell n)}
    (hP : IsCompact P) {u : Sector n} (hu : supported P u) (ho : Ordered (cartesian c u)) :
    let U := bareCoefficient D Γ Y i t u
    let X := cubicEnd D Γ Y i t u
    ∃ (I : Finset (Finset (Fin n))) (v : Finset (Fin n) → Sector n),
      (∀ J, supported {q | c.hbar • q ∈ P} (cartesian c (v J))) ∧
      (∀ k ≤ 1, X k = U k) ∧
      (∀ k ≤ 1, U (k+2) = X (k+2) + ∑ J ∈ I, bareCoefficient D Γ Y i t (v J) k) := by
  have hs := softMark_supported hu ho
  cases i with
  | none =>
    exact ⟨∅,fun _ => u,fun _ => hs,fun _ _ => rfl,
      fun _ _ => by rw [Finset.sum_empty,add_zero]; rfl⟩
  | some l =>
    obtain ⟨B,hB⟩ := hP.isBounded.exists_norm_le
    have hb := cartesian_leg_le_of_supported (c := c) hu
      (fun k hk j => (norm_le_pi_norm k j).trans (hB k hk))
    have hK : IsClosed {q : Shell n | c.hbar • q ∈ P} :=
      hP.isClosed.preimage (continuous_const_smul _)
    choose v hv hv' he using fun J => (Y l).restore_closed J ho hK
      (hs.2.mono fun _ h => not_imp_comm.mp h) hb
    refine ⟨Finset.univ.filter (fun J => J.card = 1),v,
      fun J => ⟨hv J,(hv' J).mono fun _ h => not_imp_comm.mp h⟩,
      fun k hk => (D l).cubic_low Γ (Y l) t u hk,?_⟩
    exact fun k hk => (D l).coefficient_residue Γ (Y l) t ho v hv he hk

private theorem disjoint_injections {P Q : Set (Shell 2)} (h : Hard P Q)
    {u v : Sector 2} (hu : supported {q | c.hbar • q ∈ P} (cartesian c u))
    (hv : supported {q | c.hbar • q ∈ Q} (cartesian c v)) :
    ⟪p.inject 2 v,p.inject 2 u⟫_ℂ = 0 := by
  rw [inject_inner p hv.1 hu.1,sectorInner]
  apply integral_eq_zero_of_ae
  filter_upwards [symmetrize_support hu,symmetrize_support hv] with q hq hq'
  by_cases hx : symmetrize (cartesian c u) q = 0
  · simp [hx]
  by_cases hy : symmetrize (cartesian c v) q = 0
  · simp [hy]
  exfalso
  have hu' : c.hbar • q ∈ permutedShellSet P := hq hx
  have hv' : c.hbar • q ∈ permutedShellSet Q := hq' hy
  exact hard_no_shared_leg le_rfl le_rfl (hard_permutedShellSet h) hu' hv' rfl 0 0 rfl

/-- At total weight two the two physical injection corrections vanish
separately, for arbitrary marked or free ends and arbitrary ordered spins. -/
theorem bare_second (D : ∀ j : Fin 2 → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (Y : DatedResidueFamily z 2 L r)
    (i j : EndKind 2) (t s : ℝ) (hF : x.F = S.fock c.hbar)
    {P Q : Set (Shell 2)} (h : Hard P Q) {u v : Sector 2}
    (hu : supported P u) (hv : supported Q v) :
    datedSecond (bareCoefficient D Γ Y i t u) (bareCoefficient D Γ Y j s v) =
      datedSecond (cubicEnd D Γ Y i t u) (cubicEnd D Γ Y j s v) := by
  obtain ⟨ho,ho'⟩ := hard_cartesian c h hu hv
  obtain ⟨I,b,hb,hx,hx'⟩ := restored_closed_end (Γ := Γ) D Y i t h.1 hu ho
  obtain ⟨J,d,hd,hy,hy'⟩ := restored_closed_end (Γ := Γ) D Y j s h.2.1 hv ho'
  have hleft (l) : ⟪p.inject 2 v,bareCoefficient D Γ Y i t (b l) 0⟫_ℂ = 0 := by
    rw [bare_zero D Γ Y i t hF (hb l).1]
    exact disjoint_injections h (hb l) (softMark_supported hv ho')
  have hright (l) : ⟪bareCoefficient D Γ Y j s (d l) 0,p.inject 2 u⟫_ℂ = 0 := by
    rw [bare_zero D Γ Y j s hF (hd l).1]
    exact disjoint_injections h (softMark_supported hu ho) (hd l)
  rw [datedSecond,datedSecond,hx 0 (by decide),hy 0 (by decide),hx 1 le_rfl,hy 1 le_rfl,
    hx' 0 (by decide),hy' 0 (by decide),bare_zero D Γ Y i t hF ho,bare_zero D Γ Y j s hF ho',
    inner_add_right,inner_add_left,inner_sum,sum_inner]
  simp only [hleft,hright,Finset.sum_const_zero,add_zero]

end DatedFlightColumns

end QG.Scalar.Scattering
