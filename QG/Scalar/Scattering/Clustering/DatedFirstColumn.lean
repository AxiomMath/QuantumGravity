import QG.Scalar.Scattering.DatedPackets.DatedActive
import QG.Scalar.Scattering.DatedPackets.DatedComoving
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading
import QG.Scalar.Scattering.Gram

/-! One bounded representative in the original ordered Cartesian norm
for a fixed scale, date and occupation. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T B : Op x.H}
    {n : ℕ} {j : Fin n → MarkKind} {Γ : Fin 2 → Spectrum x.H}
    {cut : ShearCut} {D : RareGapCut} {b : ℕ} {E r R L M ρ : ℝ}

open private rescale_packet_linear from QG.Scalar.Scattering.Products.OrderedPacketLinear

namespace DatedFlightColumns

/-- Pull the column back to fixed momenta and divide by the scale L⁻¹. -/
def scaledFirst (C : DatedFlightColumns z S T j) (B : Op x.H)
    (P : DatedResidueMaps z j M ρ) (L t : ℝ) (m : ℕ) (u : Sector n) : x.H.E :=
  let v := rescalePacket L⁻¹ u
  (L : ℂ) • (S.scaling L).symm (orderedCount S m
    (x.F.free (-t) (C.C 1 t (P.forward.act v) + B (x.F.free t (p.inject n v)))))

theorem scaledFirst_linear (C : DatedFlightColumns z S T j) (B : Op x.H)
    (P : DatedResidueMaps z j M ρ) (hL : 0 < L) (t : ℝ) (m : ℕ)
    {u v : Sector n} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (a : ℂ) :
    C.scaledFirst B P L t m (a • u + v) =
      a • C.scaledFirst B P L t m u + C.scaledFirst B P L t m v := by
  have hu' := ordered_rescale c _ (inv_pos.mpr hL) u hu
  have hv' := ordered_rescale c _ (inv_pos.mpr hL) v hv
  let F := P.forward
  have hU := F.ordered _ hu'
  have hV := F.ordered _ hv'
  have hSum := C.congr 1 t (F.ordered _ (ordered_packet_linear c hu' hv' a))
    (ordered_packet_linear c hU hV a) (F.linear _ _ hu' hv' a)
  dsimp only [scaledFirst]
  rw [rescale_packet_linear, hSum, C.linear 1 t _ _ hU hV a, ordered_inject_linear p hu' hv' a]
  simp only [map_add, map_smul, smul_add]
  module

theorem scaledFirst_bound (C : DatedFlightColumns z S T j) (B : Op x.H)
    (P : DatedResidueMaps z j M ρ) (hL : 0 < L) (t : ℝ) (m : ℕ) :
    ∃ K : ℝ, ∀ u, Ordered (cartesian c u) →
      ‖C.scaledFirst B P L t m u‖ ≤ K * normSector (cartesian c u) := by
  refine ⟨‖(L : ℂ)‖ * ‖orderedCount S m‖ * (|C.price 1| * 2^n + ‖B‖),?_⟩
  intro u hu
  let v := rescalePacket L⁻¹ u
  have hv := ordered_rescale c _ (inv_pos.mpr hL) u hu
  have he := ordered_rescale_norm c u (inv_pos.mpr hL)
  have hC : ‖C.C 1 t (P.forward.act v)‖ ≤ |C.price 1| * 2^n * normSector (cartesian c u) := by
    rw [mul_assoc, ← he]
    exact (C.bound 1 t _ (P.forward.ordered _ hv)).trans
      (mul_le_mul (le_abs_self _) (P.forward.bound _ hv) (Real.sqrt_nonneg _) (abs_nonneg _))
  have hB : ‖B (x.F.free t (p.inject n v))‖ ≤ ‖B‖ * normSector (cartesian c u) := by
    refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [free_norm]
    exact (inject_norm_le_normSector p hv).trans_eq he
  unfold scaledFirst
  rw [norm_smul, LinearIsometryEquiv.norm_map, mul_assoc, mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [free_norm]
  exact (norm_add_le _ _).trans (add_le_add hC hB)

end DatedFlightColumns

theorem DatedGapSum.scaledFirst (hB : DatedGapSum x S Γ b E B)
    (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (hF : x.F = S.fock c.hbar) (hn : 1 ≤ n) (hb : n ≤ 2+b)
    (hL : 0 < L) (t : ℝ) (m : ℕ) {u : Sector n} (hu : Ordered (cartesian c u))
    (he : boundedEnergy x E (p.inject n (rescalePacket L⁻¹ u))) :
    C.scaledFirst B P L t m u =
      (L : ℂ) • (S.scaling L).symm
        (orderedCount S m (C.coefficient Γ P t (rescalePacket L⁻¹ u) 1)) := by
  rw [hB.first C P hn hb hF t (ordered_rescale c _ (inv_pos.mpr hL) u hu) he]
  rfl

end QG.Scalar.Scattering
