import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryProduct
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactEnergy
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridPhase
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalWalk
import QG.Spectral.Atoms
import QG.Oscillator.Dynamics

/-! The literal rounded field spectral atom of an ordinary history and
its inserted partner at the occupied chronological slot. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts QG.Recognition QG.Boson
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private gridPair_wave gridForward_nat_mul from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridPhase
open private gridAmplitude_valid gridForward_add gridForward_sum from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
open private forward_neg_conj from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactEnergy

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
variable {D : PartnerFrame.Data s μ} (P : PartnerPorts.Data x H F d D)

private theorem wordOverlap_grid (hs : 0 < spacing s) (slot : ℤ) (ν : IdleLaw.Word) (t : ℝ) (f : Amp) :
    wordOverlap c H d slot ν (gridAmplitude c s t f) =
      forward 1 t (IdleLaw.mass s (index ν)) * wordOverlap c H d slot ν f := by
  have hh : IdleLaw.mass s (index ν) = ∑ i ∈ ν.support, (ν i : ℝ) * IdleLaw.mass s i.2 := by
    simp only [index, Finsupp.sum, IdleLaw.mass, Nat.cast_sum, Finset.sum_mul, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [wordOverlap, Finsupp.prod, gridPair_wave d hs H, mul_pow, mul_div_assoc,
    Finset.prod_mul_distrib, hh, gridForward_sum, gridForward_nat_mul]

private theorem signedOverlap_grid (slot : ℤ) (j : D.Index) {ν : IdleLaw.Word}
    (hν : ν ∈ (P.angle j.1).support) (t : ℝ) (f : Amp) :
    signedOverlap P.layout c H d slot j.2 ν (gridAmplitude c s t f) =
      forward 1 (-t) d.partner * signedOverlap P.layout c H d slot j.2 ν f := by
  have hp (σ : Equiv.Perm (Fin 3)) : mass s (index (P.layout.encode j.2 ν σ)) = d.partner := by
    apply P.price
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨ν,hν,Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩⟩⟩
  simp only [signedOverlap, wordOverlap_grid P.spacingPositive, hp, map_mul, ← forward_neg_conj]
  split
  · rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rfl

private theorem packet_read_grid (slot : ℤ) (j : D.Index) (t : ℝ) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec (gridAmplitude c s t f), P.packet slot j⟫_ℂ =
      forward 1 (-t) d.partner * ⟪x.F.expVec f, P.packet slot j⟫_ℂ := by
  rw [P.expansion slot j _ (gridAmplitude_valid t hf), P.expansion slot j _ hf,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν hν => by rw [signedOverlap_grid P slot j hν]; ring

private theorem history_read_grid (N : ℕ) (u : ℕ → VisitSlotWord) (hs : 0 < spacing s)
    (t : ℝ) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec (gridAmplitude c s t f), physicalHistory x H d hs N u⟫_ℂ =
      forward 1 (-t) (∑ k ∈ Finset.range N, IdleLaw.mass s (index (u k).val)) *
        ⟪x.F.expVec f, physicalHistory x H d hs N u⟫_ℂ := by
  rw [physicalHistory_coherent _ _ _ _ _ _ _ (gridAmplitude_valid t hf),
    physicalHistory_coherent _ _ _ _ _ _ _ hf]
  simp only [PartnerHistory.ordinaryOverlap, wordOverlap_grid hs, map_mul, ← forward_neg_conj,
    Finset.prod_mul_distrib, gridForward_sum]

variable {K : Hilbert} (J : Split x.H x.H K) (N : ℕ) (u : ℕ → VisitSlotWord)
variable (hu : ∀ k < N, PartnerWalk.disjointLines P (u k).val)

include hu in
/-- The packet contributes its single reserve price, independent of its
crossing index or angular and sign row, to the exact field grid phase. -/
theorem physicalPartnerHistory_grid_phase (a : ℕ) (j : D.Index) (t : ℝ) :
    (gridFieldEnergy x s).bounded (forward 1 t)
      (physicalPartnerHistory P J P.spacingPositive N u a j) =
      forward 1 t (PartnerHistory.price d N (fun k => (u k).val)) •
        physicalPartnerHistory P J P.spacingPositive N u a j := by
  have htotal : Total (fun f : ValidAmp => x.F.expVec f) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  apply eqByTotal htotal
  rintro ⟨f,hf⟩
  change ⟪x.F.expVec f, (gridFieldEnergy x s).bounded (forward 1 t)
      (physicalPartnerHistory P J P.spacingPositive N u a j)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, boundedAdj _ (forwardBB 1 t)]
  have hforward : star (forward 1 t) = forward 1 (-t) := funext fun e => (forward_neg_conj t e).symm
  rw [hforward, gridFieldEnergy_exp x (-t) hf, inner_smul_right,
    physicalPartnerHistory_product P J P.spacingPositive N u hu a j _ (gridAmplitude_valid _ hf),
    physicalPartnerHistory_product P J P.spacingPositive N u hu a j _ hf,
    history_read_grid N u P.spacingPositive (-t) f hf, packet_read_grid P (-(a : ℤ)) j (-t) f hf,
    neg_neg, PartnerHistory.price, gridForward_add]
  ring

private theorem phase_eigenProjection {L : Hilbert} (E : Spectrum L) (p : ℝ) (v : L.E)
    (phase : ∀ t, E.bounded (forward 1 t) v = forward 1 t p • v) : E.P {p} v = v := by
  let U (t : ℝ) := QG.Oscillator.waitUnitary 1 E (-t)
  have hU : Stone E U := by
    apply stoneOfGroup
    intro t w
    change E.bounded (forward 1 (-t)) w = E.bounded (wave t) w
    rw [waveForward one_pos, mul_one]
  have htraj : (fun t => U t v) = fun t => Recognition.wave t p • v := by
    funext t
    change E.bounded (forward 1 (-t)) v = _
    rw [phase, waveForward one_pos, mul_one]
  apply (QG.Spectral.eigenProjection E p v).mp
  apply ((hU.2 v (p • v))).mp
  rw [htraj]
  have h := (((((hasDerivAt_id' (0 : ℝ)).mul_const p).ofReal_comp).const_mul Complex.I).cexp).smul_const v
  change HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ↑(t * p)) • v)
    (Complex.I • p • v) 0
  rw [← Complex.coe_smul, ← mul_smul]
  convert h using 1
  simp

include hu in
theorem physicalPartnerHistory_grid_atom (a : ℕ) (j : D.Index) :
    (gridFieldEnergy x s).P {PartnerHistory.price d N (fun k => (u k).val)}
      (physicalPartnerHistory P J P.spacingPositive N u a j) =
        physicalPartnerHistory P J P.spacingPositive N u a j :=
  phase_eigenProjection _ _ _ (physicalPartnerHistory_grid_phase P J N u hu a j)

end QG.Scalar.Microscopic
