import QG.Scalar.Scattering.DatedPackets.DatedRestoredEnd
import QG.Scalar.Scattering.Clustering.DatedFirstOpposite
import QG.Scalar.Scattering.Trees.Expansion.DatedBareThree

/-! Each singleton residue term pairs a zero or first coefficient
with the opposite sector. Species orthogonality survives restoring the
inverse slot at the original scale, without any smoothness requirement
on the restored annular label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n k : ℕ} {j : Fin n → MarkKind} {Γ : Fin 2 → Spectrum x.H} {L r : ℝ}

variable {white : WhiteBasis} {a E R σ : ℝ} {cut : ShearCut} {D : RareGapCut}
    {b : ℕ} {B : Op x.H}

open DatedFlightColumns

namespace DatedActive

private theorem opposite_end (h : DatedActive p S T B cut D E r R a⁻¹)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    (C : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (C' : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (P : DatedResidueFamily z 2 (a*R)⁻¹ σ) (P' : DatedResidueFamily z 3 (a*R)⁻¹ σ)
    (i : EndKind 2) (j : EndKind 3) (t s : ℝ) {u : Sector 2} {v : Sector 3}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hsc : ScalarPair u) (hten : TensorTriple v) (hr : 0 < r) (hR : 0 < R)
    (hp : DatedBand r R (cartesian c u)) (hp' : DatedBand r R (cartesian c v)) :
    let U := bareCoefficient C Γ P i t (rescalePacket a u)
    let V := bareCoefficient C' Γ P' j s (rescalePacket a v)
    ⟪V 0,U 1⟫_ℂ = 0 ∧ ⟪V 1,U 0⟫_ℂ = 0 := by
  intro U V
  have ha := inv_pos.mp h.pos
  have h₀ : U 0 = p.trial a u := bare_zero _ _ _ _ _ hF (ordered_rescale c _ ha u hu)
  have h₀' : V 0 = p.trial a v := bare_zero _ _ _ _ _ hF (ordered_rescale c _ ha v hv)
  have he (i' j') := h.first_opposite hB hb hF (C i') (C' j') (P i') (P' j') t s
    hu hv hsc hten hr hR hp hp'
  rw [h₀,h₀']
  constructor
  · cases i with
    | none => simp [U,bareCoefficient]
    | some i' => exact (he i' (fun _ => .both)).1
  · cases j with
    | none => simp [V,bareCoefficient]
    | some j' => exact (he (fun _ => .both) j').2

set_option maxHeartbeats 900000 in
theorem third_eq (h : DatedActive p S T B cut D E r R a⁻¹)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    (hx : x.θ.boundary = (lateShear c).boundary S white) (ha : Assigned x f)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S white j g))
    (C : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (C' : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (P : DatedResidueFamily z 2 (a*R)⁻¹ σ) (P' : DatedResidueFamily z 3 (a*R)⁻¹ σ)
    (i : EndKind 2) (j : EndKind 3) (t s : ℝ) {u : Sector 2} {v : Sector 3}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hsc : ScalarPair u) (hten : TensorTriple v) (hr : 0 < r) (hR : 0 < R)
    (hp : DatedBand r R (cartesian c u)) (hp' : DatedBand r R (cartesian c v)) :
    let U := bareCoefficient C Γ P i t (rescalePacket a u)
    let V := bareCoefficient C' Γ P' j s (rescalePacket a v)
    let X := cubicEnd C Γ P i t (rescalePacket a u)
    let Y := cubicEnd C' Γ P' j s (rescalePacket a v)
    datedThird U V = datedThird X Y := by
  intro U V X Y
  have hpos := inv_pos.mp h.pos
  obtain ⟨I,u',hu',hX,hU⟩ :=
    restored_end (Γ := Γ) C hx ha hvac P i t hpos false hu hp
      (fun q s hn => (show allScalar s from by_contra fun hd => hn (hsc q s hd)))
  obtain ⟨J,v',hv',hY,hV⟩ :=
    restored_end (Γ := Γ) C' hx ha hvac P' j s hpos true hv hp'
      (fun q s hn d hd => hn (hten q s ⟨d,hd⟩))
  let U' := fun A => bareCoefficient C Γ P i t (rescalePacket a (u' A))
  let V' := fun A => bareCoefficient C' Γ P' j s (rescalePacket a (v' A))
  have h₁ (A) : ⟪V 0,U' A 1⟫_ℂ = 0 ∧ ⟪V 1,U' A 0⟫_ℂ = 0 := by
    obtain ⟨ho,hd,hs⟩ := hu' A
    have hsc' : ScalarPair (u' A) := fun q s hn => by_contra fun hne => hn (hs q s hne)
    exact h.opposite_end hB hb hF C C' P P' i j t s ho hv hsc' hten hr hR hd hp'
  have h₂ (A) : ⟪V' A 0,U 1⟫_ℂ = 0 ∧ ⟪V' A 1,U 0⟫_ℂ = 0 := by
    obtain ⟨ho,hd,hs⟩ := hv' A
    have hten' : TensorTriple (v' A) := by
      rintro q s ⟨d,he⟩
      exact by_contra fun hne => hs q s hne d he
    exact h.opposite_end hB hb hF C C' P P' i j t s hu ho hsc hten' hr hR hp hd
  have pairU (k : ℕ) (hk : k ≤ 1) (l : ℕ)
      (hzero : ∀ A, ⟪V l,U' A k⟫_ℂ = 0) : ⟪V l,U (k+2)⟫_ℂ = ⟪V l,X (k+2)⟫_ℂ := by
    have hd : U (k+2) = X (k+2) + ∑ A ∈ I, U' A k := hU k hk
    rw [hd,inner_add_right,inner_sum,Finset.sum_eq_zero (fun A _ => hzero A),add_zero]
  have pairV (k : ℕ) (hk : k ≤ 1) (l : ℕ)
      (hzero : ∀ A, ⟪V' A k,U l⟫_ℂ = 0) : ⟪V (k+2),U l⟫_ℂ = ⟪Y (k+2),U l⟫_ℂ := by
    have hd : V (k+2) = Y (k+2) + ∑ A ∈ J, V' A k := hV k hk
    rw [hd,inner_add_left,sum_inner,Finset.sum_eq_zero (fun A _ => hzero A),add_zero]
  have hx' : ∀ k ≤ 1, X k = U k := hX
  have hy' : ∀ k ≤ 1, Y k = V k := hY
  unfold datedThird
  rw [hx' 0 (by decide),hx' 1 le_rfl,hy' 0 (by decide),hy' 1 le_rfl]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (pairU 1 le_rfl 0 fun A => (h₁ A).1) (pairU 0 (by decide) 1 fun A => (h₁ A).2))
    (pairV 0 (by decide) 1 fun A => (h₂ A).1)) (pairV 1 le_rfl 0 fun A => (h₂ A).2)

end DatedActive

end QG.Scalar.Scattering
