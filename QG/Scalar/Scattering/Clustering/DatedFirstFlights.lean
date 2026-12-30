import QG.Scalar.Scattering.Clustering.DatedFirstProduct

/-! The physical first coefficients, with the active input sent to
its own date and the spectator evaluated before flight. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T B : Op x.H}
    {n : ℕ} {j : Fin n → MarkKind} {Γ : Fin 2 → Spectrum x.H}
    {cut : ShearCut} {D : RareGapCut} {b : ℕ} {E r R L M ρ : ℝ}

open private datedActive_packet datedFirst_sum from QG.Scalar.Scattering.Clustering.DatedFirstProduct

/-- The first shear order can use any marked index. -/
def datedTensorLeft (j : Fin 3 → MarkKind) (σ : Equiv.Perm (Fin 3)) : ℂ :=
  -Complex.I * datedFlightMark (j (σ 0)) (tt 0 0)

/-- The second order is present only in the strict lower triangle. -/
def datedTensorRight (j : Fin 3 → MarkKind) (σ : Equiv.Perm (Fin 3)) : ℂ :=
  if σ 1 < σ 0 then
    -(datedFlightMark (j (σ 1)) (tt 0 0) * datedFlightMark (j (σ 0)) (tt 0 0))
  else 0

theorem DatedActive.pair (h : DatedActive p S T B cut D E r R L)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    {j : Fin 2 → MarkKind} (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (t : ℝ) (g : Fin 2 → Amp) (hg : ∀ i, Amplitude (g i))
    (hs : ∀ i, ScalarOnly (g i)) (hband : ∀ i, inBand r R (g i)) :
    let τ := L⁻¹*t
    ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 (C.scaledFirst B P L t 3 (invariant c (productLabel g))) k s =
      ∑ σ : Equiv.Perm (Fin 2), ∑ π : Equiv.Perm (Fin 3), datedBoseFactor 2 2 *
        datedSlot τ (datedScalarPair c cut D L (j (σ 0)) (freeFlight τ (g (σ 0))))
          (g (σ 1)) (k ∘ π) (s ∘ π) := by
  intro τ
  have hL := h.pos
  have hr := ordered_rescale_product c g (inv_pos.mpr hL)
  rw [inv_inv] at hr
  have he := datedActive_packet h (by decide) g hg hband
  have he' := he
  rw [← hr] at he'
  rw [hB.scaledFirst C P hF (by decide) (by omega) hL t 3 (ordered_productPacket c hg) he',
    hr, hB.pair hb C P hF t _ (fun i => dilate_valid hL (hg i)) he, datedOrders_two]
  let v (σ : Equiv.Perm (Fin 2)) :=
    let a := freeFlight t (dilate L (g (σ 0)))
    Complex.I • T (p.single (fun k i => datedFlightMark (j (σ 0)) i * a k i)) + B (p.single a)
  refine datedFirst_sum p hF hL 2 2 t v (fun σ => g (σ 1)) (fun σ => hg (σ 1))
    (fun σ => datedScalarPair c cut D L (j (σ 0)) (freeFlight τ (g (σ 0)))) ?_
  intro σ
  dsimp only [v]
  rw [datedComoving_flight hL]
  exact h.scalar _ (freeFlight_valid τ (hg (σ 0))) (datedScalar_flight τ (hs (σ 0)))
    (datedBand_flight τ (hband (σ 0))) _

set_option maxHeartbeats 800000 in
theorem DatedActive.triple (h : DatedActive p S T B cut D E r R L)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    {j : Fin 3 → MarkKind} (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (t : ℝ) (g : Fin 3 → Amp) (hg : ∀ i, Amplitude (g i))
    (hs : ∀ i, TensorOnly (g i)) (hband : ∀ i, inBand r R (g i)) :
    let τ := L⁻¹*t
    ∃ y : Equiv.Perm (Fin 3) → x.H.E,
      (∀ σ, DatedTensorWave x cut D L (datedTensorLeft j σ * (6/c.hbar))
        (datedTensorRight j σ * (6/c.hbar)) (-(2 : ℂ)⁻¹ * (c.hbar : ℂ)⁻¹)
          (freeFlight τ (g (σ 0))) (freeFlight τ (g (σ 1))) (y σ)) ∧
      ∀ᵐ k ∂volume, ∀ s, x.F.wave 2 (C.scaledFirst B P L t 2 (invariant c (productLabel g))) k s =
        ∑ σ : Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin 2), datedBoseFactor 3 1 *
          datedSlot τ (x.F.wave 1 (y σ)) (g (σ 2)) (k ∘ π) (s ∘ π) := by
  intro τ
  have hL := h.pos
  have hr := ordered_rescale_product c g (inv_pos.mpr hL)
  rw [inv_inv] at hr
  have he := datedActive_packet h (by decide) g hg hband
  have he' := he
  rw [← hr] at he'
  let a := fun i => freeFlight t (dilate L (g i))
  let u := fun i => p.single (a i)
  let v := fun i => p.single (fun k d => datedFlightMark (j i) d * a i k d)
  let w (σ : Equiv.Perm (Fin 3)) :=
    datedFlightJoinVector S T u v (σ 0) (σ 1) -
      (2 : ℂ)⁻¹ • B.adjoint ((orderedSplit S 1 1).adjoint (orderedPure (u (σ 0)) (u (σ 1))))
  refine ⟨fun σ => (L : ℂ) • (S.scaling L).symm (w σ),?_,?_⟩
  · intro σ
    have hg' (i) : Amplitude (a i) := freeFlight_valid t (dilate_valid hL (hg i))
    have hs' (i) : TensorOnly (a i) := datedTensor_flight t (datedTensor_dilate hL (hs i))
    have hw : w σ = datedTensorVector p S T B (datedTensorLeft j σ)
        (datedTensorRight j σ) (-(2 : ℂ)⁻¹) (a (σ 0)) (a (σ 1)) :=
      datedTensor_vector p hF T B j a hg' hs' _ _
    simp only [hw, a, datedComoving_flight hL]
    exact h.join _ _ (freeFlight_valid τ (hg (σ 0))) (freeFlight_valid τ (hg (σ 1)))
      (datedTensor_flight τ (hs (σ 0))) (datedTensor_flight τ (hs (σ 1)))
      (datedBand_flight τ (hband (σ 0))) (datedBand_flight τ (hband (σ 1))) _ _ _
  · rw [hB.scaledFirst C P hF (by decide) (by omega) hL t 2 (ordered_productPacket c hg) he',
      hr, hB.triple hb C P hF t _ (fun i => dilate_valid hL (hg i)) he, datedOrders_three]
    exact datedFirst_sum p hF hL 3 1 t w (fun σ => g (σ 2)) (fun σ => hg (σ 2))
      (fun σ => x.F.wave 1 ((L : ℂ) • (S.scaling L).symm (w σ))) (fun _ => EventuallyEq.rfl)

end QG.Scalar.Scattering
