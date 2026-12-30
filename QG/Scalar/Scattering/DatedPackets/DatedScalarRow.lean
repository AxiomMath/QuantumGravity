import QG.Scalar.Scattering.Clustering.DatedFirstFlights
import QG.Scalar.Scattering.DatedPackets.DatedTensorPhase

/-! The scalar-pair row before the restriction to the spectator annulus.
Summing over the two orders of the active daughters doubles the
tensor-first term. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T B : Op x.H}
    {n m : ℕ} {Γ : Fin 2 → Spectrum x.H}
    {cut : ShearCut} {D : RareGapCut} {b : ℕ} {E r R L M ρ τ : ℝ}

open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private freeFlight_cis from QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport

/-- Input order σ reads its original argument in the inverse order. -/
def datedOrder (σ : Equiv.Perm (Fin n)) (G : Sector n) : Sector n :=
  fun k s => G (k ∘ σ.symm) (s ∘ σ.symm)

theorem datedOrder_product (σ : Equiv.Perm (Fin n)) (g : Fin n → Amp) :
    datedOrder σ (productLabel g) = productLabel (g ∘ σ) := by
  funext k s
  refine (Equiv.prod_comp σ (fun i => g i ((k ∘ σ.symm) i) ((s ∘ σ.symm) i))).symm.trans ?_
  simp only [productLabel, Function.comp_apply, Equiv.symm_apply_apply]

/-- One oriented scalar splitting with the outer Bose factors left outside. -/
def datedScalarFactor (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : MarkKind) (k : Shell 3) (s : Spins 3) : ℂ :=
  let z := (k 0,k 1)
  let a := datedTensorAxes (s 0)
  let P := rarePairPrefactor c z a.1 a.2
  let e := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
  if s 0 ≠ sc ∧ s 1 = sc ∧ s 2 = sc then
    cis (τ * rareSplitGap z) *
      (Complex.I * datedFlightMark j sc * (rareShearFilter cut L z : ℂ) * (P / e) +
        (rareGapFilter cut D L z : ℂ) * (P * (1 / (rareSplitGap z : ℂ) - 1 / e))) /
      (Real.sqrt 2 : ℂ)
  else 0

/-- The scalar-pair contribution at occupation three, in Cartesian coordinates. -/
def datedScalarRow (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : Fin 2 → MarkKind) (G : Sector 2) : Sector 3 :=
  fun k s => ∑ σ : Equiv.Perm (Fin 2), ∑ π : Equiv.Perm (Fin 3),
    2 * datedBoseFactor 2 2 * datedScalarFactor c cut D L τ (j (σ 0)) (k ∘ π) (s ∘ π) *
      datedOrder σ G ![k (π 0) + k (π 1), k (π 2)] (fun _ => sc)

private theorem datedScalar_phase (τ : ℝ) (x y : Space3) :
    cis (τ * rareSplitGap (x,y)) =
      cis (τ * (‖x‖ + ‖y‖)) * cis (-τ * ‖x+y‖) := by
  rw [← show ∀ a b, cis (a+b) = cis a * cis b from fun a b => by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]]
  rw [rareSplitGap, mul_sub, neg_mul, sub_eq_add_neg]

set_option maxHeartbeats 600000 in
private theorem datedScalar_slot (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : MarkKind) (f g : Amp) (k : Shell 3) (s : Spins 3)
    (hg : ∀ i l, g (k 2) (tt i l) = 0) :
    let term := fun (k : Shell 3) (s : Spins 3) =>
      datedScalarFactor c cut D L τ j k s * (f (k 0 + k 1) sc * g (k 2) sc)
    let π := Equiv.swap (0 : Fin 3) 1
    datedSlot τ (datedScalarPair c cut D L j (freeFlight τ f)) g k s =
      term k s + term (k ∘ π) (s ∘ π) := by
  intro term π
  change cis (τ * (∑ i : Fin 2, ‖k (Fin.castAdd 1 i)‖)) *
    tensorScalarValue _ (k 0,k 1) (s 0) (s 1) * g (k 2) (s 2) = _
  rw [Fin.sum_univ_two]
  have hπ : π 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h₀ : π 0 = 1 := Equiv.swap_apply_left _ _
  have h₁ : π 1 = 0 := Equiv.swap_apply_right _ _
  simp only [term, datedScalarFactor, Function.comp_apply, hπ, h₀, h₁,
    show Fin.castAdd 1 (0 : Fin 2) = 0 by rfl, show Fin.castAdd 1 (1 : Fin 2) = 1 by rfl]
  rcases e : s 2 with ⟨i,l⟩ | ⟨⟩
  · simp only [show g (k 2) (.inl (i,l)) = 0 from hg i l, sc, reduceCtorEq,
      and_false, ite_false, mul_zero, zero_mul, add_zero]
  rcases a : s 0 with ⟨i,l⟩ | ⟨⟩ <;> rcases b : s 1 with ⟨u,v⟩ | ⟨⟩ <;>
    simp only [tensorScalarValue, datedTensorAxes, Sum.elim_inl, id_eq, sc, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_and, and_true, false_and, ite_true, ite_false,
      mul_zero, zero_mul, zero_add, add_zero, freeFlight_cis, datedScalar_phase, Prod.swap_prod_mk]
  · ring
  · rw [add_comm ‖k 1‖ ‖k 0‖]
    ring

private theorem datedScalar_outer (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : MarkKind) (f g : Amp) (hg : ScalarOnly g) :
    ∀ᵐ k : Shell 3 ∂volume, ∀ s : Spins 3,
      (∑ π : Equiv.Perm (Fin 3), datedBoseFactor 2 2 *
        datedSlot τ (datedScalarPair c cut D L j (freeFlight τ f)) g (k ∘ π) (s ∘ π)) =
      ∑ π : Equiv.Perm (Fin 3), 2 * datedBoseFactor 2 2 *
        datedScalarFactor c cut D L τ j (k ∘ π) (s ∘ π) *
          (f (k (π 0) + k (π 1)) sc * g (k (π 2)) sc) := by
  have hs (i : Fin 3) : ∀ᵐ k : Shell 3 ∂volume, ∀ a b, g (k i) (tt a b) = 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure Space3)) i).ae hg
  filter_upwards [ae_all_iff.mpr hs] with k hk s
  let a := Equiv.swap (0 : Fin 3) 1
  let F := fun π : Equiv.Perm (Fin 3) =>
    datedBoseFactor 2 2 * datedScalarFactor c cut D L τ j (k ∘ π) (s ∘ π) *
      (f (k (π 0) + k (π 1)) sc * g (k (π 2)) sc)
  have hleft (π : Equiv.Perm (Fin 3)) : datedBoseFactor 2 2 *
      datedSlot τ (datedScalarPair c cut D L j (freeFlight τ f)) g (k ∘ π) (s ∘ π) =
      F π + F (π * a) := by
    rw [datedScalar_slot c cut D L τ j f g _ _ (hk (π 2)), mul_add]
    simp only [F, mul_assoc, a, Equiv.Perm.mul_apply, Function.comp_apply]
    rfl
  have he : ∑ π, F (π * a) = ∑ π, F π := Equiv.sum_comp (Equiv.mulRight a) F
  simp only [hleft, sum_add_distrib, he]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun π _ => by dsimp only [F]; ring

theorem DatedActive.scalarRow (h : DatedActive p S T B cut D E r R L)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    {j : Fin 2 → MarkKind} (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (t : ℝ) (g : Fin 2 → Amp) (hg : ∀ i, Amplitude (g i))
    (hs : ∀ i, ScalarOnly (g i)) (hband : ∀ i, inBand r R (g i)) :
    x.F.wave 3 (C.scaledFirst B P L t 3 (invariant c (productLabel g))) =ᵐ[volume]
      datedScalarRow c cut D L (L⁻¹*t) j (productLabel g) := by
  have he (σ : Equiv.Perm (Fin 2)) :=
    datedScalar_outer c cut D L (L⁻¹*t) (j (σ 0)) (g (σ 0)) (g (σ 1)) (hs (σ 1))
  filter_upwards [h.pair hB hb hF C P t g hg hs hband, ae_all_iff.mpr he] with k hk hrow
  funext s
  rw [hk s, datedScalarRow]
  refine sum_congr rfl fun σ _ => (hrow σ s).trans ?_
  simp only [datedOrder_product, productLabel, Fin.prod_univ_two, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

end QG.Scalar.Scattering
