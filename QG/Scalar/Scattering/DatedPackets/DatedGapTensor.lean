import QG.Scalar.Scattering.DatedPackets.DatedGapOrdered
import QG.Scalar.Scattering.DatedPackets.FastTensorGap
import QG.Boson.Products

/-! The ordered tensor daughter matrix on a screened parent coordinate. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private orderedPlaneCoefficient from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private pairMomenta pairMomenta_apply pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private planeTerm_memLp from QG.Scalar.Scattering.DatedPackets.DatedGapOrdered

private theorem sum_tensorComponent (F : Component → ℂ) (hF : F sc = 0) :
    (∑ t, F t) = ∑ r : Axis × Axis, F (tt r.1 r.2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun a : Unit => F (Sum.inr a))]
  change _ + F sc = _
  rw [hF, add_zero]
  exact Finset.sum_congr rfl fun ⟨_, _⟩ _ => rfl

private theorem tensorGapRow_apply (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (a b d : Axis × Axis) (h : Space3 → ℂ) (k : Shell 2) :
    datedGapRow c cut D n
        (rareSingleSector (fun p => h p • screenCoordinate (tt d.1 d.2) p))
        k ![tt a.1 a.2,tt b.1 b.2] =
      (Real.sqrt 2 : ℂ) / (c.hbar : ℂ) * (rareReturn_gapShell cut D n (k 0,k 1) : ℂ) *
        fastTensorGap c a b d (k 0,k 1) * h (k 0 + k 1) := by
  let z := (k 0,k 1)
  let V (r : Axis × Axis) :=
    rareReturn_tensorTensorScreened c r.1 r.2 (tt a.1 a.2) (tt b.1 b.2) z
  let E (r : Axis × Axis) := screenCoordinate (tt d.1 d.2) (z.1 + z.2) (tt r.1 r.2)
  let W : ℂ := rareReturn_gapShell cut D n z
  let G : ℂ := rareSplitGap z
  have hbar : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  have hSymbol : fastTensorGap c a b d z = (c.hbar : ℂ) * (∑ r, V r * E r) / G := by
    simp only [fastTensorGap, relativeEntry_wickShell_physicalTensor_plane, V, E, G,
      Finset.mul_sum, mul_assoc]
  have hRow :
      datedGapRow c cut D n
        (rareSingleSector (fun p => h p • screenCoordinate (tt d.1 d.2) p))
        k ![tt a.1 a.2,tt b.1 b.2] =
      (Real.sqrt 2 : ℂ) * (∑ r : Axis × Axis, (W / G) * V r * (h (z.1+z.2) * E r)) := by
    unfold datedGapRow
    rw [sum_tensorComponent _ (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, orderedPlaneCoefficient, tt, sc, zero_mul])]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by
      simp only [orderedPlaneCoefficient, rareSingleSector, Pi.smul_apply, smul_eq_mul,
        rareReturn_gapVertexCoefficient, W, G, V, E, tt, z, Complex.ofReal_div,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = (Real.sqrt 2 : ℂ) / (c.hbar : ℂ) * W * fastTensorGap c a b d z * h (z.1+z.2)
  rw [hRow, hSymbol]
  calc
    _ = (Real.sqrt 2 : ℂ) * ((W / G) * (∑ r, V r * E r) * h (z.1+z.2)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ = (((Real.sqrt 2 : ℂ) / (c.hbar : ℂ)) * (c.hbar : ℂ)) *
        ((W / G) * (∑ r, V r * E r) * h (z.1+z.2)) := by rw [div_mul_cancel₀ _ hbar]
    _ = _ := by ring

/-- The pairing with an ordered tensor pair gives the tensor-gap kernel on
the daughter momenta. Each of the spin-coordinate integrals is absolutely
integrable. -/
theorem datedGap_tensor (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (hfTT : TensorOnly f) (hgTT : TensorOnly g)
    (d : Axis × Axis) (h : Space3 → ℂ)
    (hu : Amplitude (fun k => h k • screenCoordinate (tt d.1 d.2) k)) :
    let u : Amp := fun k => h k • screenCoordinate (tt d.1 d.2) k
    let K (a b : Axis × Axis) (z : Space3 × Space3) :=
      (rareReturn_gapShell cut D n z : ℂ) * conj (fastTensorGap c a b d z) *
        f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1+z.2))
    (sectorInner (datedGapRow c cut D n (rareSingleSector u)) (productLabel ![f,g]) =
      (Real.sqrt 2 : ℂ) / (c.hbar : ℂ) * ∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K a b z) ∧
      ∀ a b, Integrable (K a b) := by
  intro u K
  let A : ℂ := (Real.sqrt 2 : ℂ) / (c.hbar : ℂ)
  let P := productLabel ![f,g]
  let Q := datedGapRow c cut D n (rareSingleSector u)
  let F (s : Spins 2) (k : Shell 2) := conj (Q k s) * P k s
  have hA : A ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    (Complex.ofReal_ne_zero.mpr c.quantum.ne')
  have hProduct (s : Spins 2) : MemLp (fun k => P k s) 2 volume := by
    refine product_mem ?_ s
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have hRow (s : Spins 2) : MemLp (fun k => Q k s) 2 volume := by
    exact (memLp_finsetSum Finset.univ fun t _ =>
      planeTerm_memLp c cut D n (s 0) (s 1) t (hu.1 t)).const_mul (Real.sqrt 2 : ℂ)
  have hInt (s : Spins 2) : Integrable (F s) := (hRow s).star.integrable_mul (hProduct s)
  have hTerm (a b : Axis × Axis) (k : Shell 2) :
      F ![tt a.1 a.2,tt b.1 b.2] k = A * K a b (pairMomenta k) := by
    simp only [F, Q, u, tensorGapRow_apply, map_mul, map_div₀, Complex.conj_ofReal,
      P, productLabel, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      K, A, pairMomenta_apply]
    ring
  have hK (a b : Axis × Axis) : Integrable (K a b) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hA) _).mp
    exact (pairMomenta_preserving.integrable_comp_emb pairMomenta.measurableEmbedding).mp
      ((hInt ![tt a.1 a.2,tt b.1 b.2]).congr (ae_of_all _ (hTerm a b)))
  have hSpins : ∀ᵐ k ∂(volume : Measure (Shell 2)),
      (∑ s, F s k) = ∑ a : Axis × Axis, ∑ b : Axis × Axis, F ![tt a.1 a.2,tt b.1 b.2] k := by
    filter_upwards [(Measure.quasiMeasurePreserving_eval
      (fun _ : Fin 2 => (volume : Measure Space3)) 0).ae hfTT,
      (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin 2 => (volume : Measure Space3)) 1).ae hgTT] with k h₀ h₁
    rw [← Equiv.sum_comp (finTwoArrowEquiv Component).symm, Fintype.sum_prod_type]
    change (∑ a : Component, ∑ b : Component, F ![a,b] k) = _
    have hLeft : (∑ b : Component, F ![sc,b] k) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [F, P, productLabel, Fin.prod_univ_two, Matrix.cons_val_zero, h₀, zero_mul, mul_zero]
    rw [sum_tensorComponent _ hLeft]
    refine Finset.sum_congr rfl fun a _ => sum_tensorComponent _ ?_
    change g (k 1) sc = 0 at h₁
    simp only [F, P, productLabel, Fin.prod_univ_two]
    change conj (Q k ![tt a.1 a.2,sc]) * (f (k 0) (tt a.1 a.2) * g (k 1) sc) = 0
    rw [h₁, mul_zero, mul_zero]
  refine ⟨?_, hK⟩
  change (∫ k, ∑ s, F s k) = A * ∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K a b z
  rw [integral_congr_ae hSpins, integral_finsetSum _
    (fun a _ => integrable_finsetSum _ fun b _ => hInt ![tt a.1 a.2,tt b.1 b.2]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hInt ![tt a.1 a.2,tt b.1 b.2]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = ∫ k, A * K a b (pairMomenta k) := integral_congr_ae (ae_of_all _ (hTerm a b))
    _ = ∫ z, A * K a b z := pairMomenta_preserving.integral_comp' (fun z => A * K a b z)
    _ = _ := integral_const_mul A _

end QG.Scalar.Scattering
