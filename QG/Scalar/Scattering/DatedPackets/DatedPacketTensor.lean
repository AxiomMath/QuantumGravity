import QG.Scalar.Scattering.DatedPackets.DatedPacketMap
import QG.Scalar.Scattering.Products.OrderedGram
import QG.Scalar.Scattering.Products.SingleRange

/-! Slot-dependent tensor maps on ordered Cartesian packets. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private AmbientSector sectorRep sectorRep_memLp sectorInner_rep from QG.Boson.Completion
open private ambient_eq from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private orderedLabels orderedLabelWave orderedLabelWave_norm orderedLabelPoint_rep
  from QG.Scalar.Scattering.Products.OrderedDense
open private extendHilbertFamily from QG.Scalar.Scattering.Products.OrderedExtension

private theorem datedPacket_gram_prod {ι κ E : Type} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : κ → ι → E)
    (h : ∀ j, OrderedGramLE (fun i l => ⟪u j i, u j l⟫_ℂ) (fun i l => ⟪v j i, v j l⟫_ℂ))
    (S : Finset κ) :
    OrderedGramLE (fun i l => ∏ j ∈ S, ⟪u j i, u j l⟫_ℂ)
      (fun i l => ∏ j ∈ S, ⟪v j i, v j l⟫_ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro z
    simp only [Finset.prod_empty, le_refl]
  | @insert j S hj ih =>
    intro z
    simp only [Finset.prod_insert hj]
    exact ((h j).mul_prod_inner (V := fun _ => E) S u z).trans
      (by simpa only [mul_comm] using ih.mul_inner (v j) z)

private def datedPacket_product {n : ℕ} (c : Constants)
    (g : {g : Fin n → Amp // ∀ i, Amplitude (g i)}) : QG.Scalar.Laboratory.dialOrderedSpace n :=
  orderedLabelWave c n ⟨invariant c (productLabel g.1), ordered_productPacket c g.2⟩

private theorem datedPacket_product_rep {n : ℕ} (c : Constants)
    (g : {g : Fin n → Amp // ∀ i, Amplitude (g i)}) :
    sectorRep (datedPacket_product c g : AmbientSector n) =ᵐ[volume] productLabel g.1 :=
  (orderedLabelPoint_rep ⟨invariant c (productLabel g.1), ordered_productPacket c g.2⟩).trans
    (ae_cartesian_invariant c (productLabel g.1))

private theorem datedPacket_product_inner {c : Constants} {x : Realized c}
    (p : Packets x) {n : ℕ} (f g : {g : Fin n → Amp // ∀ i, Amplitude (g i)}) :
    ⟪datedPacket_product c f, datedPacket_product c g⟫_ℂ =
      ∏ j, ⟪p.single (f.1 j), p.single (g.1 j)⟫_ℂ := by
  change ⟪(datedPacket_product c f : AmbientSector n), (datedPacket_product c g : AmbientSector n)⟫_ℂ = _
  rw [← sectorInner_rep, sectorInner_congr (datedPacket_product_rep c f) (datedPacket_product_rep c g)]
  change sectorInner (productSector f.1) (productSector g.1) = _
  rw [product_inner]
  exact Finset.prod_congr rfl fun j _ => (single_inner p (f.2 j) (g.2 j)).symm

private def datedPacket_label (c : Constants) {n : ℕ} (v : QG.Scalar.Laboratory.dialOrderedSpace n) :
    orderedLabels c n := by
  let u := sectorRep (v : AmbientSector n)
  have hRep := ae_cartesian_invariant c u
  refine ⟨invariant c u, ⟨fun i => (sectorRep_memLp (v : AmbientSector n) i).ae_eq
    (hRep.symm.mono fun _ h => congrFun h i), ?_⟩⟩
  filter_upwards [hRep, v.property] with k he hk
  simpa only [he] using hk

private theorem datedPacket_label_wave (c : Constants) {n : ℕ} (v : QG.Scalar.Laboratory.dialOrderedSpace n) :
    orderedLabelWave c n (datedPacket_label c v) = v := by
  apply Subtype.ext
  apply ambient_eq
  exact (orderedLabelPoint_rep (datedPacket_label c v)).trans
    (ae_cartesian_invariant c (sectorRep (v : AmbientSector n)))

set_option maxHeartbeats 800000 in
private theorem datedPacket_finite {c : Constants} {x : Realized c} (p : Packets x) {n : ℕ}
    (s : Fin n → Amp → Amp) (B : Fin n → ℝ) (T : Fin n → Op x.H)
    (hB : ∀ j, 0 ≤ B j) (hs : ∀ j g, Amplitude g → Amplitude (s j g))
    (hNorm : ∀ j, ‖T j‖ ≤ B j)
    (hSingle : ∀ j g, Amplitude g → T j (p.single g) = p.single (s j g))
    (k : ℕ) (v : Fin k → {g : Fin n → Amp // ∀ i, Amplitude (g i)}) (z : Fin k → ℂ) :
    ‖∑ i, z i • datedPacket_product c
      ⟨fun j => s j ((v i).1 j), fun j => hs j _ ((v i).2 j)⟩‖ ≤
      (∏ j, B j) * ‖∑ i, z i • datedPacket_product c (v i)‖ := by
  let A := {g : Fin n → Amp // ∀ i, Amplitude (g i)}
  let f (g : A) : A := ⟨fun i => s i (g.1 i), fun i => hs i _ (g.2 i)⟩
  let P (g : A) := datedPacket_product c g
  let Q (g : A) := datedPacket_product c (f g)
  let C := ∏ j, B j
  have hC : 0 ≤ C := Finset.prod_nonneg fun j _ => hB j
  change ‖∑ i, z i • Q (v i)‖ ≤ C * ‖∑ i, z i • P (v i)‖
  let u (j : Fin n) (i : Fin k) := p.single ((f (v i)).1 j)
  let w (j : Fin n) (i : Fin k) := p.single ((v i).1 j)
  let b (j : Fin n) (i : Fin k) := (B j : ℂ) • w j i
  have hSlot (j : Fin n) :
      OrderedGramLE (fun i l => ⟪u j i, u j l⟫_ℂ) (fun i l => ⟪b j i, b j l⟫_ℂ) := by
    intro a
    rw [orderedForm_inner, orderedForm_inner]
    have hSum : (∑ i, a i • u j i) = T j (∑ i, a i • w j i) := by
      have hApply (i : Fin k) : T j (w j i) = u j i :=
        hSingle j ((v i).1 j) ((v i).2 j)
      simp only [map_sum, map_smul, hApply]
    have hScale : (∑ i, a i • b j i) = (B j : ℂ) • ∑ i, a i • w j i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm (a i) (B j : ℂ) (w j i)
    rw [hSum, hScale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hB j)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T j).le_of_opNorm_le (hNorm j) _) 2
  have hInput (i l : Fin k) :
      (∏ j, ⟪b j i, b j l⟫_ℂ) = ⟪(C : ℂ) • P (v i), (C : ℂ) • P (v l)⟫_ℂ := by
    calc
      _ = (C : ℂ) * ((C : ℂ) * ∏ j, ⟪w j i, w j l⟫_ℂ) := by
        simp only [b, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          Finset.prod_mul_distrib, Complex.ofReal_prod, C]
      _ = (C : ℂ) * ((C : ℂ) * ⟪P (v i), P (v l)⟫_ℂ) := by
        rw [show ⟪P (v i), P (v l)⟫_ℂ = ∏ j, ⟪w j i, w j l⟫_ℂ from
          datedPacket_product_inner p (v i) (v l)]
      _ = _ := by
        symm
        rw [inner_smul_left (𝕜 := ℂ) (P (v i)) ((C : ℂ) • P (v l)) (C : ℂ),
          inner_smul_right (𝕜 := ℂ) (P (v i)) (P (v l)) (C : ℂ), Complex.conj_ofReal]
  have hOutput (i l : Fin k) :
      (∏ j, ⟪u j i, u j l⟫_ℂ) = ⟪Q (v i), Q (v l)⟫_ℂ :=
    (datedPacket_product_inner p (f (v i)) (f (v l))).symm
  have hGram := datedPacket_gram_prod u b hSlot Finset.univ z
  change orderedForm (fun i l => ∏ j, ⟪u j i, u j l⟫_ℂ) z ≤
    orderedForm (fun i l => ∏ j, ⟪b j i, b j l⟫_ℂ) z at hGram
  simp only [hInput, hOutput] at hGram
  rw [orderedForm_inner (fun i => Q (v i)) z,
    orderedForm_inner (fun i => (C : ℂ) • P (v i)) z] at hGram
  have hScale : (∑ i, z i • ((C : ℂ) • P (v i))) =
      (C : ℂ) • ∑ i, z i • P (v i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm (z i) (C : ℂ) (P (v i))
  rw [hScale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at hGram
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hGram

set_option maxHeartbeats 800000 in
/-- Bounded one-particle implementations in each slot give an ordered packet
map with the product of their bounds. -/
theorem datedPacket_tensor {c : Constants} {x : Realized c} (p : Packets x) {n : ℕ}
    (s : Fin n → Amp → Amp) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hs : ∀ i g, Amplitude g → Amplitude (s i g))
    (hT : ∀ i, ∃ T : Op x.H, ‖T‖ ≤ B i ∧
      ∀ g, Amplitude g → T (p.single g) = p.single (s i g)) :
    Nonempty (DatedPacketMap c s (∏ i, B i)) := by
  classical
  choose T hNorm hSingle using hT
  let A := {g : Fin n → Amp // ∀ i, Amplitude (g i)}
  let f (g : A) : A := ⟨fun i => s i (g.1 i), fun i => hs i _ (g.2 i)⟩
  let P (g : A) := datedPacket_product c g
  let Q (g : A) := datedPacket_product c (f g)
  let C := ∏ j, B j
  have hC : 0 ≤ C := Finset.prod_nonneg fun j _ => hB j
  have hFinite := datedPacket_finite p s B T hB hs hNorm hSingle
  obtain ⟨M, hProduct, hBound⟩ := extendHilbertFamily P Q hC hFinite
  let read (u : Sector n) : QG.Scalar.Laboratory.dialOrderedSpace n :=
    if hu : Ordered (cartesian c u) then orderedLabelWave c n ⟨u, hu⟩ else 0
  have hRead (u : orderedLabels c n) : read (u : Sector n) = orderedLabelWave c n u :=
    dite_eq_left u.property
  let act (u : Sector n) := datedPacket_label c (M (read u))
  have hAct (u : Sector n) : orderedLabelWave c n (act u) = M (read u) :=
    datedPacket_label_wave c _
  refine ⟨{ act := fun u => (act u : Sector n)
            ordered := fun u _ => (act u).property
            bound := ?_
            linear := ?_
            product := ?_ }⟩
  · intro u hu
    let U : orderedLabels c n := ⟨u, hu⟩
    change normSector (cartesian c (act u : Sector n)) ≤ C * normSector (cartesian c (U : Sector n))
    rw [← orderedLabelWave_norm, ← orderedLabelWave_norm, hAct, ← hRead U]
    exact hBound _
  · intro u v hu hv a
    let U : orderedLabels c n := ⟨u, hu⟩
    let V : orderedLabels c n := ⟨v, hv⟩
    have hLin : orderedLabelWave c n (act (a • u + v)) =
        orderedLabelWave c n (a • act u + act v) := by
      have hInput : read (a • u + v) = a • read u + read v := by
        change read ((a • U + V : orderedLabels c n) : Sector n) =
          a • read (U : Sector n) + read (V : Sector n)
        rw [hRead, hRead U, hRead V, map_add, map_smul]
      rw [hAct, hInput, map_add, map_smul, map_add, map_smul, hAct, hAct]
    refine (orderedLabelPoint_rep (act (a • u + v))).symm.trans ?_
    change sectorRep (orderedLabelWave c n (act (a • u + v)) : AmbientSector n) =ᵐ[volume]
      cartesian c ((a • act u + act v : orderedLabels c n) : Sector n)
    rw [hLin]
    exact orderedLabelPoint_rep (a • act u + act v)
  · intro g hg
    let u : orderedLabels c n := ⟨invariant c (productLabel g), ordered_productPacket c hg⟩
    have hEq : orderedLabelWave c n (act (u : Sector n)) = Q ⟨g, hg⟩ := by
      rw [hAct, hRead u]
      exact hProduct ⟨g, hg⟩
    refine (orderedLabelPoint_rep (act (u : Sector n))).symm.trans ?_
    change sectorRep (orderedLabelWave c n (act (u : Sector n)) : AmbientSector n) =ᵐ[volume] _
    rw [hEq]
    exact datedPacket_product_rep c (f ⟨g, hg⟩)

end QG.Scalar.Scattering
