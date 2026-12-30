import QG.Scalar.Scattering.Trees.Expansion.FastTreeLift
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDual
import QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
import QG.Scalar.Fields.Occupation.TripleSymmetry

/-! The wave of the adjoint spectator block of a realized cubic row. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private screen_integral screen_finsetSum from QG.Scalar.Fields.Occupation.TripleSymmetry
open private sectorInner_swap from QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

/-- The joined parent inherits the kernel screen. The unchanged legs
retain their incident screens through each daughter-fibre integral. -/
theorem FastTreeRegular.join_ordered {K : FastTreeKernel} (hK : FastTreeRegular K)
    {m : ℕ} {u : Sector (m+2)} (hu : Ordered u) : Ordered (fastTreeJoin K u) := by
  refine ⟨hK.join hu.1, ?_⟩
  let μ : Measure (Shell (m+1)) := volume
  let ν : Measure Space3 := volume
  let I (i : Spins (m+1)) (x y : Component) (k : Shell (m+1)) (p : Space3) :=
    conj (K x y (i 0) (p,k 0 - p)) *
      u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))
  have hChart : MeasurePreserving (fastTreeChart m).symm (μ.prod ν) volume := by
    simpa only [μ, ν, ← Measure.volume_eq_prod] using
      (fastTreeChart_preserving m).symm (fastTreeChart m)
  have hPair : Measure.QuasiMeasurePreserving
      (fun q : Shell (m+1) × Space3 => (q.2, q.1 0 - q.2)) (μ.prod ν) volume := by
    have h := (fastTreePair_quasi m).comp hChart.quasiMeasurePreserving
    convert h using 1
    funext q
    rw [Function.comp_apply, fastTreeChart_symm]
    simp only [fastTreeDaughters, Fin.cons_zero, ← Fin.succ_zero_eq_one, Fin.cons_succ]
  have hParent : ∀ᵐ k ∂μ, ∀ᵐ p ∂ν, ∀ x y,
      Screen (k 0) (fun a => conj (K x y a (p,k 0-p))) := by
    refine Measure.ae_ae_of_ae_prod (p := fun q : Shell (m+1) × Space3 => ∀ x y,
      Screen (q.1 0) (fun a => conj (K x y a (q.2,q.1 0-q.2)))) ?_
    have he (x y : Component) : ∀ᵐ q : Shell (m+1) × Space3 ∂μ.prod ν,
        Screen (q.1 0) (fun a => conj (K x y a (q.2,q.1 0-q.2))) := by
      filter_upwards [hPair.ae (hK.parent x y)] with q hq
      change Screen (q.2 + (q.1 0 - q.2)) _ at hq
      simpa only [add_sub_cancel] using hq
    exact ae_all_iff.mpr fun x => ae_all_iff.mpr (he x)
  have hDaughters : ∀ᵐ k ∂μ, ∀ᵐ p ∂ν, ∀ i b,
      Screen (fastTreeDaughters k p b)
        (fun a => u (fastTreeDaughters k p) (Function.update i b a)) := by
    refine Measure.ae_ae_of_ae_prod (p := fun q : Shell (m+1) × Space3 => ∀ i b,
      Screen (fastTreeDaughters q.1 q.2 b)
        (fun a => u (fastTreeDaughters q.1 q.2) (Function.update i b a))) ?_
    simpa only [fastTreeChart_symm] using hChart.quasiMeasurePreserving.ae hu.2
  have hInt : ∀ᵐ k ∂μ, ∀ i x y, Integrable (I i x y k) ν :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun x => ae_all_iff.mpr fun y =>
      hK.join_integrable hu.1 i x y
  filter_upwards [hParent, hDaughters, hInt] with k hk hd hi
  intro i b
  have hSum : (fun a => fastTreeJoin K u k (Function.update i b a)) =
      ∑ x : Component, ∑ y : Component, (fun a => ∫ p, I (Function.update i b a) x y k p) := by
    funext a
    simp only [Finset.sum_apply, fastTreeJoin, I]
  rw [hSum]
  refine screen_finsetSum _ _ fun x _ => screen_finsetSum _ _ fun y _ => ?_
  apply screen_integral volume (fun a => hi (Function.update i b a) x y)
  cases b using Fin.cases with
  | zero =>
    filter_upwards [hk] with p hp
    have hs := screen_smul (u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i))))
      (hp x y)
    change Screen (k 0) (fun a =>
      u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i))) *
        conj (K x y a (p,k 0-p))) at hs
    simpa only [I, Function.update_self, Fin.tail_update_zero, mul_comm] using hs
  | succ b =>
    filter_upwards [hd] with p hp
    have hs := hp (Fin.cons x (Fin.cons y (Fin.tail i))) b.succ.succ
    have he : fastTreeDaughters k p b.succ.succ = k b.succ := rfl
    rw [he] at hs
    have hMul := screen_smul (conj (K x y (i 0) (p,k 0-p))) hs
    change Screen (k b.succ) (fun a => conj (K x y (i 0) (p,k 0-p)) *
      u (fastTreeDaughters k p) (Function.update (Fin.cons x (Fin.cons y (Fin.tail i))) b.succ.succ a))
        at hMul
    have hne : (0 : Fin (m+1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
    simpa only [I, Function.update_of_ne hne, Fin.tail_update_succ, Fin.cons_update] using hMul

/-- The downward block is the symmetrized join with the conjugate of the
upward coefficient, including both spectator normalization factors. -/
theorem FastTreeVertex.Realizes.down {c : Constants} {x : Realized c} {S : Sectors x.H}
    {V : FastTreeVertex} {cut : ShearCut} {D : RareGapCut} {j : ℕ} {β : ℂ} {B : Op x.H}
    (h : V.Realizes S c cut D j β B) (hF : x.F = S.fock c.hbar)
    (hK : FastTreeRegular (V.kernel c cut D j)) (m : ℕ) (v : x.H.E) :
    S.wave (m+1) ((datedGapBlock S m B).adjoint v) =ᵐ[volume]
      (conj ((Real.sqrt ((m+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (m+1 : ℝ) : ℂ) * β)) •
        symmetrize (fastTreeJoin (V.kernel c cut D j) (S.wave (m+2) v)) := by
  let K := V.kernel c cut D j
  let ζ := (Real.sqrt ((m+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (m+1 : ℝ) : ℂ) * β
  let A := datedGapBlock S m B
  let W := fastTreeJoin K (S.wave (m+2) v)
  have hW : Ordered W := hK.join_ordered ⟨(S.valid (m+2) v).1, (S.valid (m+2) v).2.2⟩
  obtain ⟨w, hw, hwOther⟩ := single_sector S (ordered_symmetrize hW)
  have hOut (u : x.H.E) (l : ℕ) (hl : l ≠ m+2) : S.wave l (A u) =ᵐ[volume] 0 := by
    have hCount : orderedCount S (m+2) (A u) = A u := by
      rw [Nat.add_comm m 2]
      exact orderedBlock_output S 2 1 B m u
    rw [← hCount]
    exact orderedCount_wave_other S hl (A u)
  have he : A.adjoint v = (conj ζ) • w := by
    apply ext_inner_right ℂ
    intro u
    have hPair : ⟪w,u⟫_ℂ = sectorInner W (S.wave (m+1) u) := by
      rw [← inner_conj_symm w u, sector_only_pairing S hwOther,
        sectorInner_congr EventuallyEq.rfl hw,
        sectorInner_symmetrize_right (S.valid (m+1) u) hW.1, sectorInner_swap]
    rw [adjoint_inner_left, sector_only_pairing S (hOut u),
      sectorInner_congr EventuallyEq.rfl (h.up hF m u), sector_smul_right,
      sectorInner_symmetrize_right (S.valid (m+2) v) (hK.split (S.valid (m+1) u).1),
      hK.dual (S.valid (m+1) u).1 (S.valid (m+2) v).1,
      inner_smul_left, starRingEnd_self_apply, hPair]
  change S.wave (m+1) (A.adjoint v) =ᵐ[volume] (conj ζ) • symmetrize W
  rw [he]
  exact (S.wave_smul (m+1) (conj ζ) w).trans (hw.const_smul (conj ζ))

end QG.Scalar.Scattering
