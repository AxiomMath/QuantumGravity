import QG.Scalar.Fields.Slices.ADMCompactWaveSolve

/-! Smooth symmetric evolution for finitely many fields with a common
ADM wave principal part and a compact first-order coupling. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix

namespace QG.Scalar.Fields
open ScalarModel
namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finitely many scalar ADM principal blocks, with an extra smooth compact
matrix in the lower term. -/
def coupledWaveSystem (A : ADMCompactExtension G N V K)
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j)) :
    WaveSmoothSystem (ι × ADMWaveSlot) where
  principal k i j := if i.1 = j.1 then A.scalarWaveSystem.principal k i.2 j.2
    else WaveSmoothMultiplier.const 0
  lower i j := (if i.1 = j.1 then A.scalarWaveSystem.lower i.2 j.2
    else WaveSmoothMultiplier.const 0).add (WaveSmoothMultiplier.ofCompact _ (hC i j) (hCK i j))
  symmetric t k x := by
    apply Matrix.ext
    intro i j
    change (if j.1 = i.1 then A.scalarWaveSystem.principal k j.2 i.2
      else WaveSmoothMultiplier.const 0).point [] t x =
      (if i.1 = j.1 then A.scalarWaveSystem.principal k i.2 j.2
      else WaveSmoothMultiplier.const 0).point [] t x
    by_cases h : i.1 = j.1
    · simpa only [ite_eq_left h, ite_eq_left h.symm, Matrix.of_apply] using (A.scalarWaveSystem.symmetric t k x).apply i.2 j.2
    · simp [h, Ne.symm h]

omit [Fintype ι] in
private theorem coupledWaveSystem_principal_smooth (A : ADMCompactExtension G N V K)
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j))
    (k : Axis) (i j : ι × ADMWaveSlot) :
    ContDiff ℝ ∞
      (fun p : Four => ((A.coupledWaveSystem C hC hCK).principal k i j).point [] p.1 p.2) := by
  by_cases h : i.1 = j.1
  · simpa only [coupledWaveSystem, ite_eq_left h] using A.scalarWaveSystem_principal_smooth k i.2 j.2
  · simp [coupledWaveSystem, h, contDiff_const]

omit [Fintype ι] in
private theorem coupledWaveSystem_lower_smooth (A : ADMCompactExtension G N V K)
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j))
    (i j : ι × ADMWaveSlot) :
    ContDiff ℝ ∞
      (fun p : Four => ((A.coupledWaveSystem C hC hCK).lower i j).point [] p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : Four =>
    (if i.1 = j.1 then A.scalarWaveSystem.lower i.2 j.2 else WaveSmoothMultiplier.const 0).point [] p.1 p.2 +
      C i j p)
  apply ContDiff.add _ (hC i j)
  by_cases h : i.1 = j.1
  · simpa only [ite_eq_left h] using A.scalarWaveSystem_lower_smooth i.2 j.2
  · simp [h, contDiff_const]

private theorem sum_adm_block (X : Matrix ADMWaveSlot ADMWaveSlot ℝ)
    (w : ι → ADMWaveSlot → ℝ) (i : ι) (j : ADMWaveSlot) :
    (∑ ij : ι × ADMWaveSlot, (if i = ij.1 then X j ij.2 else 0) * w ij.1 ij.2) =
      (X *ᵥ w i) j := by
  simp only [Fintype.sum_prod_type, mulVec, dotProduct, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

/-- Solve the finitely coupled system on the same interval in either time
orientation. The equation in each field is the exact ADM block with the
full matrix coupling evaluated on the common solution. -/
theorem exists_framedCoupledState (A : ADMCompactExtension G N V K) {a b : ℝ} (hab : a ≤ b)
    (forward : Bool) (g : ι → ADMWaveSlot → Function4) (F : ι → Function4)
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hgK : ∀ i j, HasCompactSupport (g i j))
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hFK : ∀ i, HasCompactSupport (F i)) :
    ∃ z : ι → Four → ADMWaveSlot → ℝ,
      (∀ i j x, z i ((if forward then a else b),x) j = g i j ((if forward then a else b),x)) ∧
      (∀ i j, ContinuousOn (fun p => z i p j) (Icc a b ×ˢ univ)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun p => z i p j) (Ioo a b ×ˢ univ)) ∧
      (∀ i p, p ∈ Ioo a b ×ˢ (univ : Set Space3) →
        (fun j => d4 (fun q => z i q j) 0 p) +
          (∑ k : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis k j) *ᵥ
            (fun j => d4 (fun q => z i q j) k.succ p)) =
          admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z i p +
            admFrameForcing (A.lapse p) (F i p) +
            (fun j => ∑ l : ι × ADMWaveSlot, C (i,j) l p * z l.1 p l.2)) ∧
      (∀ d ∈ Icc a b, (∀ i j x, g i j ((if forward then a else b),x) = 0) →
        (∀ t ∈ (if forward then Icc a d else Icc d b), ∀ x i, F i (t,x) = 0) →
        ∀ t ∈ (if forward then Icc a d else Icc d b), ∀ x i, z i (t,x) = 0) := by
  let f (i : ι × ADMWaveSlot) (p : Four) := admFrameForcing (A.lapse p) (F i.1 p) i.2
  have h₁ := fun k i j => (A.coupledWaveSystem_principal_smooth C hC hCK k i j).contDiffOn
    (s := Ioo a b ×ˢ (univ : Set Space3))
  have h₂ := fun i j => (A.coupledWaveSystem_lower_smooth C hC hCK i j).contDiffOn
    (s := Ioo a b ×ˢ (univ : Set Space3))
  have h₃ (i : ι × ADMWaveSlot) : ContDiff ℝ ∞ (f i) := (A.forcing_smoothCompact (hF i.1) (hFK i.1) i.2).1
  have h₄ (i : ι × ADMWaveSlot) : HasCompactSupport (f i) :=
    (A.forcing_smoothCompact (hF i.1) (hFK i.1) i.2).2
  obtain ⟨u,hu,hc,hs,_,hx,ht,hZ⟩ := (A.coupledWaveSystem C hC hCK).exists_realSmoothPointwise_signed hab
    forward (fun i => g i.1 i.2) f h₁ h₂ (fun i => hg i.1 i.2) h₃ (fun i => hgK i.1 i.2) h₄
  let z (i : ι) (p : Four) (j : ADMWaveSlot) := u [] (i,j) p
  refine ⟨z,fun i j => hu (i,j),fun i j => hc [] (i,j),fun i j => hs [] (i,j),?_,?_⟩
  · intro i p hp
    have hO : IsOpen (Ioo a b ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
    have hd (i : ι) (j : ADMWaveSlot) : DifferentiableAt ℝ (fun q => z i q j) p :=
      ((hs [] (i,j)).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    have hX (j : ADMWaveSlot) (k : Axis) : d4 (fun q => z i q j) k.succ p = u [k] (i,j) p :=
      (QG.Scalar.Geometry.ADM.d4_space (hd i j) k).trans
        (hx p.1 (Ioo_subset_Icc_self hp.1) [] (i,j) k p.2)
    have hP (k : Axis) (j : ADMWaveSlot) (l : ι × ADMWaveSlot) :
        ((A.coupledWaveSystem C hC hCK).principal k (i,j) l).point [] p.1 p.2 =
          if i = l.1 then -admFramePrincipal (A.frame p) (A.lapse p) (A.shift p)
            (fun r => axis k r) j l.2 else 0 := by
      by_cases h : i = l.1 <;> simp [coupledWaveSystem, h, scalarWaveSystem_principal,
        framePrincipal]
    have hL (j : ADMWaveSlot) (l : ι × ADMWaveSlot) :
        ((A.coupledWaveSystem C hC hCK).lower (i,j) l).point [] p.1 p.2 =
          (if i = l.1 then admFrameLower A.metric A.frame A.lapse A.shift p j l.2 else 0) + C (i,j) l p := by
      change (if i = l.1 then A.scalarWaveSystem.lower j l.2 else WaveSmoothMultiplier.const 0).point
        [] p.1 p.2 + C (i,j) l p = _
      by_cases h : i = l.1 <;> simp [h, scalarWaveSystem_lower]
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, hX]
    rw [QG.Scalar.Geometry.ADM.d4_time (hd i j), (ht p.1 hp.1 (i,j) p.2).deriv]
    simp only [hP, hL, add_mul, Finset.sum_add_distrib, f, z]
    have hneg (k : Axis) :
        (∑ l : ι × ADMWaveSlot, (if i = l.1 then -admFramePrincipal (A.frame p) (A.lapse p)
          (A.shift p) (fun r => axis k r) j l.2 else 0) * u [k] l p) =
        -(admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun r => axis k r) *ᵥ
          fun l => u [k] (i,l) p) j := by
      simpa only [Matrix.neg_apply, neg_mulVec, Pi.neg_apply] using
        sum_adm_block (-admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun r => axis k r))
          (fun r l => u [k] (r,l) p) i j
    simp_rw [hneg, Finset.sum_neg_distrib]
    rw [sum_adm_block _ (fun r l => u [] (r,l) p) i j]
    ring
  · intro d hd hg₀ hF₀ t hti x i
    funext j
    exact hZ d hd (fun l => hg₀ l.1 l.2) (fun r hr l y => by
      rcases l with ⟨l, _ | (_ | j')⟩ <;> simp [f, admFrameForcing, hF₀ r hr y]) t hti [] (i,j) x

end ADMCompactExtension
end QG.Scalar.Fields
