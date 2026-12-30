import QG.Scalar.Fields.Slices.ADMCoupledWaveSolve
import QG.Scalar.Fields.Slices.ADMRecoverWave

/-! Recovery of the sources and coordinate jets in a coupled ADM solve. -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix

namespace QG.Scalar.Fields
open ScalarModel
namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A smooth compact matrix of couplings contributes only to the normal
equation. Its coefficient in the covariant wave equation is obtained by
dividing out the signed normal forcing factor `-N`. -/
theorem exists_covariantCoupledWave_of_zeroCollar (A : ADMCompactExtension G N V K)
    {lo a b hi : ℝ} (forward : Bool) (hla : lo < a) (hab : a ≤ b) (hbh : b < hi)
    (F : ι → Function4) (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hFK : ∀ i, HasCompactSupport (F i))
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j))
    (hrow : ∀ (i : ι) j l p, j ≠ some none → C (i,j) l p = 0)
    (hF₀ : ∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x i, F i (t,x) = 0) :
    ∃ u : ι → Function4,
      (∀ i, ContDiffOn ℝ ∞ (u i) (Ioo lo hi ×ˢ univ)) ∧
      (∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x i, u i (t,x) = 0) ∧
      ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), ∀ i,
        box A.metric (u i) p =
          F i p - (∑ l : ι × ADMWaveSlot, C (i,some none) l p *
            admFrameState (A.frame p) (admScalarWaveState A.lapse A.shift (u l.1) p) l.2) / A.lapse p := by
  obtain ⟨z,_,_,hs,he,hZ⟩ :=
    A.exists_framedCoupledState (hla.le.trans (hab.trans hbh.le)) forward (fun _ _ => 0) F C hC hCK
      (fun _ _ => contDiff_const) (fun _ _ => HasCompactSupport.zero) hF hFK
  let t₀ := if forward then a else b
  have hclosed : t₀ ∈ Icc lo hi := by
    cases forward <;> simp [t₀, hla.le, hbh.le, hla.le.trans hab, hab.trans hbh.le]
  have hOpen : t₀ ∈ Ioo lo hi := by
    cases forward <;> simp [t₀, hla, hbh, hla.trans_le hab, hab.trans_lt hbh]
  have hside : t₀ ∈ (if forward then Icc lo a else Icc b hi) := by
    cases forward
    · exact left_mem_Icc.mpr hbh.le
    · exact right_mem_Icc.mpr hla.le
  have hCollar (t : ℝ) (ht : t ∈ (if forward then Icc lo a else Icc b hi)) (x : Space3) (i : ι) :
      z i (t,x) = 0 :=
    hZ t₀ hclosed (by simp) (by cases forward <;> exact hF₀) t
      (by cases forward <;> exact ht) x i
  have hgrad (i : ι) (x : Space3) (j : Axis) : d4 (fun p => z i p none) j.succ (t₀,x) = 0 := by
    have hd : DifferentiableAt ℝ (fun p => z i p none) (t₀,x) :=
      ((hs i none).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨hOpen, mem_univ x⟩)).differentiableAt (by simp)
    rw [QG.Scalar.Geometry.ADM.d4_space hd j]
    have hz : (fun y => z i (t₀,y) none) = 0 :=
      funext fun y => congrFun (hCollar t₀ hside y i) none
    rw [hz]
    simp [partialD]
  let f (i : ι) (p : Four) := F i p -
    (∑ l : ι × ADMWaveSlot, C (i,some none) l p * z l.1 p l.2) / A.lapse p
  have he' (i : ι) (p : Four) (hp : p ∈ Ioo lo hi ×ˢ (univ : Set Space3)) :
      A.FramedScalarEquation (f i) (z i) p := by
    unfold FramedScalarEquation framePrincipal
    rw [he i p hp]
    rw [add_assoc]
    congr 1
    funext j
    rcases j with _ | (_ | j)
    · simp [admFrameForcing, hrow, Pi.add_apply]
    · simp only [admFrameForcing, f, Pi.add_apply]
      have hN := (A.lapse_pos p).ne'
      field_simp; ring
    · simp [admFrameForcing, hrow, Pi.add_apply]
  have hSol (i : ι) := A.framedScalarEquation_box_of_zero forward hla hbh (hs i) (he' i)
    (fun x => hCollar t₀ hside x i) (hgrad i)
  refine ⟨fun i p => z i p none,fun i => hs i none,fun t ht x i => congrFun (hCollar t ht x i) none,?_⟩
  intro p hp i
  have hstate (l : ι) : z l p =
      admFrameState (A.frame p) (admScalarWaveState A.lapse A.shift (fun q => z l q none) p) := by
    rw [← (hSol l p hp).2, admFrameState_unframe (isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne') _]
  refine (hSol i p hp).1.trans ?_
  unfold f
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [← hstate l.1]

end ADMCompactExtension
end QG.Scalar.Fields
