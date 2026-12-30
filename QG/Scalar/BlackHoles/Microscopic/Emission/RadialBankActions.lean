import QG.Scalar.BlackHoles.Microscopic.Emission.RadialRealBankReads
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameCuts
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! Physical momentum and rest rotations on the whole real radial
bank, propagated from one common source action on the coefficients. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Microscopic.RadialInsertion

open private realTerm from QG.Scalar.BlackHoles.Microscopic.Emission.RadialRealBankReads

variable {m : ℕ} (F : VacancyFrameFamily m) (c : Constants) (r D : ℝ)
variable (hn : m + 2 = 5 ∨ m + 2 = 6) (hcone : r ≤ D / 10) (x : Realized c)

/-- The physical normalized total momentum cut, in the same momentum units as the Cartesian
source coefficients. -/
theorem insertFrame_physical_cut (j : ℕ) {U : Set Space3} (hU : MeasurableSet U)
    (f : VacancyMomentumFrameL2 r) :
    RowMomentum.cut x U (insertFrame F j c r x hn D hcone f) =
      insertFrame F j c r x hn D hcone (vacancyMomentumFrameCut hU f) := by
  let A := (fun p : Space3 => (c.length / c.hbar) • p) ⁻¹' U
  have hA : MeasurableSet A := (measurable_id.const_smul (c.length / c.hbar)) hU
  have he : ((c.hbar / c.length) • (id : Space3 → Space3)) ⁻¹' A = U := by
    ext p
    change (c.length / c.hbar) • ((c.hbar / c.length) • p) ∈ U ↔ p ∈ U
    rw [smul_smul, show c.length / c.hbar * (c.hbar / c.length) = 1 from by
      have hl : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
      field_simp [hl, c.quantum.ne']]
    rw [one_smul]
  have h := insertFrame_momentumCut F j c r D hn hcone x hA f
  change x.F.charge.P (Prod.snd ⁻¹' A) (insertFrame F j c r x hn D hcone f) = _
  have hc :
      vacancyMomentumFrameCut ((measurable_id.const_smul (c.hbar / c.length)) hA) f =
        vacancyMomentumFrameCut hU f := by
    apply Lp.ext
    filter_upwards [vacancyMomentumFrameCut_ae ((measurable_id.const_smul (c.hbar / c.length)) hA) f,
      vacancyMomentumFrameCut_ae hU f] with k h₁ h₂
    rw [h₁, h₂, he]
  exact h.trans (congrArg (insertFrame F j c r x hn D hcone) hc)

variable (label : ℕ ↪ ℕ)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
variable (C : K →ₗᵢ[ℂ] lp (fun _ : ℕ => VacancyMomentumFrameL2 r) 2)

theorem insertRealFrameSum_momentum {U : Set Space3} (hU : MeasurableSet U)
    (P N : K → K) (hJ : Function.Semiconj J P N)
    (hP : ∀ v j, C (P v) j = vacancyMomentumFrameCut hU (C v j))
    (hN : ∀ v j, C (N v) j = vacancyMomentumFrameCut (measurable_neg hU) (C v j))
    (v : K) :
    RowMomentum.cut x U (insertRealFrameSum F c r D hn hcone x label J C v) =
      insertRealFrameSum F c r D hn hcone x label J C (P v) := by
  have h := (insertRealFrameSum_hasSum F c r D hn hcone x label J C v).mapL (RowMomentum.cut x U)
  have h' := insertRealFrameSum_hasSum F c r D hn hcone x label J C (P v)
  apply h.unique (h'.congr_fun ?_)
  intro j
  let a := insertFrame F (label j) c r x hn D hcone
  let M := x.θ.boundary.symmetry.mate
  have hs := BindingSourceMate.momentumCut x (measurable_neg hU) (a (C (J v) j))
  have he : (fun q : Space3 => -q) ⁻¹' ((fun q : Space3 => -q) ⁻¹' U) = U := by
    ext q
    simp only [mem_preimage, neg_neg]
  rw [he] at hs
  change RowMomentum.cut x U (bindingRealWeight • (a (C v j) + M (a (C (J v) j)))) =
    bindingRealWeight • (a (C (P v) j) + M (a (C (J (P v)) j)))
  rw [map_smul, map_add, ← hs, insertFrame_physical_cut F c r D hn hcone x _ hU,
    insertFrame_physical_cut F c r D hn hcone x _ (measurable_neg hU), ← hP, ← hN, hJ.eq]

theorem insertRealFrameSum_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (P : K → K) (hJ : Function.Commute J P)
    (hP : ∀ v j, C (P v) j =
      vacancyMomentumFrameCoefficientRotation (vacancyLorentzRotation A hA) (C v j))
    (v : K) :
    x.F.boost A (insertRealFrameSum F c r D hn hcone x label J C v) =
      insertRealFrameSum F c r D hn hcone x label J C (P v) := by
  have h := (insertRealFrameSum_hasSum F c r D hn hcone x label J C v).mapL (unitaryOp (x.F.boost A))
  have h' := insertRealFrameSum_hasSum F c r D hn hcone x label J C (P v)
  apply h.unique (h'.congr_fun ?_)
  intro j
  let a := insertFrame F (label j) c r x hn D hcone
  let M := x.θ.boundary.symmetry.mate
  change x.F.boost A (bindingRealWeight • (a (C v j) + M (a (C (J v) j)))) =
    bindingRealWeight • (a (C (P v) j) + M (a (C (J (P v)) j)))
  rw [map_smul, map_add, ← BindingSourceMate.rotation x A hA _,
    insertFrame_rotation F _ c r D hn hcone x A hA,
    insertFrame_rotation F _ c r D hn hcone x A hA, ← hP, ← hP, hJ.eq]

end QG.Scalar.Microscopic.RadialInsertion
