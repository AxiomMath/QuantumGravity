import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLinear
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

/-! Orthogonal sums of the fixed-profile physical slots, with their
conjugate copies in the reflected shapes. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.RadialInsertion

open private frameWave slotWave slotOther from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLinear
open private vacancyShape_neg from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
open private inner_eq_zero_of_sums from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

variable {m : ℕ} (F : VacancyFrameFamily m) (c : Constants) (r D : ℝ)
variable (hn : m + 2 = 5 ∨ m + 2 = 6) (hcone : r ≤ D / 10) (x : Realized c)

private theorem frameWave_support (j : ℕ) (f : Space3 × VacancySO3 → ℂ)
    {k : Shell (m + 2)} (hk : frameWave F j c r D f k ≠ 0) :
    shape k ∈ (F.patch j).side := by
  have ha : frameLift F j c r f ((vacancyTotals c k).2, shape k) ≠ 0 := by
    intro hz
    apply hk
    simp only [frameWave, wave, hz, mul_zero]
  exact (frameLift_support F j c r ha).2

private theorem sector_support {j : ℕ} {f : VacancyMomentumFrameL2 r}
    {k : Shell (m + 2)} {σ : Spins (m + 2)}
    (h : vacancyScalarSector (frameWave F j c r D f) k σ ≠ 0) :
    shape k ∈ (F.patch j).side := by
  apply frameWave_support F c r D j f
  intro hz
  exact h (by simp [vacancyScalarSector, hz])

private theorem mateSector_support {j : ℕ} {f : VacancyMomentumFrameL2 r}
    {k : Shell (m + 2)} {σ : Spins (m + 2)}
    (h : QG.Boson.mateSector (vacancyScalarSector (frameWave F j c r D f)) k σ ≠ 0) :
    shape k ∈ (fun y : Shell (m + 2) => -y) '' (F.patch j).side := by
  have hs : vacancyScalarSector (frameWave F j c r D f) (-k) σ ≠ 0 := by
    intro hz
    exact h (by simp [QG.Boson.mateSector, hz])
  exact ⟨shape (-k), sector_support F c r D hs, by simp only [vacancyShape_neg, neg_neg]⟩

private theorem sectorInner_zero_of_disjoint {n : ℕ} {S T : Set (Shell n)}
    {v w : Sector n} (hST : Disjoint S T)
    (hv : ∀ k σ, v k σ ≠ 0 → shape k ∈ S)
    (hw : ∀ k σ, w k σ ≠ 0 → shape k ∈ T) : sectorInner v w = 0 := by
  unfold sectorInner
  rw [← integral_zero (Shell n)]
  apply integral_congr_ae
  filter_upwards with k
  apply Finset.sum_eq_zero
  intro σ _
  by_cases h : v k σ = 0
  · simp [h]
  · have hw0 : w k σ = 0 := by
      by_contra hw0
      exact Set.disjoint_left.mp hST (hv k σ h) (hw k σ hw0)
    simp [hw0]

theorem insertFrame_orthogonal {j l : ℕ} (hjl : j ≠ l)
    (f g : VacancyMomentumFrameL2 r) :
    ⟪insertFrame F j c r x hn D hcone f, insertFrame F l c r x hn D hcone g⟫_ℂ = 0 := by
  rw [vacancyFock_pairing x.F (slotWave F j c r D hn hcone x f)
    (slotWave F l c r D hn hcone x g) (slotOther F l c r D hn hcone x g)]
  exact sectorInner_zero_of_disjoint
    ((F.apart hjl).mono Set.subset_union_left Set.subset_union_left)
    (fun _ _ => sector_support F c r D) (fun _ _ => sector_support F c r D)

private theorem reflected_other (j : ℕ) (f : VacancyMomentumFrameL2 r)
    (n : ℕ) (hn' : n ≠ m + 2) :
    x.F.wave n (x.θ.boundary.symmetry.mate (insertFrame F j c r x hn D hcone f)) =ᵐ[volume] 0 := by
  have h := vacancyFock_wave_mate x.F x.θ.boundary.symmetry
    (insertFrame F j c r x hn D hcone f) n
  have h' := QG.Boson.mateSector_congr (slotOther F j c r D hn hcone x f n hn')
  exact h.trans (h'.trans (Filter.EventuallyEq.of_eq (by ext k σ; simp [QG.Boson.mateSector])))

theorem insertFrame_reflected_orthogonal (j l : ℕ) (f g : VacancyMomentumFrameL2 r) :
    ⟪insertFrame F j c r x hn D hcone f,
      x.θ.boundary.symmetry.mate (insertFrame F l c r x hn D hcone g)⟫_ℂ = 0 := by
  have h := (vacancyFock_wave_mate x.F x.θ.boundary.symmetry
    (insertFrame F l c r x hn D hcone g) (m + 2)).trans
    (QG.Boson.mateSector_congr (slotWave F l c r D hn hcone x g))
  rw [vacancyFock_pairing x.F (slotWave F j c r D hn hcone x f) h
    (reflected_other F c r D hn hcone x l g)]
  exact sectorInner_zero_of_disjoint (F.opposite j l)
    (fun _ _ => sector_support F c r D) (fun _ _ => mateSector_support F c r D)

variable {ι : Type*} (label : ι ↪ ℕ)

private theorem frameSlots_orthogonal :
    OrthogonalFamily ℂ (fun _ : ι => VacancyMomentumFrameL2 r)
      (fun j => insertFrameLinear F (label j) c r D hn hcone x) := by
  intro j l hjl f g
  exact insertFrame_orthogonal F c r D hn hcone x (fun h => hjl (label.injective h)) f g

/-- The strong orthogonal sum inside the selected physical shape slots. -/
def insertFrameSum : lp (fun _ : ι => VacancyMomentumFrameL2 r) 2 →ₗᵢ[ℂ] x.H.E :=
  (frameSlots_orthogonal F c r D hn hcone x label).linearIsometry

theorem insertFrameSum_hasSum (f : lp (fun _ : ι => VacancyMomentumFrameL2 r) 2) :
    HasSum (fun j => insertFrame F (label j) c r x hn D hcone (f j))
      (insertFrameSum F c r D hn hcone x label f) :=
  (frameSlots_orthogonal F c r D hn hcone x label).hasSum_linearIsometry f

theorem insertFrameSum_reflected_orthogonal
    (f g : lp (fun _ : ι => VacancyMomentumFrameL2 r) 2) :
    ⟪insertFrameSum F c r D hn hcone x label f,
      x.θ.boundary.symmetry.mate (insertFrameSum F c r D hn hcone x label g)⟫_ℂ = 0 := by
  let M := bindingRealFockMate x.θ.boundary.symmetry
  have hf := insertFrameSum_hasSum F c r D hn hcone x label f
  have hg := (insertFrameSum_hasSum F c r D hn hcone x label g).map
    M.toLinearEquiv.toLinearMap.toAddMonoidHom M.continuous
  exact inner_eq_zero_of_sums x hf hg
    (fun j l => insertFrame_reflected_orthogonal F c r D hn hcone x (label j) (label l) _ _)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
variable (C : K →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 r) 2)

/-- The real isometry obtained from the fixed radial profile in each
shape slot and its conjugate partner. -/
def insertRealFrameSum : K →ₗᵢ[ℂ] x.H.E :=
  bindingRealInsert J (bindingRealFockMate x.θ.boundary.symmetry)
    ((insertFrameSum F c r D hn hcone x label).comp C)
    (fun v w => insertFrameSum_reflected_orthogonal F c r D hn hcone x label (C v) (C w))

theorem insertRealFrameSum_mate (hJ : Function.Involutive J) (v : K) :
    x.θ.boundary.symmetry.mate (insertRealFrameSum F c r D hn hcone x label J C v) =
      insertRealFrameSum F c r D hn hcone x label J C (J v) :=
  bindingRealInsert_mate J (bindingRealFockMate x.θ.boundary.symmetry)
    ((insertFrameSum F c r D hn hcone x label).comp C)
    (fun v w => insertFrameSum_reflected_orthogonal F c r D hn hcone x label (C v) (C w))
    hJ x.θ.boundary.symmetry.involutive v

end QG.Scalar.Microscopic.RadialInsertion
