import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingWeights
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSectorAverage
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSectorRow
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentAssembly

/-! Literal shifted-row membership of the full high digit in each
travelling occupation. Both marker normalizations are retained in the
coefficient of the same physical section. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.ScalarModel hiding assemble
open QG.Canonical.ReserveFibre (symmetrization)
open QG.Canonical.BindingRanges (rowSpan)
open scoped Classical InnerProductSpace

set_option maxHeartbeats 1000000

namespace QG.Scalar.Binding.PrivateMovingSection

open MovingBlockSymmetrization
open MovingShiftedRow (orderedTerm mem_rowSpan_of_sectionWave symmetrize_eq_sectionWave)
open private cast_symmetrize symmetrize_congr cast_wave_ae from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow
open private piece piece_valid from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly
open private sectorInner_sum_right from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentAssembly
open private rowSubmodule_closed from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
open PrivateSector (Weight weighted Allowed)
open PrivateMovingBridge (raw)
open PrivateSchedule (Schedule digits)
open PrivateMovingCell
open MovingFillingFamilies (ActiveCell)

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b}
    {ι : Type} [Fintype ι] {n l t h : ℕ} {τ : ℝ}

private theorem symmetrize_sum (u : ι → Sector n) :
    symmetrize (∑ i, u i) = ∑ i, symmetrize (u i) := by
  funext k σ
  simp only [symmetrize, Finset.sum_apply]
  rw [Finset.sum_comm,Finset.sum_div]

private theorem section_sum (p : Body.Calibration b) (x : Realized c)
    (a : Cell) (g : ι → Space3 → Sector n) :
    (∑ i, Body.sectionWave p x a.scale true true Set.univ (g i)) =
      Body.sectionWave p x a.scale true true Set.univ (∑ i, g i) := by
  funext k σ
  simp only [Body.sectionWave, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  split <;> simp [Finset.mul_sum]

private theorem cast_sum (e : n = l) (u : ι → Sector n) :
    (e ▸ ∑ i, u i : Sector l) = ∑ i, (e ▸ u i : Sector l) := by
  cases e
  rfl

private theorem sum_ae {u v : ι → Sector n} (h : ∀ i, u i =ᵐ[volume] v i) :
    (∑ i, u i) =ᵐ[volume] ∑ i, v i := by
  filter_upwards [ae_all_iff.mpr h] with k hk
  simp only [Finset.sum_apply,hk]

private theorem cast_ae (e : n = l) {u v : Sector n} (h : u =ᵐ[volume] v) :
    (e ▸ u : Sector l) =ᵐ[volume] (e ▸ v : Sector l) := by
  cases e
  exact h

private theorem smul_ae (z : ℂ) {u v : Sector n} (h : u =ᵐ[volume] v) :
    z • u =ᵐ[volume] z • v :=
  h.mono fun _ hk => by simp only [Pi.smul_apply,hk]

variable (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

abbrev innerCount := (layout S hm a).n + (layout S hm a).l

abbrev count := innerCount S hm a + 3

abbrev residual (t : ℕ) := t + (a.val.hardCount + innerCount S hm a)

/-- The full primary marker is factored out after the outer average.
The coefficient is allowed to depend on its total momentum. -/
theorem weighted_section {A : Weight t a.val.hardCount} (hA : Allowed c a.val A)
    (i : Fin (digits S m)) (β : ℂ) :
    ∃ g : Space3 → Sector (residual S hm a t),
      (PrivateSector.size t a.val.hardCount (innerCount S hm a) ▸
        (β • symmetrize (weighted c A (PrivateMovingCell.fill S hm a (count S hm a) i))) :
        Sector (t + (a.val.hardCount + innerCount S hm a) + 3)) =ᵐ[volume]
      Body.sectionWave p x a.val.scale true true Set.univ g := by
  let D := layout S hm a
  have ha := large S hm a
  obtain ⟨u,_,_,_,hu,hv⟩ := (marked S hm a (ket i)).2.2.2
  obtain ⟨g,hg⟩ := PrivateSectorRow.exists_orderedTerm hA hu
    (S.large.trans ha) ha a.property.2 (S.bands _ ha)
    (by linarith [S.constant]) S.width.2 (S.floor _ ha) D.degree (S.primary _ ha)
  let hsize := PrivateSector.size t a.val.hardCount (innerCount S hm a)
  have hsum := PrivateSectorAverage.symmetrize_weighted_assemble c A _ _
    ((fill_ae S hm a i _).trans hv)
  have he := cast_ae hsize (smul_ae β hsum)
  rw [smul_smul,cast_symmetrize hsize
    (weighted c A (addSlot (x.F.wave (D.n+D.l) u) (PrivateFockMarker.wave c true a.val.scale τ)))
    (β * (symmetrization (D.n+D.l) 0 3 : ℂ))] at he
  exact ⟨_,he.trans (symmetrize_eq_sectionWave (x := x) _ hg)⟩

variable (v : MovingCellCoefficients.State a.val c S.first (digits S m)) (hs : PrivateMovingWeights.Supported S hm a v)

include hs in
theorem sector_read (t : ℕ) :
    ∃ g : Space3 → Sector (residual S hm a t),
      (PrivateSector.size t a.val.hardCount (innerCount S hm a) ▸
        assemble (orderedCoefficient (raw S hm a v t (count S hm a))) :
        Sector (t + (a.val.hardCount + innerCount S hm a) + 3)) =ᵐ[volume]
      Body.sectionWave p x a.val.scale true true Set.univ g := by
  obtain ⟨A,hA,he⟩ := PrivateMovingWeights.weights S hm a v hs t
  let β := (symmetrization t a.val.hardCount (count S hm a) : ℂ)
  choose g hg using fun i => weighted_section S hm a (hA i) i β
  have e := cast_ae (PrivateSector.size t a.val.hardCount (innerCount S hm a))
    (smul_ae β (symmetrize_congr (he (count S hm a))))
  rw [symmetrize_sum,Finset.smul_sum] at e
  refine ⟨∑ i, g i,?_⟩
  rw [← section_sum]
  have heq := cast_sum (PrivateSector.size t a.val.hardCount (innerCount S hm a))
    (fun i => β • symmetrize (weighted c (A i) (PrivateMovingCell.fill S hm a (count S hm a) i)))
  exact e.trans ((EventuallyEq.of_eq heq).trans (sum_ae hg))

include hs in
theorem off (t j : ℕ) (hj : j ≠ count S hm a) :
    assemble (orderedCoefficient (raw S hm a v t j)) =ᵐ[volume] 0 := by
  obtain ⟨A,_,he⟩ := PrivateMovingWeights.weights S hm a v hs t
  have hf (i : Fin (digits S m)) : PrivateMovingCell.fill S hm a j i = 0 := by
    funext k σ
    exact not_ne_iff.mp fun h => hj (support S hm a h).1
  have hzero : orderedCoefficient (raw S hm a v t j) =ᵐ[volume] 0 := by
    apply (he j).trans
    refine EventuallyEq.of_eq (Finset.sum_eq_zero fun i _ => ?_)
    rw [hf]
    funext k σ
    simp [weighted,orderedCoefficient]
  filter_upwards [symmetrize_congr hzero] with k hk
  funext σ
  simp only [assemble,Pi.smul_apply,hk,symmetrize,Pi.zero_apply,Finset.sum_const_zero,zero_div,smul_zero]

include hs in
/-- The shifted-row conclusion applies to the actual physical isometry
on every vector, including infinite superpositions of travelling counts. -/
theorem membership (hg : AdmissibleOccupations (movingBands c a.val.scale) (raw S hm a v)) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg ∈
      rowSpan x p a.val.scaleIndex true Set.univ := by
  let H := RowTableSpectrum.rowSubmodule p x a.val.scaleIndex true Set.univ
  let V := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg
  have hH : (H : Set x.H.E) = rowSpan x p a.val.scaleIndex true Set.univ :=
    RowTableSpectrum.rowSubmodule_coe p x _ _ _
  have : CompleteSpace H := (rowSubmodule_closed p x _ _ _).completeSpace_coe
  rw [← hH]
  change V ∈ H
  rw [← H.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro u hu
  rw [← (x.F.inner u V).tsum_eq]
  suffices ∀ j, sectorInner (x.F.wave j u) (x.F.wave j V) = 0 by simp only [this,tsum_zero]
  intro j
  have hV : x.F.wave j V =ᵐ[volume] occupationSector (raw S hm a v) j :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg j
  rw [QG.Boson.sectorInner_congr EventuallyEq.rfl hV,occupationSector,
    sectorInner_sum_right _ _ (x.F.valid j u).1 (fun q => (piece_valid hg q).1)]
  refine Finset.sum_eq_zero fun q _ => ?_
  rcases q with ⟨⟨t,l⟩,rfl⟩
  change sectorInner (x.F.wave (t + (a.val.hardCount + l)) u)
    (assemble (orderedCoefficient (raw S hm a v t l))) = 0
  by_cases h : l = count S hm a
  · subst l
    obtain ⟨w,hw,hzero⟩ := vacancyFock_singleSector x.F (assemble_valid (hg.blocks t (count S hm a)))
    obtain ⟨g,hg'⟩ := sector_read S hm a v hs t
    have hsize := PrivateSector.size t a.val.hardCount (innerCount S hm a)
    have hmem : w ∈ rowSpan x p a.val.scaleIndex true Set.univ :=
      mem_rowSpan_of_sectionWave (fun j hj => hzero j (fun h => hj (h.trans hsize)))
        ((cast_wave_ae hsize hw).trans hg')
    rw [← hH] at hmem
    exact (vacancyFock_pairing x.F (v := u) EventuallyEq.rfl hw hzero).symm.trans
      (Submodule.inner_left_of_mem_orthogonal hmem hu)
  · rw [QG.Boson.sectorInner_congr EventuallyEq.rfl (off S hm a v hs t l h)]
    simp [sectorInner]

end QG.Scalar.Binding.PrivateMovingSection
