import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOccupation

/-! Unit-spectator coordinates for the scalar input and the mixed
tensor-scalar pair on the original shell measure. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private SplitPlane incidentMeasure splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private pairMomenta pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private ae_symmetrize_congr from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation

variable {H : Hilbert}

private def physicalUnitEquiv (α : Type*) [MeasurableSpace α] : α ≃ᵐ α × Unit where
  toFun x := (x,())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv := by rintro ⟨x,⟨⟩⟩; rfl
  measurable_toFun := measurable_id.prodMk measurable_const
  measurable_invFun := measurable_fst

private theorem physicalUnit_preserving {α : Type*} [MeasureSpace α] [SFinite (volume : Measure α)] :
    MeasurePreserving (physicalUnitEquiv α) volume ((volume : Measure α).prod spectator) :=
  ⟨(physicalUnitEquiv α).measurable, (Measure.prod_dirac ()).symm⟩

private def physicalSingle : Shell 1 ≃ᵐ Space3 × Unit :=
  (MeasurableEquiv.funUnique (Fin 1) Space3).trans (physicalUnitEquiv Space3)

private theorem physicalSingle_preserving :
    MeasurePreserving physicalSingle volume (incidentMeasure spectator) :=
  physicalUnit_preserving.comp (volume_preserving_funUnique (Fin 1) Space3)

private def physicalPair : Shell 2 ≃ᵐ SplitPlane × Unit :=
  pairMomenta.trans (physicalUnitEquiv SplitPlane)

private theorem physicalPair_preserving :
    MeasurePreserving physicalPair volume (splitMeasure spectator) :=
  physicalUnit_preserving.comp pairMomenta_preserving

private theorem physicalLp_inverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℂ e he
      (Lp.compMeasurePreservingₗᵢ ℂ e.symm (he.symm e) f) = f := by
  let g := Lp.compMeasurePreservingₗᵢ ℂ e.symm (he.symm e) f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving g he,
    he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f (he.symm e))]
    with k hk hg
  change Lp.compMeasurePreservingₗᵢ ℂ e he g k = f k
  exact hk.trans (hg.trans (by simp))

def rareReturn_ordered_physicalSingleCoord (S : Sectors H) :
    H.E →L[ℂ] Lp ℂ 2 (incidentMeasure spectator) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (physicalSingle_preserving.symm physicalSingle)).toContinuousLinearMap.comp
    (spinCoord S 1 (fun _ => sc))

def rareReturn_ordered_physicalPairCoord (S : Sectors H) (i j : Axis) :
    H.E →L[ℂ] Lp ℂ 2 (splitMeasure spectator) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (physicalPair_preserving.symm physicalPair)).toContinuousLinearMap.comp
    (spinCoord S 2 ![tt i j,sc])

theorem rareReturn_ordered_physicalSingleCoord_ae (S : Sectors H) (u : H.E) :
    rareReturn_ordered_physicalSingleCoord S u =ᵐ[incidentMeasure spectator]
      fun x => S.wave 1 u (fun _ => x.1) (fun _ => sc) :=
  (Lp.coeFn_compMeasurePreserving _ (physicalSingle_preserving.symm physicalSingle)).trans
    ((physicalSingle_preserving.symm physicalSingle).quasiMeasurePreserving.ae_eq_comp
      (spinCoord_ae S u (fun _ => sc)))

theorem rareReturn_ordered_physicalPairCoord_ae (S : Sectors H) (i j : Axis) (u : H.E) :
    rareReturn_ordered_physicalPairCoord S i j u =ᵐ[splitMeasure spectator]
      fun z => S.wave 2 u ![z.1.1,z.1.2] ![tt i j,sc] :=
  (Lp.coeFn_compMeasurePreserving _ (physicalPair_preserving.symm physicalPair)).trans
    ((physicalPair_preserving.symm physicalPair).quasiMeasurePreserving.ae_eq_comp
      (spinCoord_ae S u ![tt i j,sc]))

/-- Adjoint of the incident scalar coordinate, with the exact wave and
no normalization change from the trivial spectator. -/
theorem rareReturn_ordered_physicalSingleAdjoint_wave (S : Sectors H)
    (f : Lp ℂ 2 (incidentMeasure spectator)) :
    (S.wave 1 ((rareReturn_ordered_physicalSingleCoord S).adjoint f) =ᵐ[volume]
      fun k s => if s = (fun _ => sc) then f (k 0,()) else 0) ∧
    ∀ m, m ≠ 1 → S.wave m ((rareReturn_ordered_physicalSingleCoord S).adjoint f) =ᵐ[volume] 0 := by
  classical
  let J : Lp ℂ 2 (incidentMeasure spectator) →ₗᵢ[ℂ] SpinWave 1 :=
    Lp.compMeasurePreservingₗᵢ ℂ physicalSingle physicalSingle_preserving
  let g (s : Spins 1) : SpinWave 1 := if s = (fun _ => sc) then J f else 0
  have hg : (fun k s => g s k) =ᵐ[volume] fun k s =>
      if s = (fun _ => sc) then f (k 0,()) else 0 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f physicalSingle_preserving,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 1))] with k hk h₀
    funext s
    by_cases h : s = (fun _ => sc)
    · change J f k = f (k 0,()) at hk
      simpa only [g, ite_eq_left h] using hk
    · simp only [g, ite_eq_right h, h₀, Pi.zero_apply]
  have hOrdered : Ordered (fun k s => g s k) := by
    refine ⟨fun _ => Lp.memLp _, hg.mono fun k hk s j => ?_⟩
    have hz (i l : Axis) : g (Function.update s j (tt i l)) k = 0 := by
      have hn : Function.update s j (tt i l) ≠ (fun _ => sc) := by
        intro h
        have he := congrFun h j
        simp [Function.update_self, tt, sc] at he
      exact (congrFun hk _).trans (ite_eq_right hn)
    exact ⟨fun i l => by simp only [hz], by simp only [hz, Finset.sum_const_zero],
      fun l => by simp only [hz, mul_zero, Finset.sum_const_zero]⟩
  obtain ⟨v, hv, hv₀, _⟩ := rareReturn_liftOccupation S g hOrdered
  have hEq : (rareReturn_ordered_physicalSingleCoord S).adjoint f = v := by
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, rareReturn_ordered_physical_pairing S g hv hv₀]
    have hsum (s : Spins 1) :
        ⟪spinCoord S 1 s u, g s⟫_ℂ = if s = (fun _ => sc)
          then ⟪spinCoord S 1 (fun _ => sc) u, J f⟫_ℂ else 0 := by
      by_cases hs : s = (fun _ => sc) <;> simp [g, hs]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let A := rareReturn_ordered_physicalSingleCoord S
    have hA : J (A u) = spinCoord S 1 (fun _ => sc) u :=
      physicalLp_inverse physicalSingle physicalSingle_preserving _
    rw [← hA]
    exact (J.inner_map_map _ _).symm
  rw [hEq]
  refine ⟨hv.trans ((ae_symmetrize_congr hg).trans ?_), hv₀⟩
  have hσ (σ : Equiv.Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
  apply ae_of_all
  intro k
  funext s
  simp [symmetrize, hσ]

end QG.Scalar.Fields
