import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral

/-! The finite colour-prefix return into the scalar occupation. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator unitIncident_fst_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private theorem ordered_lp_sum_support {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} (I : Finset ι) (F : ι → Lp ℂ 2 μ) {P : α → Prop}
    (hF : ∀ i ∈ I, ∀ᵐ x ∂μ, F i x ≠ 0 → P x) :
    ∀ᵐ x ∂μ, (∑ i ∈ I, F i) x ≠ 0 → P x := by
  classical
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ I, F i x ≠ 0 → P x :=
    (ae_all_iff.mpr fun i => ae_all_iff.mpr (hF i))
  filter_upwards [Lp.coeFn_finsetSum I F, hall] with x hx ha hn
  by_contra hp
  apply hn
  rw [hx, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => by by_contra h; exact hp (ha i hi h)

def rareReturn_ordered_scalarReturn (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (A B : Finset ℕ) (f : Lp ℂ 2 (volume : Measure Space3)) :
    Lp ℂ 2 (incidentMeasure spectator) :=
  let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
  ∑ i : Axis, ∑ j : Axis, ∑ a ∈ A, ∑ b ∈ B,
    (rareReturn_gapMixedBlock spectator c cut D b i j).adjoint
      (rareReturn_gapMixedBlock spectator c cut D a i j g)

/-- An exact scalar return wave identifies the one-particle part of a
second column. Summing the matching spin entries costs nine and the
comoving energy weight uses only the original incident radius. -/
theorem rareReturn_ordered_scalarReturn_price (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Hilbert} (S : Sectors H) (A B : Finset ℕ) {L R W p : ℝ},
      0 < L → 0 ≤ R → 0 ≤ W → 0 ≤ p →
      (∀ n ∈ A ∪ B, gapStageWidth D (cutDyad D.first n) ≤ W) →
      ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
      (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
      ∀ {v : H.E},
      (S.wave 1 v =ᵐ[volume] fun k s =>
        if s = (fun _ => sc) then rareReturn_ordered_scalarReturn c cut D A B f (k 0, ()) else 0) →
      (∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) →
      (S.fock (L*c.hbar)).energy.graphBound p v
        (((1+c.hbar*R)^p * ((A.card : ℝ) * (B.card : ℝ) * C * W^8 * R^2) * ‖f‖)/L^2) := by
  obtain ⟨C, hC, hbound⟩ := rareReturn_ordered_mixedReturn_sum_norm spectator c cut D
  refine ⟨9*C, by positivity, ?_⟩
  intro H S A B L R W p hL hR hW hp hw f hf v hv hv₀
  let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
  have hgNorm : ‖g‖ = ‖f‖ := LinearIsometry.norm_map _ _
  have hg : ∀ᵐ x ∂incidentMeasure spectator, g x ≠ 0 → ‖x.1‖ ≤ R/L := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving,
      unitIncident_fst_preserving.quasiMeasurePreserving.ae hf] with x hx hx'
    change g x = f x.1 at hx
    rwa [hx]
  let F (i j : Axis) (a b : ℕ) :=
    (rareReturn_gapMixedBlock spectator c cut D b i j).adjoint
      (rareReturn_gapMixedBlock spectator c cut D a i j g)
  let P := (A.card : ℝ) * (B.card : ℝ) * C * W^8 * (R^2/L^2) * ‖f‖
  have hF (i j : Axis) : ‖∑ a ∈ A, ∑ b ∈ B, F i j a b‖ ≤ P := by
    simpa only [F, P, hgNorm] using hbound A B i j i j hL hR hW hw g hg
  have hN : ‖rareReturn_ordered_scalarReturn c cut D A B f‖ ≤ 9*P := by
    change ‖∑ i : Axis, ∑ j : Axis, ∑ a ∈ A, ∑ b ∈ B, F i j a b‖ ≤ _
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, P :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hF i j))
      _ = _ := by simp [Fintype.card_fin]; ring
  have hSupp : ∀ᵐ x ∂incidentMeasure spectator,
      rareReturn_ordered_scalarReturn c cut D A B f x ≠ 0 → ‖x.1‖ ≤ R/L := by
    apply ordered_lp_sum_support
    intro i _
    apply ordered_lp_sum_support
    intro j _
    apply ordered_lp_sum_support
    intro a _
    apply ordered_lp_sum_support
    intro b _
    exact rareReturn_ordered_mixedReturn_support spectator c cut D a b i j i j g hg
  obtain ⟨w, hw', hwN⟩ := rareReturn_ordered_scalarWave_price S c hL hR hp _ hv hv₀ hSupp
  refine ⟨w, hw', hwN.trans ((mul_le_mul_of_nonneg_left hN (by positivity [c.quantum])).trans_eq ?_)⟩
  dsimp only [P]
  ring

end QG.Scalar.Fields
