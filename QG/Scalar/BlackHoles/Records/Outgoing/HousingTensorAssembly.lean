import QG.Scalar.BlackHoles.Records.Outgoing.HousingProductEnergy
import QG.Scalar.BlackHoles.Records.Outgoing.MassNormalizedPin
import QG.Spectral.Weights

/-! Assembly on the entire canonical number-cut soft sector. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {C δ : ℝ}

/-- Placement on the same `Housing` at every retained level and on the full soft cut.
The strict frequency support is a wave condition on the common body carrier. -/
structure HousingHighBody (G : Housing M d R s₀ C δ) where
  body : Hilbert
  bodyIso : Iso body x.H
  disjoint : ∀ v n, ∀ᵐ k : Shell n ∂volume,
    (∃ i, frequency c (k i) ≤ 3 * bandwidth R) → x.F.wave n (bodyIso v) k = 0
  level : ∀ s : Fin (s₀+1), Iso (Level d R s.val) body
  identified : ∀ s u (w : (housingSoftSpace x R d.ζ).E),
    (housingFrequencySplit x R).pair
        (housingBodyToHighFock x R bodyIso disjoint (level s u))
        (housingCutToLowFock x R d.ζ w) = G.V s.val u (housingSoftIso x R d.ζ w)
  hard : ∀ (s : Fin (s₀+1)) u (w : (housingSoftSpace x R d.ζ).E),
    G.V s.val u (housingSoftIso x R d.ζ w) ∈ hardRow p x M.first

variable (G : Housing M d R s₀ C δ)

/-- The actual physical column at one retained digit and an arbitrary soft vector. -/
def housingPhysicalColumn (r : LevelIndex d R s₀) (v : (housingSoftSpace x R d.ζ).E) : x.H.E :=
  x.J (G.V r.1.val (ket r.2) (housingSoftIso x R d.ζ v))

/-- The raised grid energy plus the complete ordinary soft energy in mass units. -/
def housingGridColumn (hR : 0 < R) (r : LevelIndex d R s₀)
    (v : (housingSoftSpace x R d.ζ).E) : x.H.E :=
  x.J (raised d R r.1.val • G.V r.1.val (ket r.2) (housingSoftIso x R d.ζ v) +
    G.V r.1.val (ket r.2) (housingSoftIso x R d.ζ (housingSoftEnergy x R d.ζ hR v)))

/-- A common defect in mass units on the installed physical columns. The estimate
is the operator norm on the original physical Hilbert space. -/
structure HousingGraphDefect (hR : 0 < R) where
  defect : Op x.H
  norm_le : ‖defect‖ ≤ δ
  bareGraph : ∀ r v, Graph (housingMassSpectrum x).operator (housingPhysicalColumn G r v)
    (housingGridColumn G hR r v + defect (housingPhysicalColumn G r v) -
      G.correction (housingPhysicalColumn G r v))

/-- A defect given only on an isometrically installed product extends by zero
with the same bound on the physical space. -/
def housingGraphDefect_of_isometricRange {hR : 0 < R} {K : Hilbert}
    (V : Iso K x.H) (T : Between K x.H) (hT : ‖T‖ ≤ δ)
    (u : LevelIndex d R s₀ → (housingSoftSpace x R d.ζ).E → K.E)
    (hu : ∀ r v, V (u r v) = housingPhysicalColumn G r v)
    (hgraph : ∀ r v, Graph (housingMassSpectrum x).operator (V (u r v))
      (housingGridColumn G hR r v + T (u r v) - G.correction (V (u r v)))) :
    HousingGraphDefect G hR where
  defect := T.comp V.toContinuousLinearMap.adjoint
  norm_le := by
    have hV : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact V.norm_toContinuousLinearMap_le
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hV (norm_nonneg T)).trans (by simpa only [mul_one] using hT))
  bareGraph := by
    intro r v
    rw [← hu r v, ContinuousLinearMap.comp_apply]
    have hleft : V.toContinuousLinearMap.adjoint (V (u r v)) = u r v :=
      DFunLike.congr_fun V.adjoint_comp_self (u r v)
    rw [hleft]
    exact hgraph r v

/-- The tuned graph on a coherent finite sum, with the same relative bound even
for repeated indices and cancellations in the physical input. -/
theorem housing_resonance_of_graphDefect {hR : 0 < R} (D : HousingGraphDefect G hR)
    (N : ℕ) (r : Fin N → LevelIndex d R s₀) (v : Fin N → (housingSoftSpace x R d.ζ).E) :
    let input := ∑ i, housingPhysicalColumn G (r i) (v i)
    let target := ∑ i, housingGridColumn G hR (r i) (v i)
    ∃ y, Graph G.energy.operator input y ∧ ‖y - target‖ ≤ δ * ‖input‖ := by
  let a := fun i => housingPhysicalColumn G (r i) (v i)
  let w := fun i => housingGridColumn G hR (r i) (v i)
  have hg (i : Fin N) : Graph G.energy.operator (a i) (w i + D.defect (a i)) :=
    (G.tune.2.2 _ _).mpr ((housingMassSpectrum_graph x _ _).mp (D.bareGraph (r i) (v i)))
  have hs : Graph G.energy.operator (∑ i, a i) (∑ i, (w i + D.defect (a i))) := by
    simpa only [one_smul] using QG.Spectral.graphSum Finset.univ (fun _ : Fin N => (1 : ℂ)) hg
  rw [Finset.sum_add_distrib, ← map_sum] at hs
  refine ⟨_, hs, ?_⟩
  change ‖(∑ i, w i) + D.defect (∑ i, a i) - (∑ i, w i)‖ ≤ δ * ‖∑ i, a i‖
  rw [add_sub_cancel_left]
  exact (D.defect.le_opNorm _).trans (mul_le_mul_of_nonneg_right D.norm_le (norm_nonneg _))

/-- The full canonical tensor certificate from the explicit high body placement
and a physical graph defect for the same housing. -/
def housingTensor_of_highBody (hf : Assigned x f) {hR : 0 < R}
    (B : HousingHighBody G) (D : HousingGraphDefect G hR) : HousingTensor G := by
  let hex := exists_housingProduct x R d.ζ B.bodyIso B.disjoint
  let L := hex.choose
  let J := hex.choose_spec.choose
  let U := hex.choose_spec.choose_spec.choose
  have hpair := hex.choose_spec.choose_spec.choose_spec
  exact {
    body := B.body
    modes := housingSoftSpace x R d.ζ
    FockProduct := L
    split := J
    bodyIso := B.bodyIso
    softIso := housingSoftIso x R d.ζ
    product := U
    softSpace := housingSoftIso_range x R d.ζ
    disjoint := B.disjoint
    tensor := fun v w n => by
      rw [hpair]
      exact housingFrequencySplit_wave x R _ _ n
    level := B.level
    identified := fun s u w => (hpair _ _).trans (B.identified s u w)
    hard := B.hard
    softVacuum := housingSoftVacuum x R d.ζ
    vacuum := housingSoftIso_vacuum x R d.ζ
    physicalVacuum := housingSoftIso_physicalVacuum x R d.ζ hf
    energy := housingSoftEnergy x R d.ζ hR
    ordinaryEnergy := housingSoftEnergy_graph x R d.ζ hR
    resonance := housing_resonance_of_graphDefect G D }

end QG.Scalar.Records
