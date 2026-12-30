import QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Removal
open QG.Boson.TensorTests (screenCoordinate)
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private wickVertexCubeKernelSpin wickVertexCubeKernelWave from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private dm_zero_probability from QG.Boson.Removal.Linear
open private physicalMixedOrdered physicalMixedOrdered_ae from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening
open private orderedMixedRow from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpinRows
open private incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private physicalUnit_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates

variable {H : Hilbert}

private def isScalarSingleWave (v : Sector 1) : Prop :=
  ∀ᵐ k ∂volume, ∀ d : Spins 1, d 0 ≠ sc → v k d = 0

private theorem join_empty {d : ℕ} (a : Modes d) (x : Modes 0) : join a x = a := by
  apply Prod.ext
  · funext j
    exact Fin.append_left a.1 x.1 j
  · funext j
    exact Fin.append_left a.2 x.2 j

private theorem raw_two_empty (u : Sector 2) (x : Modes 2) (e : Modes 0) :
    raw (n := 0) u x e = (Real.sqrt 2 : ℂ) * u x.1 x.2 := by
  rw [raw, join_empty]
  norm_num

private theorem raw_one_empty (u : Sector 1) (x : Modes 1) (e : Modes 0) :
    raw (n := 0) u x e = u x.1 x.2 := by
  rw [raw, join_empty]
  norm_num

private theorem wickShell_pair_projection :
    MeasurePreserving (fun p : RegularWickShellCoordinates 0 => regularPairChart p.2)
      (relativeEntry_wickShellMeasure 0) (dm 2) := by
  let _ := dm_zero_probability
  exact regularPairChart_preserving.comp measurePreserving_snd

private theorem wickShell_single_pullback :
    QuasiMeasurePreserving (fun p : RegularWickShellCoordinates 0 => p.2.1)
      (relativeEntry_wickShellMeasure 0) (volume : Measure Space3) :=
  quasiMeasurePreserving_fst.comp quasiMeasurePreserving_snd

private theorem scalar_at_contact {v : Sector 1} (hv : isScalarSingleWave v) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 0,
      ∀ d : Spins 1, d 0 ≠ sc → v (fun _ => p.2.1) d = 0 := by
  exact wickShell_single_pullback.ae
    (((volume_preserving_funUnique (Fin 1) Space3).symm
      (MeasurableEquiv.funUnique (Fin 1) Space3)).quasiMeasurePreserving.ae hv)

private theorem scalarCoord_at_contact (S : Sectors H) (v : H.E) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 0,
      rareReturn_ordered_physicalSingleCoord S v (p.2.1, ()) =
        S.wave 1 v (fun _ => p.2.1) (fun _ => sc) := by
  exact wickShell_single_pullback.ae
    (physicalUnit_preserving.quasiMeasurePreserving.ae
      (rareReturn_ordered_physicalSingleCoord_ae S v))

private def orderedContact (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (u v : H.E) (x : Modes 2) : ℂ :=
  conj (S.wave 2 u x.1 x.2) * physicalMixedOrdered S c cut D n x.2 v x.1

private theorem cartesianShellContact_scalar_ae (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hv : isScalarSingleWave (S.wave 1 v)) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 0,
      (Real.sqrt s : ℂ) * cartesianShellContact c R D.rho ℓ s (S.wave 2 u) (S.wave 1 v) p =
        ((Complex.I * (c.hbar : ℂ)) * (Real.sqrt 2 : ℂ)) *
          orderedContact S c cut D n u v (regularPairChart p.2) := by
  intro s ℓ
  have hk : ∀ᵐ k ∂(volume : Measure Space3), k ≠ 0 :=
    QG.Boson.ae_momentum_ne_zero
  have hF := wickShell_pair_projection.quasiMeasurePreserving.ae
    (quasiMeasurePreserving_fst.ae (physicalMixedOrdered_ae S c cut D n v))
  filter_upwards [scalar_at_contact hv, scalarCoord_at_contact S v,
    wickVertexCube_contact_ae hk 0, hF] with p hp hSingle hn hF'
  let x := regularPairChart p.2
  let d₀ : Spins 1 := fun _ => sc
  let q := wickVertexContactMomenta p
  have hSpin (d : Spins 1) (hd : d ≠ d₀) : d 0 ≠ sc := by
    contrapose! hd
    funext j
    fin_cases j
    exact hd
  have hRaw (d : Spins 1) :
      wickVertexCubeKernelWave (m := 0) (S.wave 2 u) (S.wave 1 v) d p =
        conj ((Real.sqrt 2 : ℂ) * S.wave 2 u x.1 x.2) * S.wave 1 v (fun _ => p.2.1) d := by
    unfold wickVertexCubeKernelWave
    rw [raw_two_empty, raw_one_empty]
  have hDrop (a : Fin 3 → Component) :
      (∑ d : Spins 1, (∏ j, screenCoordinate (a j) (wickVertexMomenta q j)
        (wickVertexCubeKernelSpin d p j)) *
          wickVertexCubeKernelWave (m := 0) (S.wave 2 u) (S.wave 1 v) d p) =
      (∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (![x.2 0, x.2 1, sc] j)) *
        (conj ((Real.sqrt 2 : ℂ) * S.wave 2 u x.1 x.2) *
          S.wave 1 v (fun _ => p.2.1) d₀) := by
    rw [Finset.sum_eq_single d₀]
    · rw [hRaw]
      rfl
    · intro d _ hd
      rw [hRaw, hp d (hSpin d hd), mul_zero, mul_zero]
    · simp
  let W := conj ((Real.sqrt 2 : ℂ) * S.wave 2 u x.1 x.2) *
    S.wave 1 v (fun _ => p.2.1) d₀
  let V (a : Fin 3 → Component) :=
    ((relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • q) : ℝ) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q))
  let T (a : Fin 3 → Component) :=
    ∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (![x.2 0, x.2 1, sc] j)
  have hContact :
      (Real.sqrt s : ℂ) * cartesianShellContact c R D.rho ℓ s (S.wave 2 u) (S.wave 1 v) p =
        (∑ a : Fin 3 → Component, ((Real.sqrt s : ℂ) * V a) * T a) * W := by
    change (Real.sqrt s : ℂ) * (∑ a : Fin 3 → Component, ∑ d : Spins 1, V a *
      ((∏ j, screenCoordinate (a j) (wickVertexMomenta q j) (wickVertexCubeKernelSpin d p j)) *
        wickVertexCubeKernelWave (m := 0) (S.wave 2 u) (S.wave 1 v) d p)) = _
    simp only [← Finset.mul_sum, hDrop]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hContact]
  have hCoeff :
    (∑ a : Fin 3 → Component, ((Real.sqrt s : ℂ) * V a) * T a) =
      match x.2 0, x.2 1 with
      | .inl (i,j), .inr _ => (Complex.I * (c.hbar : ℂ)) *
          rareReturn_gapMixedCoefficient c cut D n i j (x.1 0, x.1 1)
      | _, _ => 0 := by
    have h := rareReturn_closingSingle_cartesianPlane_coefficient c cut D n R hR hStage
      (x.1 0, x.1 1) (hn 0) (x.2 0) (x.2 1)
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h
    dsimp only [V, T]
    rw [show q = wickVertexPlane (x.1 0, x.1 1) from wickVertexContactMomenta_plane p]
    ring
  rw [hCoeff]
  change (fun b => physicalMixedOrdered S c cut D n b v x.1) =
    (fun b => orderedMixedRow (fun z i j => rareReturn_gapMixedCoefficient c cut D n i j z *
      rareReturn_ordered_physicalSingleCoord S v (z.1 + z.2, ()))
      (x.1 0, x.1 1) (b 0) (b 1)) at hF'
  have hVal := congrFun hF' x.2
  unfold orderedContact
  change _ = _ * (conj (S.wave 2 u x.1 x.2) * physicalMixedOrdered S c cut D n x.2 v x.1)
  rw [hVal]
  rcases h₀ : x.2 0 with ⟨i,j⟩ | a <;> rcases h₁ : x.2 1 with ⟨l,b⟩ | d
  · simp [orderedMixedRow, zero_mul, mul_zero]
  · simp only [orderedMixedRow]
    rw [show x.1 0 + x.1 1 = p.2.1 from regularPairChart_total p.2, hSingle]
    simp only [W, map_mul, Complex.conj_ofReal, d₀]
    ring
  · simp [orderedMixedRow, zero_mul, mul_zero]
  · simp [orderedMixedRow, zero_mul, mul_zero]

private def wickShellPairEquiv : RegularWickShellCoordinates 0 ≃ᵐ Modes 2 where
  toFun p := regularPairChart p.2
  invFun a := ((fun j => Fin.elim0 j, fun j => Fin.elim0 j), regularPairChart.symm a)
  left_inv p := Prod.ext (Subsingleton.elim _ _) (regularPairChart.symm_apply_apply p.2)
  right_inv := regularPairChart.apply_symm_apply
  measurable_toFun := regularPairChart.measurable.comp measurable_snd
  measurable_invFun := measurable_const.prodMk regularPairChart.symm.measurable

private theorem opening_matrix_integral (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (u v : H.E) :
    ⟪u, rareReturn_ordered_physicalOpeningShell S c cut D n v⟫_ℂ =
      (Real.sqrt 2 : ℂ) * ∫ x, orderedContact S c cut D n u v x ∂dm 2 := by
  let f (b : Spins 2) (k : Shell 2) :=
    conj (S.wave 2 u k b) * physicalMixedOrdered S c cut D n b v k
  have hInt (b : Spins 2) : Integrable (f b) volume := by
    refine (L2.integrable_inner (spinCoord S 2 b u)
      (physicalMixedOrdered S c cut D n b v)).congr ?_
    exact (spinCoord_ae S u b).mono fun k hk => by
      simp only [f, RCLike.inner_apply', hk]
  have hInner (b : Spins 2) :
      ⟪spinCoord S 2 b u, physicalMixedOrdered S c cut D n b v⟫_ℂ =
        ∫ k, f b k := by
    rw [L2.inner_def]
    exact integral_congr_ae ((spinCoord_ae S u b).mono fun k hk => by
      simp only [f, RCLike.inner_apply', hk])
  have hProd : Integrable (orderedContact S c cut D n u v) (dm 2) := by
    let g (b : Spins 2) (d : Spins 2) : ℂ := if d = b then 1 else 0
    have hterm (b : Spins 2) : Integrable (fun x : Modes 2 => f b x.1 * g b x.2) (dm 2) :=
      (hInt b).mul_prod (integrable_count_iff.mpr Summable.of_finite)
    have he : (fun x : Modes 2 => ∑ b : Spins 2, f b x.1 * g b x.2) =
        orderedContact S c cut D n u v := by
      funext x
      simp only [g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        f, orderedContact]
    rw [← he]
    exact integrable_finsetSum _ fun b _ => hterm b
  have hSum : (∫ x, orderedContact S c cut D n u v x ∂dm 2) = ∑ b : Spins 2, ∫ k, f b k := by
    rw [dm, integral_prod_symm _ hProd, integral_count]
    rfl
  simp only [rareReturn_ordered_physicalOpeningShell, rareReturn_ordered_physicalLift,
    _root_.smul_apply, _root_.sum_apply, inner_smul_right, inner_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, hInner, hSum]

/-- The Cartesian one-to-two contact has precisely the normalization of the
bounded Bose-symmetric opening on the completed carrier. -/
theorem rareReturn_closingSingle_cartesianOpening_matrix (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hv : isScalarSingleWave (S.wave 1 v)) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) * (∫ p, cartesianShellContact c R D.rho ℓ s (S.wave 2 u) (S.wave 1 v) p
      ∂relativeEntry_wickShellMeasure 0) =
        ⟪u, (Complex.I * (c.hbar : ℂ)) • rareReturn_ordered_physicalOpeningShell S c cut D n v⟫_ℂ := by
  intro s ℓ
  rw [← integral_const_mul, inner_smul_right, opening_matrix_integral]
  rw [integral_congr_ae (cartesianShellContact_scalar_ae S c cut D n R hR hStage u v hv),
    integral_const_mul]
  have hMP : MeasurePreserving wickShellPairEquiv (relativeEntry_wickShellMeasure 0) (dm 2) :=
    wickShell_pair_projection
  rw [show (∫ p : RegularWickShellCoordinates 0, orderedContact S c cut D n u v (regularPairChart p.2)
        ∂relativeEntry_wickShellMeasure 0) = ∫ x, orderedContact S c cut D n u v x ∂dm 2 from
    hMP.integral_comp' (orderedContact S c cut D n u v)]
  ring

private theorem cartesianShellContact_zero_single (c : Constants) (R : WickShellRamp)
    (ρ : ℝ → ℝ) (ℓ s : ℝ) (u : Sector 2) {v : Sector 1} (hv : v =ᵐ[volume] 0) :
    cartesianShellContact c R ρ ℓ s u v =ᵐ[relativeEntry_wickShellMeasure 0] 0 := by
  have h := (volume_preserving_funUnique (Fin 1) Space3).symm
    (MeasurableEquiv.funUnique (Fin 1) Space3)
  filter_upwards [wickShell_single_pullback.ae (h.quasiMeasurePreserving.ae hv)] with p hp
  have hzero : v (fun _ => p.2.1) = 0 := hp
  unfold cartesianShellContact
  have hWave (d : Spins 1) :
      wickVertexCubeKernelWave (m := 0) u v d p = 0 := by
    simp only [wickVertexCubeKernelWave, raw_one_empty, hzero, Pi.zero_apply, mul_zero]
  simp [hWave]

/-- The reverse contact vanishes when the test carries no incident
single, so the Hermitian plane form has only the opening contribution. -/
theorem rareReturn_closingSingle_cartesianHermitian_matrix (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hu : S.wave 1 u =ᵐ[volume] 0) (hv : isScalarSingleWave (S.wave 1 v)) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    let K (x y : H.E) := ∫ p, cartesianShellContact c R D.rho ℓ s
      (S.wave 2 x) (S.wave 1 y) p ∂relativeEntry_wickShellMeasure 0
    (Real.sqrt s : ℂ) * (K u v + star (K v u)) =
      ⟪u, (Complex.I * (c.hbar : ℂ)) • rareReturn_ordered_physicalOpeningShell S c cut D n v⟫_ℂ := by
  intro s ℓ K
  have hK : K v u = 0 :=
    (integral_congr_ae (cartesianShellContact_zero_single c R D.rho ℓ s (S.wave 2 v) hu)).trans
      (integral_zero _ _)
  rw [hK, star_zero, add_zero]
  exact rareReturn_closingSingle_cartesianOpening_matrix S c cut D n R hR hStage u v hv

end QG.Scalar.Fields
