import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Removal Boson.TensorTests
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private wickVertexCubeKernelSpin wickVertexCubeKernelWave from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeKernel
open private wickShellPairChart wickShellPairChart_preserving from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure
open private physicalTensorPair_qmp from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private physicalMixedCoefficient_screen from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening
open private screenCoordinate_symmetric screenCoordinate_conj from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private physicalMixedDaughterRow physicalMixedDaughterFamily physicalMixedDaughterFamily_ae from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private physicalTensorTensorRow physicalTensorTensorTerm physicalTensorTensorFamily
  physicalTensorTensorFamily_ae from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor
open private scalarTripleSpin tensorScalarOccupationCoord_ae ae_symmetrize_congr from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private physicalTensorScalarFamily physicalTensorScalarCoord_apply from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private physicalShearLift_eq physicalShearFamily_ordered from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearRows
open private carrierSign_wave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry

variable {H : Hilbert}

private def orderedPlaneCoefficient (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : Space3 × Space3) (x y t : Component) : ℂ :=
  match x, y, t with
  | .inl (i,j), .inr _, .inr _ => rareReturn_gapMixedCoefficient c cut D n i j z
  | .inr _, .inr _, .inl (i,j) =>
      rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) z
  | .inl (u,v), .inl (w,b), .inl (i,j) =>
      rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorTensorScreened c i j
        (tt u v) (tt w b)) z
  | _, _, _ => 0

private theorem uncontractedPlaneCoefficient (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (z : Space3 × Space3) (h₀ : z.1 ≠ 0) (h₂ : z.1 + z.2 ≠ 0) (x y t : Component) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) *
      (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • wickVertexPlane z) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c x y t (s • wickVertexPlane z)) =
      (Complex.I * (c.hbar : ℂ)) * orderedPlaneCoefficient c cut D n z x y t := by
  rcases x with ⟨u,v⟩ | ⟨⟩ <;> rcases y with ⟨w,b⟩ | ⟨⟩ <;> rcases t with ⟨i,j⟩ | ⟨⟩
  all_goals try
    simp only [orderedPlaneCoefficient, relativeEntry_wickShell_physicalVertex,
      relativeEntry_wickShell_vertex, wickVertexPhysicalNumerator, smul_zero, mul_zero]
  · exact rareReturn_reachedPair_tensorTensorPlane c cut D n R hR hStage z i j u v w b
  · exact (rareReturn_closingSingle_physicalPlanePrimitive c cut D n R hR hStage z h₀ u v).trans
      (rareReturn_closingSingle_primitiveCoefficient c cut D n z u v)
  · exact rareReturn_reachedPair_tensorScalarPlane c cut D n R hR hStage z h₂ i j

private theorem planeCoefficient_left (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : Space3 × Space3) (y t : Component) :
    Screen z.1 (fun x => orderedPlaneCoefficient c cut D n z x y t) := by
  rcases y with ⟨i,j⟩ | ⟨⟩ <;> rcases t with ⟨u,v⟩ | ⟨⟩
  · let q : ℂ := (rareReturn_gapShell cut D n z / rareSplitGap z : ℝ)
    have h := screen_smul q (rareReturn_tensorTensorScreened_left c u v (tt i j) z)
    convert h using 1
    funext x
    rcases x with ⟨a,b⟩ | ⟨⟩
    · rfl
    · simp [q, orderedPlaneCoefficient, rareReturn_tensorTensorScreened, tt, screenCoordinate]
  · convert screen_zero z.1 using 1
    funext x
    rcases x with ⟨a,b⟩ | ⟨⟩ <;> rfl
  · simp [Screen, orderedPlaneCoefficient, tt]
  · convert physicalMixedCoefficient_screen c cut D n z using 1
    funext x
    rcases x with ⟨a,b⟩ | ⟨⟩ <;> rfl

private theorem planeCoefficient_right (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : Space3 × Space3) (x t : Component) :
    Screen z.2 (fun y => orderedPlaneCoefficient c cut D n z x y t) := by
  rcases x with ⟨i,j⟩ | ⟨⟩ <;> rcases t with ⟨u,v⟩ | ⟨⟩
  · let q : ℂ := (rareReturn_gapShell cut D n z / rareSplitGap z : ℝ)
    have h := screen_smul q (rareReturn_tensorTensorScreened_right c u v (tt i j) z)
    convert h using 1
    funext y
    rcases y with ⟨a,b⟩ | ⟨⟩
    · rfl
    · simp [q, orderedPlaneCoefficient, rareReturn_tensorTensorScreened, tt, screenCoordinate]
  all_goals simp [Screen, orderedPlaneCoefficient, tt]

private theorem screen_sum_left {p : Space3} (hp : p ≠ 0) {f : Fibre}
    (hf : Screen p f) (a : Component) : ∑ b, f b * screenCoordinate b p a = f a := by
  calc
    _ = ∑ b, conj (screenCoordinate a p b) * f b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [screenCoordinate_conj, screenCoordinate_symmetric a b, mul_comm]
    _ = _ := screenCoordinate_pair hp hf a

private theorem screen_sum_right {p : Space3} (hp : p ≠ 0) {f : Fibre}
    (hf : Screen p f) (a : Component) : ∑ b, screenCoordinate a p b * f b = f a := by
  simpa only [screenCoordinate_conj] using screenCoordinate_pair hp hf a

private def spinTripleEquiv : (Fin 3 → Component) ≃ Component × Component × Component where
  toFun t := (t 0, t 1, t 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv t := by rfl

private def spinSingleEquiv : Spins 1 ≃ Component :=
  (MeasurableEquiv.funUnique (Fin 1) Component).toEquiv

set_option maxHeartbeats 600000 in
private theorem contract_plane_screens (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) (h₀ : z.1 ≠ 0) (h₁ : z.2 ≠ 0) (h₂ : z.1+z.2 ≠ 0)
    (x y : Component) (f : Fibre) (hf : Screen (z.1+z.2) f) :
    (∑ a : Fin 3 → Component, ∑ b : Spins 1,
      orderedPlaneCoefficient c cut D n z (a 0) (a 1) (a 2) *
      ((∏ l, screenCoordinate (a l) (wickVertexMomenta (wickVertexPlane z) l)
        (![x,y,b 0] l)) * f (b 0))) =
      ∑ t : Component, orderedPlaneCoefficient c cut D n z x y t * f t := by
  let K := orderedPlaneCoefficient c cut D n z
  let F (a b t : Component) := K a b t * (screenCoordinate a z.1 x * screenCoordinate b z.2 y * f t)
  have h₃ (a : Fin 3 → Component) :
      (∑ b : Spins 1, K (a 0) (a 1) (a 2) *
        ((∏ l, screenCoordinate (a l) (wickVertexMomenta (wickVertexPlane z) l) (![x,y,b 0] l)) *
          f (b 0))) = F (a 0) (a 1) (a 2) := by
    rw [show (∑ b : Spins 1, K (a 0) (a 1) (a 2) *
        ((∏ l, screenCoordinate (a l) (wickVertexMomenta (wickVertexPlane z) l) (![x,y,b 0] l)) *
          f (b 0))) =
        ∑ t : Component, K (a 0) (a 1) (a 2) *
          ((screenCoordinate (a 0) z.1 x * screenCoordinate (a 1) z.2 y *
            screenCoordinate (a 2) (z.1+z.2) t) * f t) by
      simp only [Fin.prod_univ_three]
      exact Equiv.sum_comp spinSingleEquiv (fun t : Component => K (a 0) (a 1) (a 2) *
        ((screenCoordinate (a 0) z.1 x * screenCoordinate (a 1) z.2 y *
          screenCoordinate (a 2) (z.1+z.2) t) * f t))]
    simp only [mul_assoc, ← Finset.mul_sum, screen_sum_right h₂ hf, F]
  have hLeft (b t : Component) :
      (∑ a, F a b t) = K x b t * (screenCoordinate b z.2 y * f t) := by
    have h := screen_sum_left h₀ (f := fun a => K a b t) (planeCoefficient_left c cut D n z b t) x
    simp only [F, ← mul_assoc, ← Finset.sum_mul, h]
  have hRight (t : Component) :
      (∑ b, K x b t * (screenCoordinate b z.2 y * f t)) = K x y t * f t := by
    have h := screen_sum_left h₁ (f := fun b => K x b t) (planeCoefficient_right c cut D n z x t) y
    simp only [← mul_assoc, ← Finset.sum_mul, h]
  change (∑ a : Fin 3 → Component, ∑ b : Spins 1, K (a 0) (a 1) (a 2) *
    ((∏ l, screenCoordinate (a l) (wickVertexMomenta (wickVertexPlane z) l) (![x,y,b 0] l)) *
      f (b 0))) = _
  simp only [h₃]
  rw [show (∑ a : Fin 3 → Component, F (a 0) (a 1) (a 2)) =
      ∑ a : Component × Component × Component, F a.1 a.2.1 a.2.2 by
    exact Equiv.sum_comp spinTripleEquiv (fun a : Component × Component × Component => F a.1 a.2.1 a.2.2)]
  simp only [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, ∑ t, F a b t) = ∑ a, ∑ t, ∑ b, F a b t :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t, ∑ a, ∑ b, F a b t := Finset.sum_comm
    _ = ∑ t, ∑ b, ∑ a, F a b t := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [hLeft, hRight, K]

private def contactModes (p : RegularWickShellCoordinates 1) : Modes 3 :=
  join (regularPairChart p.2) p.1

private theorem contactModes_preserving :
    MeasurePreserving contactModes (relativeEntry_wickShellMeasure 1) (dm 3) :=
  (join_preserving 2 1).comp (wickShellPairChart_preserving 1)

private theorem contactModes_pos (p : RegularWickShellCoordinates 1) :
    let k := (regularPairChart p.2).1
    (contactModes p).1 = ![k 0,k 1,p.1.1 0] := by
  intro k
  funext j
  fin_cases j <;> rfl

private theorem contactModes_spin (p : RegularWickShellCoordinates 1) :
    let s := (regularPairChart p.2).2
    (contactModes p).2 = ![s 0,s 1,p.1.2 0] := by
  intro s
  funext j
  fin_cases j <;> rfl

private theorem rawContact_in (v : Sector 2) (p : RegularWickShellCoordinates 1)
    (t : Spins 1) :
    raw v ((fun _ => p.2.1), t) p.1 =
      (Real.sqrt 2 : ℂ) * v ![p.2.1,p.1.1 0] ![t 0,p.1.2 0] := by
  have hp : (join (d := 1) (n := 1) ((fun _ => p.2.1), t) p.1).1 = ![p.2.1,p.1.1 0] := by
    funext j
    fin_cases j <;> rfl
  have hs : (join (d := 1) (n := 1) ((fun _ => p.2.1), t) p.1).2 = ![t 0,p.1.2 0] := by
    funext j
    fin_cases j <;> rfl
  simp only [raw, hp, hs]
  norm_num

private theorem rawContact_out (u : Sector 3) (p : RegularWickShellCoordinates 1) :
    raw u (regularPairChart p.2) p.1 =
      (Real.sqrt 6 : ℂ) * u (contactModes p).1 (contactModes p).2 := by
  simp only [raw, contactModes]
  norm_num

private def physicalTensorScalarOrderedRow (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3) : ℂ :=
  if s = scalarTripleSpin then
    (2 * Real.sqrt 3 : ℂ) * ∑ i : Axis, ∑ j : Axis,
      rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) (k 0,k 1) *
        S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc]
  else 0

private def reachedPairOrderedRow (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3) : ℂ :=
  physicalMixedDaughterRow S c cut D n v k s +
    (physicalTensorScalarOrderedRow S c cut D n v k s + physicalTensorTensorRow S c cut D n v k s)

private theorem reachedPairWave_odd (S : Sectors H) {v : H.E} (hv : S.sign v = -v) :
    ∀ᵐ k ∂volume, (S.wave 2 v k ![sc,sc] = 0) ∧
      ∀ a b : Axis × Axis, S.wave 2 v k ![tt a.1 a.2,tt b.1 b.2] = 0 := by
  filter_upwards [carrierSign_wave S v 2, S.wave_smul 2 (-1 : ℂ) v] with k hSign hNeg
  have h (t : Spins 2) (ht : QG.Scalar.Binding.RowSign.weight t = 1) : S.wave 2 v k t = 0 := by
    have hEntry := hSign t
    rw [hv, ← neg_one_smul ℂ v, hNeg] at hEntry
    change (-1 : ℂ) * S.wave 2 v k t = QG.Scalar.Binding.RowSign.weight t * S.wave 2 v k t at hEntry
    rw [neg_one_mul, ht, one_mul] at hEntry
    exact neg_eq_self.mp hEntry
  refine ⟨h _ ?_, fun a b => h _ ?_⟩ <;>
    simp [QG.Scalar.Binding.RowSign.weight, Fin.prod_univ_two, tt, sc]

set_option maxHeartbeats 950000 in
private theorem orderedRow_contract (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3)
    (hScalar : S.wave 2 v ![k 0+k 1,k 2] ![sc,sc] = 0)
    (hTensor : ∀ a b : Axis × Axis, S.wave 2 v ![k 0+k 1,k 2] ![tt a.1 a.2,tt b.1 b.2] = 0)
    (hSwap : ∀ b : Spins 2, S.wave 2 v ![k 2,k 0+k 1] (b ∘ Equiv.swap 0 1) =
      S.wave 2 v ![k 0+k 1,k 2] b) :
    (2 * Real.sqrt 3 : ℂ) * ∑ t : Component,
      orderedPlaneCoefficient c cut D n (k 0,k 1) (s 0) (s 1) t *
        S.wave 2 v ![k 0+k 1,k 2] ![t,s 2] = reachedPairOrderedRow S c cut D n v k s := by
  have hScalarSpin : s = scalarTripleSpin ↔ s 0 = sc ∧ s 1 = sc ∧ s 2 = sc := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i <;> assumption
  have hSwap' (a b : Component) :
      S.wave 2 v ![k 2,k 0+k 1] ![b,a] = S.wave 2 v ![k 0+k 1,k 2] ![a,b] := by
    have hSpin : (![a,b] : Spins 2) ∘ Equiv.swap 0 1 = ![b,a] := by
      funext i
      fin_cases i <;> rfl
    rw [← hSpin, hSwap]
  have hUnit (u : Unit) : u = () := Subsingleton.elim _ _
  have hTT (i j r l : Axis) :
      S.wave 2 v ![k 0+k 1,k 2] ![Sum.inl (i,j),Sum.inl (r,l)] = 0 :=
    hTensor (i,j) (r,l)
  have hSS : S.wave 2 v ![k 0+k 1,k 2] ![Sum.inr (),Sum.inr ()] = 0 := hScalar
  rcases h₀ : s 0 with ⟨a,b⟩ | ⟨⟩ <;> rcases h₁ : s 1 with ⟨u,w⟩ | ⟨⟩ <;>
    rcases h₂ : s 2 with ⟨i,j⟩ | ⟨⟩
  all_goals
    simp only [reachedPairOrderedRow, physicalMixedDaughterRow, physicalTensorScalarOrderedRow,
      physicalTensorTensorRow, physicalTensorTensorTerm, hScalarSpin, h₀, h₁, h₂,
      orderedPlaneCoefficient, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
      Sum.inl_ne_inr, and_false, and_true, ite_true, ite_false,
      Finset.sum_const_zero, zero_mul, mul_zero, add_zero, zero_add, sc, tt,
      hSwap']
  all_goals simp [hUnit, hTT, hSS, tt, rareReturn_gapVertexCoefficient, rareReturn_tensorTensorScreened, screenCoordinate]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem reachedPair_cartesianContact_ae (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hv : S.sign v = -v) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    ∀ᵐ p ∂relativeEntry_wickShellMeasure 1,
      (Real.sqrt s : ℂ) * cartesianShellContact c R D.rho ℓ s (S.wave 3 u) (S.wave 2 v) p =
        (Complex.I * (c.hbar : ℂ)) *
          (conj (S.wave 3 u (contactModes p).1 (contactModes p).2) *
            reachedPairOrderedRow S c cut D n v (contactModes p).1 (contactModes p).2) := by
  intro s ℓ
  have hm : Measure.QuasiMeasurePreserving (fun p => (contactModes p).1)
      (relativeEntry_wickShellMeasure 1) (volume : Measure (Shell 3)) :=
    quasiMeasurePreserving_fst.comp contactModes_preserving.quasiMeasurePreserving
  have hi := physicalTensorPair_qmp.comp hm
  have hNZ : ∀ᵐ k ∂(volume : Measure Space3), k ≠ 0 := QG.Boson.ae_momentum_ne_zero
  filter_upwards [wickVertexCube_contact_ae hNZ 1, hi.ae (S.valid 2 v).2.2,
    hi.ae (reachedPairWave_odd S hv),
    hi.ae ((S.valid 2 v).2.1 (Equiv.swap 0 1))] with p hNZ' hScreen hOdd hSwap
  let k := (contactModes p).1
  let b := (contactModes p).2
  let z := (k 0,k 1)
  let f : Fibre := fun t => S.wave 2 v ![k 0+k 1,k 2] ![t,b 2]
  have hTot : k 0+k 1 = p.2.1 := by
    rw [show k = _ from contactModes_pos p]
    exact regularPairChart_total p.2
  have hLeg : wickVertexContactMomenta p = wickVertexPlane z := by
    dsimp only [z, k]
    rw [contactModes_pos]
    exact wickVertexContactMomenta_plane p
  rw [hLeg] at hNZ'
  have hf : Screen (z.1+z.2) f := by
    have hb (t : Component) : Function.update (![sc,b 2] : Spins 2) 0 t = ![t,b 2] := by
      funext i
      fin_cases i <;> rfl
    simpa only [Function.comp_apply, Matrix.cons_val_zero, hb, z, f] using
      hScreen (![sc,b 2]) 0
  have h₀ : z.1 ≠ 0 := hNZ' 0
  have h₁ : z.2 ≠ 0 := hNZ' 1
  have h₂ : z.1+z.2 ≠ 0 := hNZ' 2
  have hBose (a : Spins 2) : S.wave 2 v ![k 2,k 0+k 1] (a ∘ Equiv.swap 0 1) =
      S.wave 2 v ![k 0+k 1,k 2] a := by
    have he : (![k 0+k 1,k 2] : Shell 2) ∘ Equiv.swap 0 1 = ![k 2,k 0+k 1] := by
      funext i
      fin_cases i <;> rfl
    have h := hSwap a
    change S.wave 2 v ((![k 0+k 1,k 2] : Shell 2) ∘ Equiv.swap 0 1)
      (a ∘ Equiv.swap 0 1) = _ at h
    rwa [he] at h
  have hRaw (t : Spins 1) :
      wickVertexCubeKernelWave (m := 1) (S.wave 3 u) (S.wave 2 v) t p =
        ((2 * Real.sqrt 3 : ℂ) * conj (S.wave 3 u k b)) * f (t 0) := by
    unfold wickVertexCubeKernelWave
    rw [rawContact_in, rawContact_out]
    change conj ((Real.sqrt 6 : ℂ) * S.wave 3 u k b) *
      ((Real.sqrt 2 : ℂ) * S.wave 2 v ![p.2.1,p.1.1 0] ![t 0,p.1.2 0]) = _
    have h6 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ)), mul_assoc,
        Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ)), mul_comm]
    have hPos : k 2 = p.1.1 0 := congrFun (contactModes_pos p) 2
    have hSpin : b 2 = p.1.2 0 := congrFun (contactModes_spin p) 2
    rw [← hTot, ← hPos, ← hSpin]
    simp only [map_mul, Complex.conj_ofReal]
    have h6' : (Real.sqrt 6 : ℂ) * (Real.sqrt 2 : ℂ) = (2 * Real.sqrt 3 : ℂ) := by exact_mod_cast h6
    calc
      _ = ((Real.sqrt 6 : ℂ) * (Real.sqrt 2 : ℂ)) * conj (S.wave 3 u k b) * f (t 0) := by
        change _ = _ * _ * S.wave 2 v ![k 0+k 1,k 2] ![t 0,b 2]
        ring
      _ = _ := by rw [h6']
  have hSpin (t : Spins 1) : wickVertexCubeKernelSpin t p = ![b 0,b 1,t 0] := by
    rw [wickVertexCubeKernelSpin, show b = _ from contactModes_spin p]
    rfl
  let q := wickVertexPlane z
  let w := conj (S.wave 3 u k b)
  let J : ℂ := Complex.I * (c.hbar : ℂ)
  let C₀ (a : Fin 3 → Component) :=
    (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • q) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c (a 0) (a 1) (a 2) (s • q))
  let Z (a : Fin 3 → Component) (t : Spins 1) :=
    ∏ l, screenCoordinate (a l) (wickVertexMomenta q l) (![b 0,b 1,t 0] l)
  have hEntry (a : Fin 3 → Component) :
      (Real.sqrt s : ℂ) * C₀ a =
        J * orderedPlaneCoefficient c cut D n z (a 0) (a 1) (a 2) := by
    simpa only [C₀, J, q, mul_assoc] using
      uncontractedPlaneCoefficient c cut D n R hR hStage z h₀ h₂ (a 0) (a 1) (a 2)
  calc
    _ = (Real.sqrt s : ℂ) * ∑ a : Fin 3 → Component, ∑ t : Spins 1,
      C₀ a * (Z a t * (((2 * Real.sqrt 3 : ℂ) * w) * f (t 0))) := by
      simp only [cartesianShellContact, hLeg, hSpin, hRaw, C₀, Z, q, w]
    _ = (J * ((2 * Real.sqrt 3 : ℂ) * w)) * ∑ a : Fin 3 → Component, ∑ t : Spins 1,
        orderedPlaneCoefficient c cut D n z (a 0) (a 1) (a 2) * (Z a t * f (t 0)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      rw [← mul_assoc (Real.sqrt s : ℂ), hEntry]
      ring
    _ = _ := by
      have hContract := contract_plane_screens c cut D n z h₀ h₁ h₂ (b 0) (b 1) f hf
      change (∑ a : Fin 3 → Component, ∑ t : Spins 1,
        orderedPlaneCoefficient c cut D n z (a 0) (a 1) (a 2) * (Z a t * f (t 0))) =
        ∑ t : Component, orderedPlaneCoefficient c cut D n z (b 0) (b 1) t * f t at hContract
      rw [hContract]
      change _ = J * (w * reachedPairOrderedRow S c cut D n v k b)
      rw [← orderedRow_contract S c cut D n v k b hOdd.1 hOdd.2 hBose]
      ring

private theorem physicalTensorScalarFamily_ae (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    (fun k s => physicalTensorScalarFamily S c cut D n s v k) =ᵐ[volume]
      physicalTensorScalarOrderedRow S c cut D n v := by
  filter_upwards [tensorScalarOccupationCoord_ae S c cut D n v,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hk hZero
  funext s
  by_cases hs : s = scalarTripleSpin
  · simpa only [physicalTensorScalarFamily, physicalTensorScalarCoord_apply, physicalTensorScalarOrderedRow,
      ite_eq_left hs] using hk
  · simp only [physicalTensorScalarFamily, physicalTensorScalarOrderedRow, ite_eq_right hs,
      zero_apply, hZero, Pi.zero_apply]

private theorem reachedPairFamily_ae (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    (fun k s => rareReturn_ordered_physicalShearFamily S c cut D n s v k) =ᵐ[volume]
      reachedPairOrderedRow S c cut D n v := by
  let F (s : Spins 3) := physicalMixedDaughterFamily S c cut D n s v
  let G (s : Spins 3) := physicalTensorScalarFamily S c cut D n s v
  let T (s : Spins 3) := physicalTensorTensorFamily S c cut D n s v
  filter_upwards [physicalMixedDaughterFamily_ae S c cut D n v,
    physicalTensorScalarFamily_ae S c cut D n v, physicalTensorTensorFamily_ae S c cut D n v,
    ae_all_iff.mpr (fun s => Lp.coeFn_add (F s) (G s + T s)),
    ae_all_iff.mpr (fun s => Lp.coeFn_add (G s) (T s))] with k hF hG hT hSum hSum'
  funext s
  change (F s + (G s + T s)) k = _
  rw [hSum s]
  change F s k + (G s + T s) k = _
  rw [hSum' s]
  change F s k + (G s k + T s k) = _
  exact congrArg₂ (· + ·) (congrFun hF s)
    (congrArg₂ (· + ·) (congrFun hG s) (congrFun hT s))

theorem rareReturn_reachedPair_canonicalUp_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    let T := rareReturn_ordered_physicalTwoThree S c cut D {n}
    (S.wave 3 (T v) =ᵐ[volume] symmetrize (reachedPairOrderedRow S c cut D n v)) ∧
    ∀ m, m ≠ 3 → S.wave m (T v) =ᵐ[volume] 0 := by
  intro T
  have he : T = rareReturn_ordered_physicalLift S (rareReturn_ordered_physicalShearFamily S c cut D n) := by
    simpa only [T, Finset.sum_singleton] using physicalShearLift_eq S c cut D {n}
  rw [he]
  obtain ⟨hWave, hZero⟩ := rareReturn_ordered_physicalLift_wave S
    (rareReturn_ordered_physicalShearFamily S c cut D n) v (physicalShearFamily_ordered S c cut D n v)
  exact ⟨hWave.trans (ae_symmetrize_congr (reachedPairFamily_ae S c cut D n v)), hZero⟩

private theorem physicalLift_matrix_integral (S : Sectors H)
    (F : Spins 3 → H.E →L[ℂ] SpinWave 3) (u v : H.E) :
    ⟪u, rareReturn_ordered_physicalLift S F v⟫_ℂ =
      ∫ x : Modes 3, conj (S.wave 3 u x.1 x.2) * F x.2 v x.1 ∂dm 3 := by
  let f (b : Spins 3) (k : Shell 3) := conj (S.wave 3 u k b) * F b v k
  have hInt (b : Spins 3) : Integrable (f b) volume :=
    (L2.integrable_inner (spinCoord S 3 b u) (F b v)).congr
      ((spinCoord_ae S u b).mono fun k hk => by simp only [f, RCLike.inner_apply', hk])
  have hInner (b : Spins 3) : ⟪spinCoord S 3 b u, F b v⟫_ℂ = ∫ k, f b k := by
    rw [L2.inner_def]
    exact integral_congr_ae ((spinCoord_ae S u b).mono fun k hk => by
      simp only [f, RCLike.inner_apply', hk])
  have hProd : Integrable (fun x : Modes 3 => f x.2 x.1) (dm 3) := by
    let g (b : Spins 3) (d : Spins 3) : ℂ := if d = b then 1 else 0
    have hterm (b : Spins 3) : Integrable (fun x : Modes 3 => f b x.1 * g b x.2) (dm 3) :=
      (hInt b).mul_prod (integrable_count_iff.mpr Summable.of_finite)
    have he : (fun x : Modes 3 => ∑ b : Spins 3, f b x.1 * g b x.2) =
        (fun x : Modes 3 => f x.2 x.1) := by
      funext x
      simp only [g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← he]
    exact integrable_finsetSum _ fun b _ => hterm b
  change ⟪u, rareReturn_ordered_physicalLift S F v⟫_ℂ = ∫ x : Modes 3, f x.2 x.1 ∂dm 3
  rw [show (∫ x : Modes 3, f x.2 x.1 ∂dm 3) = ∑ b : Spins 3, ∫ k, f b k by
    rw [dm, integral_prod_symm _ hProd, integral_count]]
  simp only [rareReturn_ordered_physicalLift, _root_.sum_apply, inner_sum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hInner]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- The unprojected Cartesian opening matrix on an odd pair is the
sum of the three canonical occupation rows with the original spectator
and the Bose factor `2√3`. -/
theorem rareReturn_reachedPair_cartesianUp_matrix (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hv : S.sign v = -v) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) * (∫ p, cartesianShellContact c R D.rho ℓ s (S.wave 3 u) (S.wave 2 v) p
      ∂relativeEntry_wickShellMeasure 1) =
        ⟪u, (Complex.I * (c.hbar : ℂ)) • rareReturn_ordered_physicalTwoThree S c cut D {n} v⟫_ℂ := by
  intro s ℓ
  let F := rareReturn_ordered_physicalShearFamily S c cut D n
  let g (x : Modes 3) := conj (S.wave 3 u x.1 x.2) * reachedPairOrderedRow S c cut D n v x.1 x.2
  let g' (x : Modes 3) := conj (S.wave 3 u x.1 x.2) * F x.2 v x.1
  let e := (wickShellPairChart 1).trans (joinEquiv 2 1)
  have he (p : RegularWickShellCoordinates 1) : e p = contactModes p := by
    simp only [e, MeasurableEquiv.trans_apply, joinEquiv_apply]
    rfl
  have hMP : MeasurePreserving e (relativeEntry_wickShellMeasure 1) (dm 3) := by
    simpa only [funext he] using contactModes_preserving
  have hG : g =ᵐ[dm 3] g' :=
    (quasiMeasurePreserving_fst.ae (reachedPairFamily_ae S c cut D n v)).mono fun x hx =>
      congrArg (conj (S.wave 3 u x.1 x.2) * ·) (congrFun hx x.2).symm
  have hMatrix : ⟪u, rareReturn_ordered_physicalTwoThree S c cut D {n} v⟫_ℂ =
      ∫ x, g' x ∂dm 3 := by
    rw [physicalShearLift_eq, show (fun s => ∑ m ∈ ({n} : Finset ℕ),
      rareReturn_ordered_physicalShearFamily S c cut D m s) = F from by ext s; simp [F]]
    exact physicalLift_matrix_integral S F u v
  rw [← integral_const_mul, inner_smul_right, hMatrix]
  rw [integral_congr_ae (reachedPair_cartesianContact_ae S c cut D n R hR hStage u v hv), integral_const_mul]
  change (Complex.I * (c.hbar : ℂ)) * (∫ p, g (contactModes p) ∂relativeEntry_wickShellMeasure 1) = _
  rw [show (∫ p, g (contactModes p) ∂relativeEntry_wickShellMeasure 1) = ∫ x, g x ∂dm 3 from
    by simpa only [he] using hMP.integral_comp' g, integral_congr_ae hG]

private theorem reachedPair_cartesianContact_zero_input (c : Constants) (R : WickShellRamp)
    (ρ : ℝ → ℝ) (ℓ s : ℝ) (u : Sector 3) {v : Sector 2} (hv : v =ᵐ[volume] 0) :
    cartesianShellContact c R ρ ℓ s u v =ᵐ[relativeEntry_wickShellMeasure 1] 0 := by
  have hm : Measure.QuasiMeasurePreserving (fun p => (contactModes p).1)
      (relativeEntry_wickShellMeasure 1) (volume : Measure (Shell 3)) :=
    quasiMeasurePreserving_fst.comp contactModes_preserving.quasiMeasurePreserving
  filter_upwards [(physicalTensorPair_qmp.comp hm).ae hv] with p hp
  have hAt : v ![p.2.1,p.1.1 0] = 0 := by
    have hTot : (contactModes p).1 0 + (contactModes p).1 1 = p.2.1 := by
      rw [contactModes_pos]
      exact regularPairChart_total p.2
    have hPos : (contactModes p).1 2 = p.1.1 0 := congrFun (contactModes_pos p) 2
    change v ![(contactModes p).1 0 + (contactModes p).1 1,(contactModes p).1 2] = 0 at hp
    rwa [hTot, hPos] at hp
  have hRaw (t : Spins 1) : raw v ((fun _ => p.2.1), t) p.1 = 0 := by
    rw [rawContact_in, hAt, Pi.zero_apply, mul_zero]
  simp only [cartesianShellContact, wickVertexCubeKernelWave, hRaw, mul_zero, Finset.sum_const_zero,
    Pi.zero_apply]

/-- The reverse contact vanishes against a test with zero two-particle
wave. On this block the Hermitian Cartesian form is the forward matrix. -/
theorem rareReturn_reachedPair_cartesianHermitian_matrix (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : H.E) (hu : S.wave 2 u =ᵐ[volume] 0) (hv : S.sign v = -v) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    let K (x y : H.E) := ∫ p, cartesianShellContact c R D.rho ℓ s
      (S.wave 3 x) (S.wave 2 y) p ∂relativeEntry_wickShellMeasure 1
    (Real.sqrt s : ℂ) * (K u v + star (K v u)) =
      ⟪u, (Complex.I * (c.hbar : ℂ)) • rareReturn_ordered_physicalTwoThree S c cut D {n} v⟫_ℂ := by
  intro s ℓ K
  have hZero : K v u = 0 :=
    (integral_congr_ae (reachedPair_cartesianContact_zero_input c R D.rho ℓ s (S.wave 3 v) hu)).trans (integral_zero _ _)
  rw [hZero, star_zero, add_zero]
  exact rareReturn_reachedPair_cartesianUp_matrix S c cut D n R hR hStage u v hv

end QG.Scalar.Fields
