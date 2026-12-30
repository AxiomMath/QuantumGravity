import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticProduct
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotOccupations
import QG.Scalar.BlackHoles.Evaporation.Observations.KineticRestriction

/-! Transfer of the finite terminal adjoint derivative with the full spectator. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical NNReal Topology

namespace QG.Scalar.Evaporation.TerminalQuadraticFockTransfer

open ScalarModel Boson Oscillator Recognition Approximation Witness
open QG.Scalar.Geometry.PriorGaussian
open QG.Canonical.CompactModes
open TerminalQuadraticGraph TerminalQuadraticProduct TerminalQuadraticDilation

open private physicalSectors from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private numberSector numberSector_sum numberSector_after
  from QG.Scalar.BlackHoles.Evaporation.Observations.KineticRestriction

variable {n : ℕ} {c : Constants}
  (x : Realized c) (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private abbrev Spectator := (SortedSlotAlgebra.complementFock (physicalSectors x.F) e).E

local instance spectatorComplete : CompleteSpace (Spectator x e) :=
  (SortedSlotAlgebra.complementFock (physicalSectors x.F) e).complete

private abbrev split := SortedSlotAlgebra.slotSplit (physicalSectors x.F) e he

private theorem half_pos : (0 : ℝ) < 1 / 2 := by norm_num
private theorem half_ne : (1 / 2 : ℝ) ≠ 0 := half_pos.ne'

private abbrev oscId (n : ℕ) : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc n :=
  LinearIsometryEquiv.refl ℂ _

private abbrev hermiteCore (n : ℕ) : CorePoly n →ₗ[ℂ] (oscillatorSpace n).E :=
  hermiteLp half_pos

private abbrev hermite (a : Occupation n) : (oscillatorSpace n).E :=
  hermiteCore n (unitPoly half_pos (oscId n) a)

private abbrev activePair (r : Spectator x e) : (oscillatorSpace n).E →L[ℂ] x.H.E :=
  (pairWith (split x e he) r).comp (oscillatorSlot x e he ho).toContinuousLinearEquiv.toContinuousLinearMap

private theorem onFock_symm_pair (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (v : (oscillatorSpace n).E) (r : Spectator x e) :
    (onFock x e he ho U).symm (activePair x e he ho r v) =
      activePair x e he ho r (U.symm v) := by
  apply (onFock x e he ho U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change _ = onFock x e he ho U ((split x e he).pair (oscillatorSlot x e he ho (U.symm v)) r)
  rw [onFock_pair, LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem norm_sq_sum_of_inner_zero {H : Hilbert} {ι : Type*} (s : Finset ι)
    (v : ι → H.E) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj =>
    Finset.sum_eq_single_of_mem j hj fun i hi hij => by rw [h i hi j hj hij, map_zero]

private theorem activePair_sum_norm_sq {ι : Type*} [Fintype ι] (r : ι → Spectator x e)
    (hr : Orthonormal ℂ r) (v : ι → (oscillatorSpace n).E) :
    ‖∑ i, activePair x e he ho (r i) (v i)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [norm_sq_sum_of_inner_zero (H := x.H)]
  · apply Finset.sum_congr rfl
    intro i _
    change ‖(split x e he).pair (oscillatorSlot x e he ho (v i)) (r i)‖ ^ 2 = _
    rw [pairNorm, (oscillatorSlot x e he ho).norm_map, hr.1, mul_one]
  · intro i _ j _ hij
    change ⟪(split x e he).pair (oscillatorSlot x e he ho (v i)) (r i),
      (split x e he).pair (oscillatorSlot x e he ho (v j)) (r j)⟫_ℂ = 0
    rw [(split x e he).inner, hr.2 hij, mul_zero]

/-- Apply the literal three-factor adjoint to any finite sum of Hermite
polynomials paired with orthonormal vectors of the full complement. -/
theorem adjoint_on_orthonormal_spectators {s : Set ℝ} (hs : Convex ℝ s)
    (A : ℝ → Coord n ≃L[ℝ] Coord n) (DA K DK M DM : ℝ → Coord n →L[ℝ] Coord n)
    (hA : ∀ t ∈ s, HasDerivWithinAt (fun u => (A u).toContinuousLinearMap) (DA t) s t)
    {R : ℝ} (hR : 1 ≤ R)
    (hBound : ∀ t ∈ s, ‖(A t).symm.toContinuousLinearMap‖ ≤ R ∧
      |density (A t)| ≤ R ∧ ‖DA t‖ ≤ R)
    {t : ℝ} (ht : t ∈ s) (hK : HasDerivWithinAt K (DK t) s t)
    (hM : HasDerivWithinAt M (DM t) s t) (hSym : (K t).adjoint = K t)
    {ι : Type*} [Fintype ι] (r : ι → Spectator x e) (hr : Orthonormal ℂ r)
    (p : ι → CorePoly n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hBudget : generatorBudget (A t) (K t) (DK t) (DA t) (DM t) ≤ δ) :
    ∃ w : x.H.E,
      HasDerivWithinAt (fun u =>
        (onFock x e he ho (TerminalOscillatorLift.lift half_ne (A u) (K u) (M u))).symm
          (∑ i, activePair x e he ho (r i) (hermiteLp half_pos (p i)))) w s t ∧
      ‖w‖ ^ 2 ≤ δ ^ 2 *
        ∑ i, ‖hermiteLp half_pos (weight half_pos (oscId n) (powerWeight 1) (p i))‖ ^ 2 := by
  have h (i : ι) := adjoint_lift_onCore hs A DA K DK M DM hA hR hBound ht hK hM hSym
    (oscId n) (p i)
  choose w hw hnorm using h
  let w' (i : ι) : (oscillatorSpace n).E := w i
  refine ⟨∑ i, activePair x e he ho (r i) (w' i), ?_, ?_⟩
  · have hrow (i : ι) : HasDerivWithinAt
        (fun u => activePair x e he ho (r i)
          ((TerminalOscillatorLift.lift half_ne (A u) (K u) (M u)).symm (hermiteLp half_pos (p i))))
        (activePair x e he ho (r i) (w' i)) s t :=
      ((activePair x e he ho (r i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hw i)
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hrow i)
    convert hsum using 1
    funext u
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      onFock_symm_pair x e he ho (TerminalOscillatorLift.lift half_ne (A u) (K u) (M u))
        (show (oscillatorSpace n).E from hermiteLp half_pos (p i)) (r i)
  · rw [activePair_sum_norm_sq x e he ho r hr w', Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mpr
    exact (hnorm i).trans (mul_le_mul_of_nonneg_right hBudget (norm_nonneg _))


open QG.Scalar.Records (swapLegs)

private theorem hermite_orthonormal : Orthonormal ℂ (hermite (n := n)) :=
  unitPoly_orthonormal half_pos (oscId n)

/-- Insert an arbitrary spectator in the specified normalized active Hermite column. -/
def occupationColumn (a : Occupation n) : Spectator x e →L[ℂ] x.H.E :=
  pairWith (swapLegs (split x e he)) (oscillatorSlot x e he ho (hermite a))

private theorem occupationColumn_apply (a : Occupation n) (r : Spectator x e) :
    occupationColumn x e he ho a r = activePair x e he ho r (hermite a) :=
  rfl

private theorem column_inner (a b : Occupation n) (u v : Spectator x e) :
    ⟪occupationColumn x e he ho a u, occupationColumn x e he ho b v⟫_ℂ =
      if a = b then ⟪u, v⟫_ℂ else 0 := by
  change ⟪(split x e he).pair (oscillatorSlot x e he ho (hermite a)) u,
    (split x e he).pair (oscillatorSlot x e he ho (hermite b)) v⟫_ℂ = _
  rw [(split x e he).inner, LinearIsometryEquiv.inner_map_map,
    (orthonormal_iff_ite.mp hermite_orthonormal a b)]
  split_ifs
  · exact one_mul _
  · exact zero_mul _

private theorem column_adjoint_column (a b : Occupation n) (v : Spectator x e) :
    (occupationColumn x e he ho a).adjoint (occupationColumn x e he ho b v) =
      if a = b then v else 0 := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, column_inner]
  split_ifs <;> simp

private theorem norm_sq_column_sum (F : Finset (Occupation n)) (r : Occupation n → Spectator x e) :
    ‖∑ a ∈ F, occupationColumn x e he ho a (r a)‖ ^ 2 = ∑ a ∈ F, ‖r a‖ ^ 2 := by
  rw [norm_sq_sum_of_inner_zero (H := x.H)]
  · exact Finset.sum_congr rfl fun a _ => by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), column_inner, ite_eq_left rfl, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  · intro a _ b _ hab
    rw [column_inner, ite_eq_right hab]

private theorem eq_of_column_adjoints {u v : x.H.E}
    (h : ∀ a, (occupationColumn x e he ho a).adjoint u = (occupationColumn x e he ho a).adjoint v) :
    u = v := by
  apply eqByTotal (pairTotal (split x e he))
  rintro ⟨g, r⟩
  obtain ⟨z, rfl⟩ := (oscillatorSlot x e he ho).surjective g
  let B := occupationBasis half_pos (oscId n)
  apply star_injective
  change conj ⟪activePair x e he ho r z, u⟫_ℂ = conj ⟪activePair x e he ho r z, v⟫_ℂ
  rw [inner_conj_symm, inner_conj_symm]
  apply HasSum.unique
    ((innerSL ℂ u).hasSum ((activePair x e he ho r).hasSum (B.hasSum_repr z)))
  have hv := (innerSL ℂ v).hasSum ((activePair x e he ho r).hasSum (B.hasSum_repr z))
  have heq (a : Occupation n) :
      ⟪u, activePair x e he ho r (B a)⟫_ℂ =
        ⟪v, activePair x e he ho r (B a)⟫_ℂ := by
    have ha := congrArg (fun y : Spectator x e => ⟪y, r⟫_ℂ) (h a)
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      occupationColumn_apply] at ha
    rw [show B a = hermite a from occupationBasis_apply half_pos (oscId n) a]
    exact ha
  exact hv.congr_fun fun a => by
    simp only [map_smul, innerSL_apply_apply, heq a]

private def occupationsLE (n m : ℕ) : Finset (Occupation n) :=
  ((eventually_cofinite.mp (level_cofinite.eventually_ge_atTop (m + 1))).subset
    (show {a : Occupation n | level a ≤ m} ⊆ {a | ¬ m + 1 ≤ level a} from fun a ha => by
      simp only [Set.mem_ofPred_eq] at *
      omega)).toFinset

private theorem mem_occupationsLE (m : ℕ) (a : Occupation n) :
    a ∈ occupationsLE n m ↔ level a ≤ m :=
  Set.Finite.mem_toFinset _

private theorem numberSector_adjoint (k : ℕ) : (numberSector x k).adjoint = numberSector x k :=
  (x.F.number.symm _ (measurableSet_singleton _)).star_eq

/-- The original number projection preserves each active Hermite column
and is zero on that column below its active degree. -/
def SectorMatching : Prop :=
  ∀ (k : ℕ) (a : Occupation n) (r : Spectator x e),
    numberSector x k (occupationColumn x e he ho a r) =
      if level a ≤ k then
        occupationColumn x e he ho a
          ((occupationColumn x e he ho a).adjoint (numberSector x k (occupationColumn x e he ho a r)))
      else 0

private theorem sector_coeff_zero (hmatch : SectorMatching x e he ho)
    {k : ℕ} {a : Occupation n} (ha : ¬ level a ≤ k) (v : x.H.E) :
    (occupationColumn x e he ho a).adjoint (numberSector x k v) = 0 := by
  apply ext_inner_left ℂ
  intro r
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
    numberSector_adjoint, hmatch k a r, ite_eq_right ha, inner_zero_left, inner_zero_right]

private theorem sector_expand (hmatch : SectorMatching x e he ho) (v : x.H.E) {k m : ℕ}
    (hkm : k ≤ m) :
    numberSector x k v = ∑ a ∈ occupationsLE n m,
      occupationColumn x e he ho a ((occupationColumn x e he ho a).adjoint (numberSector x k v)) := by
  apply eq_of_column_adjoints x e he ho
  intro a
  simp only [map_sum, column_adjoint_column]
  by_cases ha : a ∈ occupationsLE n m
  · rw [Finset.sum_eq_single_of_mem a ha (fun b _ hb => ite_eq_right (Ne.symm hb)), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (show a ≠ b from fun e => ha (e ▸ hb)))]
    exact sector_coeff_zero x e he ho hmatch
      (fun hak => ha ((mem_occupationsLE m a).mpr (hak.trans hkm))) v

private theorem sector_coeff_orthogonal (hmatch : SectorMatching x e he ho)
    (a : Occupation n) {k l : ℕ} (hkl : k ≠ l) (v : x.H.E) :
    ⟪(occupationColumn x e he ho a).adjoint (numberSector x k v),
      (occupationColumn x e he ho a).adjoint (numberSector x l v)⟫_ℂ = 0 := by
  let C := occupationColumn x e he ho a
  change ⟪C.adjoint (numberSector x k v), C.adjoint (numberSector x l v)⟫_ℂ = 0
  by_cases hal : level a ≤ l
  · have hblock (u : Spectator x e) :
        numberSector x l (C u) = C (C.adjoint (numberSector x l (C u))) :=
      (hmatch l a u).trans (ite_eq_left hal)
    have hcomp (u : x.H.E) :
        C.adjoint (numberSector x l u) = C.adjoint (numberSector x l (C (C.adjoint u))) := by
      apply ext_inner_left ℂ
      intro r
      simp only [ContinuousLinearMap.adjoint_inner_right]
      rw [← ContinuousLinearMap.adjoint_inner_left, numberSector_adjoint,
        ← ContinuousLinearMap.adjoint_inner_left, numberSector_adjoint, hblock]
      let w := C.adjoint (numberSector x l (C r))
      calc
        ⟪C w, u⟫_ℂ = ⟪w, C.adjoint u⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right C w u).symm
        _ = ⟪w, C.adjoint (C (C.adjoint u))⟫_ℂ := by
          rw [show C.adjoint (C (C.adjoint u)) = C.adjoint u from
            (column_adjoint_column x e he ho a a _).trans (ite_eq_left rfl)]
        _ = _ := ContinuousLinearMap.adjoint_inner_right C w _
    have hnot : (l : ℝ) ∉ ({(k : ℝ)} : Set ℝ) := by
      rw [Set.mem_singleton_iff]
      exact fun h => hkl (Nat.cast_injective h).symm
    have hz : C.adjoint (numberSector x l (C (C.adjoint (numberSector x k v)))) = 0 := by
      rw [← hcomp]
      change C.adjoint (numberSector x l (x.F.number.P {(k : ℝ)} v)) = 0
      rw [numberSector_after _ _ (measurableSet_singleton _), ite_eq_right hnot, map_zero]
    rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
      numberSector_adjoint, hblock, hz, map_zero, inner_zero_left]
  · rw [sector_coeff_zero x e he ho hmatch hal, inner_zero_right]

private theorem cut_eq_sum (m : ℕ) (v : x.H.E) :
    numberCut x m v = ∑ k ∈ Finset.range (m + 1), numberSector x k (numberCut x m v) := by
  have hz (k : ℕ) (hk : k ∉ Finset.range (m + 1)) :
      numberSector x k (numberCut x m v) = 0 := by
    change numberSector x k (x.F.number.P (Set.Iic (m : ℝ)) v) = 0
    rw [numberSector_after _ _ measurableSet_Iic, ite_eq_right]
    simpa only [Set.mem_Iic, Nat.cast_le, Finset.mem_range, Nat.lt_succ_iff] using hk
  have hs : HasSum (fun k => numberSector x k (numberCut x m v))
      (∑ k ∈ Finset.range (m + 1), numberSector x k (numberCut x m v)) :=
    hasSum_sum_of_ne_finset_zero hz
  exact (numberSector_sum (numberCut x m v)).unique hs

private theorem sector_weighted_bound (hmatch : SectorMatching x e he ho)
    (m : ℕ) (v : x.H.E) {G : ℝ} (hv : numberGraph x (numberCut x m v) G) :
    ∃ r : Occupation n → Spectator x e,
      numberCut x m v = ∑ a ∈ occupationsLE n m, occupationColumn x e he ho a (r a) ∧
      ∑ a ∈ occupationsLE n m, powerWeight 1 a ^ 2 * ‖r a‖ ^ 2 ≤ G ^ 2 := by
  let u := numberCut x m v
  let F := occupationsLE n m
  let I := Finset.range (m + 1)
  let b (a : Occupation n) (k : ℕ) :=
    (occupationColumn x e he ho a).adjoint (numberSector x k u)
  have hexpand (k : ℕ) (hk : k ∈ I) :
      numberSector x k u = ∑ a ∈ F, occupationColumn x e he ho a (b a k) :=
    sector_expand x e he ho hmatch u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine ⟨fun a => ∑ k ∈ I, b a k, ?_, ?_⟩
  · rw [cut_eq_sum x m v]
    change ∑ k ∈ I, numberSector x k u =
      ∑ a ∈ F, occupationColumn x e he ho a (∑ k ∈ I, b a k)
    simp only [map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl hexpand
  · calc
      _ = ∑ k ∈ I, ∑ a ∈ F, powerWeight 1 a ^ 2 * ‖b a k‖ ^ 2 := by
        have hb (a : Occupation n) :
            ‖∑ k ∈ I, b a k‖ ^ 2 = ∑ k ∈ I, ‖b a k‖ ^ 2 :=
          norm_sq_sum_of_inner_zero (H := SortedSlotAlgebra.complementFock (physicalSectors x.F) e)
            I (b a) (fun _ _ _ _ hkl => sector_coeff_orthogonal x e he ho hmatch a hkl u)
        simp only [hb, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ k ∈ I, (1 + (k : ℝ)) ^ 3 * ‖numberSector x k u‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [hexpand k hk, norm_sq_column_sum x e he ho, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro a _
        by_cases h : level a ≤ k
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          simp only [powerWeight, pow_one]
          have hle : (level a : ℝ) ≤ k := Nat.cast_le.mpr h
          have hn : 0 ≤ (1 + (level a : ℝ)) := by positivity
          have hk' : 1 ≤ (1 + (k : ℝ)) := le_add_of_nonneg_right (Nat.cast_nonneg k)
          calc
            _ ≤ (1 + (k : ℝ)) ^ 2 := (sq_le_sq₀ hn (by positivity)).mpr (add_le_add_right hle 1)
            _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg (1 + (k : ℝ)))]
        · simp only [b, sector_coeff_zero x e he ho hmatch h, norm_zero, zero_pow (by decide : 2 ≠ 0),
            mul_zero, le_refl]
      _ ≤ G ^ 2 := by
        rw [← hv.2.tsum_eq]
        exact hv.2.summable.sum_le_tsum _ (fun k _ => by positivity)


private theorem weighted_polynomial_decompose (F : Finset (Occupation n))
    (r : Occupation n → Spectator x e) :
    ∃ (q : ℕ) (s : Fin q → Spectator x e) (p : Fin q → CorePoly n),
      Orthonormal ℂ s ∧
      (∑ a ∈ F, occupationColumn x e he ho a (r a)) =
        ∑ j, activePair x e he ho (s j) (hermiteLp half_pos (p j)) ∧
      (∑ j, ‖hermiteLp half_pos (weight half_pos (oscId n) (powerWeight 1) (p j))‖ ^ 2) =
        ∑ a ∈ F, powerWeight 1 a ^ 2 * ‖r a‖ ^ 2 := by
  let V := Submodule.span ℂ (Set.range fun a : F => r a)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let B := stdOrthonormalBasis ℂ V
  let s (j : Fin (Module.finrank ℂ V)) : Spectator x e := B j
  let u (a : F) : V := ⟨r a, Submodule.subset_span ⟨a, rfl⟩⟩
  let b (a : Occupation n) (j : Fin (Module.finrank ℂ V)) : ℂ :=
    if ha : a ∈ F then ⟪B j, u ⟨a, ha⟩⟫_ℂ else 0
  let p (j : Fin (Module.finrank ℂ V)) : CorePoly n :=
    ∑ a ∈ F, b a j • unitPoly half_pos (oscId n) a
  have hr (a : Occupation n) (ha : a ∈ F) : (∑ j, b a j • s j) = r a := by
    have h := congrArg (fun v : V => (v : Spectator x e)) (B.sum_repr (u ⟨a, ha⟩))
    simpa only [b, ha, dite_true, s, OrthonormalBasis.repr_apply_apply,
      Submodule.coe_sum, Submodule.coe_smul] using h
  have hnorm (a : Occupation n) (ha : a ∈ F) : (∑ j, ‖b a j‖ ^ 2) = ‖r a‖ ^ 2 := by
    have h := B.sum_sq_norm_inner_right (u ⟨a, ha⟩)
    change _ = ‖r a‖ ^ 2 at h
    simpa only [b, ha, dite_true] using h
  have hs : Orthonormal ℂ s := by
    refine ⟨fun j => ?_, fun a d had => ?_⟩
    · exact B.orthonormal.1 j
    · exact B.orthonormal.2 had
  refine ⟨_, s, p, hs, ?_, ?_⟩
  · symm
    change (∑ j, activePair x e he ho (s j) (hermiteCore n (p j))) = _
    simp only [p, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    change (∑ j, b a j • activePair x e he ho (s j) (hermite a)) = _
    simp only [← occupationColumn_apply, ← map_smul, ← map_sum, hr a ha]
  · have hp (j : Fin (Module.finrank ℂ V)) :
        (show (oscillatorSpace n).E from
          hermiteLp half_pos (weight half_pos (oscId n) (powerWeight 1) (p j))) =
          ∑ a ∈ F, (b a j * (powerWeight 1 a : ℂ)) • hermite a := by
      change hermiteCore n (weight half_pos (oscId n) (powerWeight 1) (p j)) =
        ∑ a ∈ F, (b a j * (powerWeight 1 a : ℂ)) •
          hermiteCore n (unitPoly half_pos (oscId n) a)
      simp only [p, map_sum, map_smul, weight_unitPoly, smul_smul]
    have hsq (j : Fin (Module.finrank ℂ V)) :
        ‖hermiteLp half_pos (weight half_pos (oscId n) (powerWeight 1) (p j))‖ ^ 2 =
          ∑ a ∈ F, powerWeight 1 a ^ 2 * ‖b a j‖ ^ 2 := by
      change ‖(show (oscillatorSpace n).E from
        hermiteLp half_pos (weight half_pos (oscId n) (powerWeight 1) (p j)))‖ ^ 2 = _
      rw [hp, norm_sq_sum_of_inner_zero (H := oscillatorSpace n)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_smul, hermite_orthonormal.1, mul_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
      · intro a _ d _ had
        rw [inner_smul_left, inner_smul_right, hermite_orthonormal.2 had, mul_zero, mul_zero]
    simp only [hsq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a ha => by rw [← Finset.mul_sum, hnorm a ha]


section PhysicalColumns

open QG.Scalar.Microscopic QG.Scalar.Evaporation.SortedSlotAlgebra
open private modeInclusion modeInclusion_coherent_finite occupationProduct occupationCoefficient
  remainderCoherent from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private physicalExpVec_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private numberSector_exp_smul from QG.Scalar.BlackHoles.Evaporation.Observations.KineticRestriction

private abbrev PS := physicalSectors x.F

private abbrev PhysicalLabel (e : Fin n → Amp) :=
  (Fin n →₀ ℂ) × RemainderAmplitude e

private def labelAmp (p : PhysicalLabel e) : Amp := portSum e p.1 + p.2.val.val

include he in
private theorem labelAmp_valid (p : PhysicalLabel e) : Amplitude (labelAmp e p) :=
  amplitude_add (portSum_valid e he p.1) p.2.val.property

private def scaleLabel (z : ℂ) (p : PhysicalLabel e) : PhysicalLabel e :=
  ⟨z • p.1, ⟨⟨z • p.2.val.val, amplitude_smul z p.2.val.property⟩, fun i => by
    rw [pair_smul_right, p.2.property i, mul_zero]⟩⟩

private theorem labelAmp_scale (z : ℂ) (p : PhysicalLabel e) :
    labelAmp e (scaleLabel e z p) = z • labelAmp e p := by
  change portSum e (z • p.1) + z • p.2.val.val = z • (portSum e p.1 + p.2.val.val)
  rw [map_smul, smul_add]

include ho in
private theorem modeGram (i j : Fin n) :
    pairAmp (e i) (e j) = @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0 := by
  by_cases h : i = j
  · simpa only [ite_eq_left h] using ho i j
  · simpa only [ite_eq_right h] using ho i j

private abbrev modeDecidableEq : DecidableEq (Fin n) :=
  fun i j => Classical.propDecidable (i = j)

private abbrev physicalColumn (a : Fin n →₀ ℕ) : Spectator x e →L[ℂ] x.H.E :=
  (@modeInclusion (Fin n) x.H e he modeDecidableEq (modeGram e ho) (PS x) a).toContinuousLinearMap

private theorem physicalColumn_adj_isometry (a : Fin n →₀ ℕ) (r : Spectator x e) :
    (physicalColumn x e he ho a).adjoint (physicalColumn x e he ho a r) = r := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (@modeInclusion (Fin n) x.H e he modeDecidableEq (modeGram e ho) (PS x) a).inner_map_map _ _

private theorem physicalColumn_adj_coherent (a : Fin n →₀ ℕ) (p : PhysicalLabel e) :
    (physicalColumn x e he ho a).adjoint (x.F.expVec (labelAmp e p)) =
      occupationProduct p.1 a • remainderCoherent e (PS x) p.2 := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, physicalExpVec_eq x.F (labelAmp_valid e he p), inner_smul_right]
  exact @modeInclusion_coherent_finite (Fin n) x.H e he modeDecidableEq (modeGram e ho) (PS x) p.1 p.2 a u

private abbrev columnProjection (a : Fin n →₀ ℕ) : Op x.H :=
  (physicalColumn x e he ho a).comp (physicalColumn x e he ho a).adjoint

private theorem occupationProduct_scale (z : ℂ) (v : Fin n →₀ ℂ) (a : Fin n →₀ ℕ) :
    occupationProduct (z • v : Fin n →₀ ℂ) a =
      z ^ (∑ i, a i) * occupationProduct v a := by
  unfold occupationProduct
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp [occupationCoefficient]),
    Finsupp.prod_fintype _ _ (fun _ => by simp [occupationCoefficient])]
  simp only [Finsupp.smul_apply, smul_eq_mul, occupationCoefficient, mul_pow, mul_div_assoc,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem projection_matrix_entry (a : Fin n →₀ ℕ) (p q : PhysicalLabel e) :
    ⟪x.F.expVec (labelAmp e p), columnProjection x e he ho a (x.F.expVec (labelAmp e q))⟫_ℂ =
      conj (occupationProduct p.1 a) * occupationProduct q.1 a *
        Complex.exp (pairAmp p.2.val.val q.2.val.val) := by
  change ⟪x.F.expVec (labelAmp e p),
    physicalColumn x e he ho a ((physicalColumn x e he ho a).adjoint (x.F.expVec (labelAmp e q)))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, physicalColumn_adj_coherent x e he ho,
    physicalColumn_adj_coherent x e he ho, inner_smul_left, inner_smul_right, ← mul_assoc]
  congr 1
  exact (PS x).coherent_pair p.2.val.property q.2.val.property

private theorem projection_entry_scale (a : Fin n →₀ ℕ) (p q : PhysicalLabel e) (z : ℂ) :
    ⟪x.F.expVec (labelAmp e p), columnProjection x e he ho a (x.F.expVec (z • labelAmp e q))⟫_ℂ =
      ⟪x.F.expVec (conj z • labelAmp e p), columnProjection x e he ho a (x.F.expVec (labelAmp e q))⟫_ℂ := by
  rw [← labelAmp_scale e z q, ← labelAmp_scale e (conj z) p, projection_matrix_entry,
    projection_matrix_entry]
  simp only [scaleLabel, occupationProduct_scale, map_mul, map_pow, starRingEnd_self_apply,
    pair_smul_right, pair_smul_left]
  rw [mul_comm z (pairAmp _ _)]
  ring

private theorem expVec_sector_series (u : x.H.E) {f : Amp} (hf : Amplitude f) (z : ℂ) :
    HasSum (fun k => ⟪u, numberSector x k (x.F.expVec f)⟫_ℂ * z ^ k)
      ⟪u, x.F.expVec (z • f)⟫_ℂ := by
  apply ((innerSL ℂ u).hasSum (numberSector_sum (x.F.expVec (z • f)))).congr_fun
  intro k
  rw [innerSL_apply_apply, numberSector_exp_smul k z hf, inner_smul_right, mul_comm]

private theorem expVec_sector_series_left (u : x.H.E) {f : Amp} (hf : Amplitude f) (z : ℂ) :
    HasSum (fun k => ⟪numberSector x k (x.F.expVec f), u⟫_ℂ * z ^ k)
      ⟪x.F.expVec (conj z • f), u⟫_ℂ := by
  simpa only [map_mul, map_pow, starRingEnd_self_apply, inner_conj_symm] using
    Complex.hasSum_conj'.mpr (expVec_sector_series x u hf (conj z))

private theorem columnProjection_commutes (a : Fin n →₀ ℕ) (k : ℕ) (v : x.H.E) :
    columnProjection x e he ho a (numberSector x k v) =
      numberSector x k (columnProjection x e he ho a v) := by
  let Q := columnProjection x e he ho a
  suffices Q.comp (numberSector x k) = (numberSector x k).comp Q from DFunLike.congr_fun this v
  have hTotal : Total (fun p : PhysicalLabel e => x.F.expVec (labelAmp e p)) := by
    have heq : (fun p : PhysicalLabel e => x.F.expVec (labelAmp e p)) =
        physicalCoherent e (PS x) := funext fun p => physicalExpVec_eq x.F (labelAmp_valid e he p)
    rw [heq]
    exact physicalCoherent_total e he (PS x)
  apply onTotal hTotal
  intro q
  apply eqByTotal hTotal
  intro p
  let u := x.F.expVec (labelAmp e p)
  let w := x.F.expVec (labelAmp e q)
  let A (j : ℕ) := ⟪u, Q (numberSector x j w)⟫_ℂ
  let B (j : ℕ) := ⟪numberSector x j u, Q w⟫_ℂ
  have hab (z : ℂ) : HasSum (fun j => (A j - B j) * z ^ j) 0 := by
    have ha := expVec_sector_series x (Q.adjoint u) (labelAmp_valid e he q) z
    have hb := expVec_sector_series_left x (Q w) (labelAmp_valid e he p) z
    have h := ha.sub hb
    rw [ContinuousLinearMap.adjoint_inner_left, projection_entry_scale x e he ho a p q z, sub_self] at h
    simpa only [sub_mul, A, B, ContinuousLinearMap.adjoint_inner_left] using h
  have hab' := sub_eq_zero.mp (power_coeff_zero hab k)
  change A k = ⟪u, numberSector x k (Q w)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, numberSector_adjoint]
  exact hab'

private theorem physicalColumn_preserved (a : Fin n →₀ ℕ) (k : ℕ) (r : Spectator x e) :
    numberSector x k (physicalColumn x e he ho a r) =
      physicalColumn x e he ho a
        ((physicalColumn x e he ho a).adjoint (numberSector x k (physicalColumn x e he ho a r))) := by
  symm
  change columnProjection x e he ho a (numberSector x k (physicalColumn x e he ho a r)) = _
  rw [columnProjection_commutes]
  change numberSector x k (physicalColumn x e he ho a
    ((physicalColumn x e he ho a).adjoint (physicalColumn x e he ho a r))) = _
  rw [physicalColumn_adj_isometry]

set_option maxHeartbeats 500000 in
private theorem physicalColumn_below_degree (a : Fin n →₀ ℕ) (k : ℕ) (r : Spectator x e)
    (hk : k < ∑ i, a i) :
    numberSector x k (physicalColumn x e he ho a r) = 0 := by
  have hTotal : Total (fun p : PhysicalLabel e => x.F.expVec (labelAmp e p)) := by
    have heq : (fun p : PhysicalLabel e => x.F.expVec (labelAmp e p)) =
        physicalCoherent e (PS x) := funext fun p => physicalExpVec_eq x.F (labelAmp_valid e he p)
    rw [heq]
    exact physicalCoherent_total e he (PS x)
  apply eqByTotal hTotal
  intro p
  rw [inner_zero_right]
  apply star_injective
  change conj ⟪x.F.expVec (labelAmp e p), numberSector x k (physicalColumn x e he ho a r)⟫_ℂ = conj 0
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, numberSector_adjoint]
  let d := ∑ i, a i
  let q : PhysicalLabel e := (0, p.2)
  let A (j : ℕ) := ⟪physicalColumn x e he ho a r, numberSector x j (x.F.expVec (labelAmp e p))⟫_ℂ
  let B (j : ℕ) := occupationProduct p.1 a *
    ⟪physicalColumn x e he ho 0 r, numberSector x j (x.F.expVec (labelAmp e q))⟫_ℂ
  let C (j : ℕ) := if d ≤ j then B (j - d) else 0
  have hcoh (b : Fin n →₀ ℕ) (q : PhysicalLabel e) :
      ⟪physicalColumn x e he ho b r, x.F.expVec (labelAmp e q)⟫_ℂ =
        occupationProduct q.1 b * ⟪r, remainderCoherent e (PS x) q.2⟫_ℂ := by
    rw [physicalExpVec_eq x.F (labelAmp_valid e he q)]
    exact @modeInclusion_coherent_finite (Fin n) x.H e he modeDecidableEq (modeGram e ho) (PS x) q.1 q.2 b r
  have hab (z : ℂ) : HasSum (fun j => (A j - C j) * z ^ j) 0 := by
    have hA := expVec_sector_series x (physicalColumn x e he ho a r) (labelAmp_valid e he p) z
    have hB := (expVec_sector_series x (physicalColumn x e he ho 0 r) (labelAmp_valid e he q) z).mul_left
      (occupationProduct p.1 a * z ^ d)
    have htail : HasSum (fun j => C (j + d) * z ^ (j + d))
        (occupationProduct p.1 a * z ^ d *
          ⟪physicalColumn x e he ho 0 r, x.F.expVec (z • labelAmp e q)⟫_ℂ) := by
      apply hB.congr_fun
      intro j
      simp only [C, B, Nat.le_add_left, ite_eq_left, Nat.add_sub_cancel, pow_add]
      ring
    have hC := HasSum.sum_range_add (f := fun j : ℕ => C j * z ^ j) (k := d) htail
    have hs : ∑ j ∈ Finset.range d, C j * z ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [C, ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj)), zero_mul]
    rw [hs, zero_add] at hC
    have heq :
        ⟪physicalColumn x e he ho a r, x.F.expVec (z • labelAmp e p)⟫_ℂ =
          occupationProduct p.1 a * z ^ d *
            ⟪physicalColumn x e he ho 0 r, x.F.expVec (z • labelAmp e q)⟫_ℂ := by
      rw [← labelAmp_scale e z p, ← labelAmp_scale e z q, hcoh, hcoh]
      have hzero : occupationProduct (scaleLabel e z q).1 0 = 1 := by
        simp only [occupationProduct, Finsupp.prod_zero_index]
      rw [hzero, one_mul, show (scaleLabel e z q).2 = (scaleLabel e z p).2 from rfl,
        show (scaleLabel e z p).1 = z • p.1 from rfl, occupationProduct_scale]
      exact congrArg (· * ⟪r, remainderCoherent e (PS x) (scaleLabel e z p).2⟫_ℂ)
        (mul_comm (z ^ d) (occupationProduct p.1 a))
    rw [heq] at hA
    simpa only [sub_mul, sub_self, A] using hA.sub hC
  rw [map_zero]
  change A k = 0
  exact (sub_eq_zero.mp (power_coeff_zero hab k)).trans (ite_eq_right (Nat.not_le.mpr hk))

/-- The remaining oscillator-to-slot identification is allowed one
unit scalar per occupation. The physical sector identities are independent of those scalars. -/
def HermiteSlotMatching : Prop :=
  ∀ a : Occupation n, ∃ z : ℂ, ‖z‖ = 1 ∧
    oscillatorSlot x e he ho (hermite a) =
      z • slotNumber (PS x) e he (modeGram e ho) (Finsupp.equivFunOnFinite.symm a)

theorem sectorMatching_of_hermiteSlotMatching (h : HermiteSlotMatching x e he ho) :
    SectorMatching x e he ho := by
  intro k a r
  let b : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  obtain ⟨z, hz, hchart⟩ := h a
  have hC (u : Spectator x e) :
      occupationColumn x e he ho a u = z • physicalColumn x e he ho b u := by
    change (split x e he).pair (oscillatorSlot x e he ho (hermite a)) u = _
    rw [hchart]
    change pairWith (split x e he) u (z • slotNumber (PS x) e he (modeGram e ho) b) = _
    rw [map_smul]
    exact congrArg (z • ·) (slotNumber_pair (PS x) e he (modeGram e ho) b u)
  by_cases hk : level a ≤ k
  · rw [ite_eq_left hk]
    let u := (physicalColumn x e he ho b).adjoint (numberSector x k (physicalColumn x e he ho b r))
    have hw : numberSector x k (occupationColumn x e he ho a r) =
        occupationColumn x e he ho a u := by
      rw [hC r, map_smul, physicalColumn_preserved x e he ho b k r, hC u]
    rw [hw, column_adjoint_column, ite_eq_left rfl]
  · rw [ite_eq_right hk, hC, map_smul, physicalColumn_below_degree x e he ho b k r, smul_zero]
    exact Nat.lt_of_not_ge hk

end PhysicalColumns

open private pathTime pathTopLeft from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph
open private matrixMap matrixMap_adj matrixChange from QG.Scalar.Geometry.Normalization.PriorGaussianSqueeze

section Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {J : (TerminalQuadraticGraph.Phase n →L[ℝ] TerminalQuadraticGraph.Phase n)ˣ} {J₀ : (E →L[ℝ] E)ˣ}
  {L V : ℝ → E →L[ℝ] TerminalQuadraticGraph.Phase n} {b : ℝ≥0}
  (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)

private abbrev S (t : ℝ) := P.matrix (pathTime t)

private abbrev changePath (t : ℝ) :=
  matrixChange (S P t).toBlocks₁₁ (pathTopLeft P hNear t)

private abbrev lowerPath (t : ℝ) :=
  matrixMap ((S P t).toBlocks₂₁ * (S P t).toBlocks₁₁⁻¹)

private abbrev upperPath (t : ℝ) :=
  matrixMap ((S P t).toBlocks₁₁⁻¹ * (S P t).toBlocks₁₂)

include hNear in
private theorem lowerPath_symmetric (t : ℝ) : (lowerPath P t).adjoint = lowerPath P t := by
  have hs := P.symplectic (pathTime t) (pathTime t).property
  let W := S P t
  have h := TerminalSymplecticBlocks.factor W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂
    (pathTopLeft P hNear t) (by simpa only [Matrix.fromBlocks_toBlocks] using hs)
  exact (matrixMap_adj _).trans (congrArg matrixMap h.1)

/-- The actual three blocks, with the differentiability and uniform price
used by the finite oscillator estimate. -/
structure BlockDerivativeData (δ : ℝ) where
  DA : ℝ → Coord n →L[ℝ] Coord n
  DK : ℝ → Coord n →L[ℝ] Coord n
  DM : ℝ → Coord n →L[ℝ] Coord n
  differentiateA : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun u => (changePath P hNear u).toContinuousLinearMap) (DA t)
      (Set.Icc 0 1) t
  differentiateK : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (lowerPath P) (DK t) (Set.Icc 0 1) t
  differentiateM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (upperPath P) (DM t) (Set.Icc 0 1) t
  R : ℝ
  one_le_R : 1 ≤ R
  matrix_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(changePath P hNear t).symm.toContinuousLinearMap‖ ≤ R ∧
    |density (changePath P hNear t)| ≤ R ∧ ‖DA t‖ ≤ R
  budget : ∀ t ∈ Set.Ico (0 : ℝ) 1,
    generatorBudget (changePath P hNear t) (lowerPath P t) (DK t) (DA t) (DM t) ≤ δ

/-- The finite oscillator estimate on the original physical sharp cuts
retains its coefficient and uses the total physical number graph. -/
theorem adjointGeneratorBound {δ : ℝ} (hδ : 0 ≤ δ)
    (hmatch : SectorMatching x e he ho) (D : BlockDerivativeData P hNear δ) :
    AdjointGeneratorBound x e he ho P hNear δ := by
  intro m v G hGraph
  obtain ⟨r, hcut, hweighted⟩ := sector_weighted_bound x e he ho hmatch m v hGraph
  obtain ⟨q, s, p, hs, hsum, hcost⟩ :=
    weighted_polynomial_decompose x e he ho (occupationsLE n m) r
  have hexists (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ w : x.H.E,
        HasDerivWithinAt
          (fun u => (pathLift x e he ho P hNear u).symm (numberCut x m v))
          w (Set.Icc 0 1) t ∧ (t ∈ Set.Ico (0 : ℝ) 1 → ‖w‖ ≤ δ * G) := by
    let g := generatorBudget (changePath P hNear t) (lowerPath P t) (D.DK t) (D.DA t) (D.DM t)
    let d := if t ∈ Set.Ico (0 : ℝ) 1 then δ else max 0 g
    have hd : 0 ≤ d := by
      dsimp only [d]
      split_ifs
      · exact hδ
      · exact le_max_left _ _
    have hg : g ≤ d := by
      dsimp only [d]
      split_ifs with ht'
      · exact D.budget t ht'
      · exact le_max_right _ _
    obtain ⟨w, hw, hnorm⟩ :=
      adjoint_on_orthonormal_spectators x e he ho (convex_Icc 0 1)
        (changePath P hNear) D.DA (lowerPath P) D.DK (upperPath P) D.DM
        D.differentiateA D.one_le_R D.matrix_bound ht
        (D.differentiateK t ht) (D.differentiateM t ht) (lowerPath_symmetric P hNear t) s hs p hd hg
    refine ⟨w, ?_, ?_⟩
    · rw [hcut, hsum]
      exact hw
    · intro ht'
      have hdt : d = δ := ite_eq_left ht'
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ hGraph.1)).mp
      rw [mul_pow]
      rw [hcost, hdt] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left hweighted (sq_nonneg _))
  let f (t : ℝ) := if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hexists t ht).choose else 0
  refine ⟨f, fun t ht => ?_, fun t ht => ?_⟩
  · simpa only [f, dite_eq_left ht] using (hexists t ht).choose_spec.1
  · have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    simpa only [f, dite_eq_left ht'] using (hexists t ht').choose_spec.2 ht

/-- The original-graph endpoint comparison conditional on the
oscillator-to-slot matching and the actual block derivative data. -/
theorem graphComparison_of_hermiteSlotMatching {δ : ℝ} (hδ : 0 ≤ δ)
    (h : HermiteSlotMatching x e he ho) (D : BlockDerivativeData P hNear δ)
    (v : x.H.E) (G : ℝ) (hv : numberGraph x v G) :
    ‖pathLift x e he ho P hNear 1 v - v‖ ≤ δ * G ∧
      ‖(pathLift x e he ho P hNear 1).symm v - v‖ ≤ δ * G :=
  graph_comparison x e he ho P hNear hδ
    (adjointGeneratorBound x e he ho P hNear hδ (sectorMatching_of_hermiteSlotMatching x e he ho h) D)
    v G hv

end Path

end QG.Scalar.Evaporation.TerminalQuadraticFockTransfer
