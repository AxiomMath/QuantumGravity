import QG.Scalar.Measurements.Area.Modular.Occupation
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedGibbs
import QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeMonotone
import QG.Scalar.BlackHoles.Records.Memory.MarginalDigitLayout

/-! The finite ground entropy on the given physical interval factors. -/

noncomputable section

open Set
open scoped InnerProductSpace ENNReal
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Recognition QG.Witness
open QG.Approximation QG.Oscillator QG.Scalar.Fields QG.Scalar.Records QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Area.Ground

open private pairIso pairIso_projector from QG.Scalar.BlackHoles.Records.Memory.MarginalDigitLayout
open private state_exists_ne_zero from QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeMonotone

private theorem unitVector_exists {H : Hilbert} (x : H.E) (hx : x ≠ 0) : ∃ z : H.E, ‖z‖ = 1 := by
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

set_option maxHeartbeats 500000 in
private theorem left_factor_unitary {H K L R S : Hilbert} (J : Split H R L) (D : Split K S L)
    (hRange : Set.range J.left.pull = Set.range D.left.pull)
    (x : H.E) (hx : ‖x‖ = 1) (r : R.E) (hr : ‖r‖ = 1) (k : K.E) (hk : ‖k‖ = 1) :
    ∃ V : Unitary H K, ∀ E : Op H, D.left.pull (isometry V.symm.toLinearIsometry E) = J.left.pull E := by
  let I := pairIso J r hr
  let E := projector I
  have hE : E = J.right.pull (outer r r) := pairIso_projector J r hr
  have hcomm (A : Op K) : Commute E (D.left.pull A) := by
    obtain ⟨C, hC⟩ : D.left.pull A ∈ Set.range J.left.pull := by
      rw [hRange]
      exact ⟨A, rfl⟩
    rw [← hC, hE]
    exact (split_commute J C (outer r r)).symm
  obtain ⟨Y, hY⟩ : ∃ Y : Op S, D.right.pull Y = E :=
    ⟨_, left_of_commute (swapLegs D) k hk E hcomm⟩
  have hn : E ≠ 0 := by
    have hfix : E (I x) = I x := by
      change I (I.toContinuousLinearMap.adjoint (I x)) = I x
      rw [adjointIso]
    intro hzero
    rw [hzero, zero_apply] at hfix
    have ht := congrArg norm hfix
    rw [norm_zero, I.norm_map, hx] at ht
    exact zero_ne_one ht
  have hne : ∃ x y, E (D.pair x y) ≠ 0 := by
    by_contra! hb
    apply hn
    apply onTotal (pairTotal D)
    rintro ⟨x, y⟩
    exact hb x y
  obtain ⟨x₀, y₀, hxy⟩ := hne
  have hy : Y y₀ ≠ 0 := by
    intro h
    apply hxy
    rw [← hY, D.second, h]
    exact map_zero (pairWith (swapLegs D) x₀)
  let y := (‖Y y₀‖⁻¹ : ℂ) • Y y₀
  have hy₁ : ‖y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)
  let U := pairIso D y hy₁
  have hfix (v : K.E) : E (U v) = U v := by
    have hp : E (E (D.pair v y₀)) = E (D.pair v y₀) := by
      change I (I.toContinuousLinearMap.adjoint (I (I.toContinuousLinearMap.adjoint (D.pair v y₀)))) =
        I (I.toContinuousLinearMap.adjoint (D.pair v y₀))
      rw [adjointIso]
    rw [← hY, D.second, D.second] at hp
    change E ((pairWith (swapLegs D) v) ((‖Y y₀‖⁻¹ : ℂ) • Y y₀)) =
      (pairWith (swapLegs D) v) ((‖Y y₀‖⁻¹ : ℂ) • Y y₀)
    rw [map_smul, map_smul, ← hY]
    change (‖Y y₀‖⁻¹ : ℂ) • D.right.pull Y (D.pair v (Y y₀)) =
      (‖Y y₀‖⁻¹ : ℂ) • D.pair v (Y y₀)
    rw [D.second]
    exact congrArg ((‖Y y₀‖⁻¹ : ℂ) • ·) hp
  let M := I.toContinuousLinearMap.adjoint.comp U.toContinuousLinearMap
  have hM (v : K.E) : I (M v) = U v := hfix v
  let V : Iso K H :=
    ⟨M.toLinearMap, fun v => by
      change ‖M v‖ = ‖v‖
      rw [← I.norm_map, hM, U.norm_map]⟩
  have hV (v : K.E) : I (V v) = U v := hM v
  have hx₀ : x₀ ≠ 0 := by
    intro he
    apply hxy
    rw [he, show D.pair 0 y₀ = 0 from map_zero (pairWith D y₀), map_zero]
  have hv₀ : V x₀ ≠ 0 := fun he => hx₀ (V.injective (he.trans V.map_zero.symm))
  have hinter (A : Op H) (C : Op K) (ht : J.left.pull A = D.left.pull C) (v : K.E) :
      V (C v) = A (V v) := by
    apply I.injective
    rw [hV]
    change D.pair (C v) y = J.pair (A (V v)) r
    rw [← D.first, ← J.first, ← ht]
    exact congrArg (J.left.pull A) (hV v).symm
  have hVsurj : Function.Surjective V := by
    intro v
    let A : Op H := (⟪V x₀, V x₀⟫_ℂ)⁻¹ • outer v (V x₀)
    obtain ⟨C, hC⟩ : J.left.pull A ∈ Set.range D.left.pull := by
      rw [← hRange]
      exact ⟨A, rfl⟩
    refine ⟨C x₀, (hinter A C hC.symm x₀).trans ?_⟩
    change (⟪V x₀, V x₀⟫_ℂ)⁻¹ • (⟪V x₀, V x₀⟫_ℂ • v) = v
    rw [smul_smul, inv_mul_cancel₀ (fun h => hv₀ ((inner_self_eq_zero (𝕜 := ℂ)).mp h)), one_smul]
  let W : Unitary K H := LinearIsometryEquiv.ofSurjective V hVsurj
  refine ⟨W.symm, fun A => ?_⟩
  obtain ⟨C, hC⟩ : J.left.pull A ∈ Set.range D.left.pull := by
    rw [← hRange]
    exact ⟨A, rfl⟩
  have he : isometry W.toLinearIsometry A = C := by
    apply operatorDiag
    intro v
    change ⟪v, sandwich W.toLinearIsometry.toContinuousLinearMap A v⟫_ℂ = ⟪v, C v⟫_ℂ
    rw [sandwichEntry]
    change ⟪V v, A (V v)⟫_ℂ = _
    rw [← hinter A C hC.symm v, V.inner_map_map]
  change D.left.pull (isometry W.toLinearIsometry A) = J.left.pull A
  rw [he, hC]

private theorem transported_outer {H K : Hilbert} (V : Unitary H K) (v : H.E) :
    isometry V.symm.toLinearIsometry (outer v v) = outer (V v) (V v) := by
  ext u : 1
  change V.symm.toLinearIsometry.toContinuousLinearMap.adjoint
    (⟪v, V.symm u⟫_ℂ • v) = ⟪V v, u⟫_ℂ • V v
  have hAdj : V.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      V.toLinearIsometry.toContinuousLinearMap := V.symm.adjoint_eq_symm
  rw [hAdj, map_smul]
  change ⟪v, V.symm u⟫_ℂ • V v = _
  rw [← V.inner_map_map v (V.symm u), V.apply_symm_apply]

private theorem unit_price_level {n : ℕ} (m : Fin n →₀ ℕ) :
    oneDatePassiveOccupationCost (fun _ : Fin n => 1) m = (Oscillator.level (m : Fin n → ℕ) : ℝ) := by
  rw [oneDatePassiveOccupationCost, Finsupp.sum_fintype _ _ (fun _ => by simp), Oscillator.level, Nat.cast_sum]
  simp

set_option maxHeartbeats 800000 in
/-- On every supplied physical frame, every restriction of the assigned blank
has finite von Neumann entropy at each finite factor, including an empty plane. -/
theorem physicalFrames_blank_vonNeumann {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {H : Harmonics}
    (w : Field x) (B : FlatInverse e H I) (S : Set Species) {L : ℝ} (hL : 0 < L)
    (F : Corners x.H (intervalAlgebra w B S L)) (hF : physicalFrames w B S L F)
    (ω : State x.H) (hω : ∀ A, ω.read A = ev x.o A)
    (z : ∀ n, State (F.space n)) (hz : Restriction F ω z)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c) (T : Sectors x.H)
    (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b) :
    ∀ j, vonNeumann (z j) < ⊤ := by
  classical
  intro j
  obtain ⟨V, hFin, hV, hFrame⟩ := hF j
  obtain ⟨n, q, p, hs, A, hW, hA⟩ := intervalSpan_planeAction_labelled w B V hFin hV hL
  have ho := Cutoffs.vacuumNorm x.D
  obtain ⟨C, J, hJ, hRange⟩ := regularPlane_split_labelled A x.o ho
  have hEq : Set.range J.left.pull = Set.range (F.view j).left.pull :=
    hRange.trans ((congrArg generated hA).trans hFrame.symm)
  let f := occupationBasis (H := oscillatorSpace n) one_pos (planeCoord n)
  have hx : ‖f 0‖ = 1 := f.orthonormal.1 0
  obtain ⟨r, hr⟩ : ∃ r : A.spectator.E, ‖r‖ = 1 := by
    by_contra! h
    have hw₀ (r : A.spectator.E) : r = 0 := by
      by_contra hr
      obtain ⟨u, hu⟩ := unitVector_exists r hr
      exact h u hu
    have hone : (1 : Op x.H) = 0 := by
      apply onTotal (pairTotal J)
      rintro ⟨u, r⟩
      have he : J.pair u r = 0 := by
        apply norm_eq_zero.mp
        rw [pairNorm, hw₀ r, norm_zero, mul_zero]
      simp [he]
    have hxzero : x.o = 0 := DFunLike.congr_fun hone x.o
    simp [hxzero] at ho
  obtain ⟨k, hk⟩ := state_exists_ne_zero (z j)
  obtain ⟨u, hu⟩ := unitVector_exists k hk
  obtain ⟨W, hWJ⟩ := left_factor_unitary J (F.view j) hEq (f 0) hx r hr u hu
  let index := (Finsupp.equivFunOnFinite : (Fin n →₀ ℕ) ≃ Occupation n)
  let v (m : Fin n →₀ ℕ) := W (f (index m))
  have horth : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro m k
    change ⟪W (f (index m)), W (f (index k))⟫_ℂ = _
    rw [W.inner_map_map, orthonormal_iff_ite.mp f.orthonormal]
    simp only [index.injective.eq_iff]
  have htotal : Total v := by
    apply (totalSpan _).mpr
    have hm : Set.range v = W '' Set.range f := by
      rw [← Set.range_comp, show v = (W ∘ f) ∘ index from rfl, index.surjective.range_comp]
    rw [hm]
    change Dense ((Submodule.span ℂ (W.toLinearIsometry.toLinearMap '' Set.range f)) : Set (F.space j).E)
    rw [← Submodule.map_span]
    change Dense (W '' ((Submodule.span ℂ (Set.range f)) : Set (oscillatorSpace n).E))
    exact W.surjective.denseRange.dense_image W.continuous
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr f.dense_span)
  let β := HilbertBasis.mk horth
    (Submodule.dense_iff_topologicalClosure_eq_top.mp ((totalSpan _).mp htotal)).ge
  have hβ (m : Fin n →₀ ℕ) : β m = v m := by
    exact congrFun (HilbertBasis.coe_mk horth _) m
  have hprob (m : Fin n →₀ ℕ) :
      oneDateOccupationProbability (z j) β m =
        (ev x.o (J.left.pull (outer (f (index m)) (f (index m))))).re := by
    change ((z j).read (outer (β m) (β m))).re = _
    rw [hβ, hz j _, ← transported_outer W (f (index m)), hWJ, hω]
  have hm := ground_plane_occupation w hAssigned a T b hBoundary A C J hJ hs hW
  change Summable (fun m => (Oscillator.level m : ℝ) * (ev x.o (J.left.pull (outer (f m) (f m)))).re) at hm
  have hprice (m : Fin n →₀ ℕ) : oneDatePassiveOccupationCost (fun _ : Fin n => 1) m =
      (Oscillator.level (index m) : ℝ) := unit_price_level m
  have hmean : Summable (fun m => oneDateOccupationProbability (z j) β m *
      oneDatePassiveOccupationCost (fun _ : Fin n => 1) m) := by
    simpa only [hprob, hprice, mul_comm, Function.comp_def] using index.summable_iff.mpr hm
  let shell : Fin n → ℕ := fun _ => 0
  have hcard (d : ℕ) : (Fintype.card {i // shell i = d} : ℝ) ≤ (n : ℝ) * ((2 : ℝ) ^ d) ^ 3 := by
    have h₁ : Fintype.card {i // shell i = d} ≤ n := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : {i // shell i = d} → Fin n) Subtype.val_injective
    refine (by exact_mod_cast h₁ : (Fintype.card {i // shell i = d} : ℝ) ≤ n).trans ?_
    have h₂ : 1 ≤ ((2 : ℝ) ^ d) ^ 3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h₂
  exact (oneDatePassiveOccupation_vonNeumann shell (Nat.cast_nonneg n)
    (fun _ => by simp [shell]) hcard (z j) β hmean le_rfl).trans_lt ENNReal.ofReal_lt_top

end QG.Scalar.Measurements.Area.Ground
