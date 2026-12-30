import QG.Scalar.BlackHoles.Records.Memory.Coordinates

/-! Digit coordinates for arbitrary splits with the same two tape algebras. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.RecordTape Witness Recognition Canonical.BodyLaunch

private def pairIso {H K L : Hilbert} (J : Split H K L) (z : K.E) (hz : ‖z‖ = 1) :
    Iso H L :=
  ⟨(pairWith J z).toLinearMap, fun x => by
    change ‖J.pair x z‖ = ‖x‖
    rw [pairNorm, hz, mul_one]⟩

private theorem pairIso_projector {H K L : Hilbert} (J : Split H K L)
    (z : K.E) (hz : ‖z‖ = 1) :
    projector (pairIso J z hz) = J.right.pull (outer z z) := by
  let I := pairIso J z hz
  apply onTotal (pairTotal J)
  rintro ⟨x, y⟩
  have hadj : I.toContinuousLinearMap.adjoint (J.pair x y) = ⟪z, y⟫_ℂ • x := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪J.pair v z, J.pair x y⟫_ℂ = _
    rw [J.inner, inner_smul_right, mul_comm]
  change I (I.toContinuousLinearMap.adjoint (J.pair x y)) = _
  rw [hadj, map_smul, J.second]
  change ⟪z, y⟫_ℂ • J.pair x z = J.pair x (⟪z, y⟫_ℂ • z)
  exact (map_smul (pairWith (swapLegs J) x) _ _).symm

/-- A split of the same tape that generates its specified two algebras
has a digit layout on every cut. The layout may depend on the cut. -/
theorem digitLayout_exists (P : Tape) (D : Marginals P) (S : P.Part) :
    ∃ U : Unitary (Register (CutString S)) (D.H S), ∀ T : Op (Register (CutString S)),
      D.read S (isometry U.symm.toLinearIsometry T) = (canonicalMarginals P).read S T := by
  let A := tapeSplit P S
  let B := D.split S
  let b : CutString (P := P) Sᶜ := fun j => ⟨0, P.positive j.val⟩
  let z := ket b
  have hz : ‖z‖ = 1 := (EuclideanSpace.basisFun _ ℂ).norm_eq_one b
  let I := pairIso A z hz
  let E := projector I
  have hright : Set.range A.right.pull = Set.range B.right.pull :=
    (tape_right P S).trans (D.right S).symm
  have hleft : Set.range A.left.pull = Set.range B.left.pull :=
    (tape_left P S).trans (D.left S).symm
  obtain ⟨Y, hY⟩ : E ∈ Set.range B.right.pull := by
    rw [← hright, show E = A.right.pull (outer z z) from pairIso_projector A z hz]
    exact ⟨_, rfl⟩
  have hn : E ≠ 0 := by
    let a : CutString (P := P) S := fun j => ⟨0, P.positive j.val⟩
    have hfix : E (I (ket a)) = I (ket a) := by
      change I (I.toContinuousLinearMap.adjoint (I (ket a))) = _
      rw [adjointIso]
    intro hzero
    rw [hzero, zero_apply] at hfix
    have hn := congrArg norm hfix
    rw [norm_zero, I.norm_map, show ‖ket a‖ = 1 from (EuclideanSpace.basisFun _ ℂ).norm_eq_one a] at hn
    exact zero_ne_one hn
  have hne : ∃ x y, E (B.pair x y) ≠ 0 := by
    by_contra! hb
    apply hn
    apply onTotal (pairTotal B)
    rintro ⟨x, y⟩
    exact hb x y
  obtain ⟨x₀, y₀, hxy⟩ := hne
  have hy : Y y₀ ≠ 0 := by
    intro h
    apply hxy
    rw [← hY, B.second, h]
    exact map_zero (pairWith (swapLegs B) x₀)
  let y := (‖Y y₀‖⁻¹ : ℂ) • Y y₀
  have hy₁ : ‖y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)
  let K := pairIso B y hy₁
  have hfix (x : (D.H S).E) : E (K x) = K x := by
    have hp : E (E (B.pair x y₀)) = E (B.pair x y₀) := by
      change I (I.toContinuousLinearMap.adjoint (I (I.toContinuousLinearMap.adjoint (B.pair x y₀)))) =
        I (I.toContinuousLinearMap.adjoint (B.pair x y₀))
      rw [adjointIso]
    rw [← hY, B.second, B.second] at hp
    change E (B.pair x y) = B.pair x y
    change E ((pairWith (swapLegs B) x) ((‖Y y₀‖⁻¹ : ℂ) • Y y₀)) =
      (pairWith (swapLegs B) x) ((‖Y y₀‖⁻¹ : ℂ) • Y y₀)
    rw [map_smul, map_smul, ← hY]
    change (‖Y y₀‖⁻¹ : ℂ) • B.right.pull Y (B.pair x (Y y₀)) =
      (‖Y y₀‖⁻¹ : ℂ) • B.pair x (Y y₀)
    rw [B.second]
    exact congrArg ((‖Y y₀‖⁻¹ : ℂ) • ·) hp
  let L := I.toContinuousLinearMap.adjoint.comp K.toContinuousLinearMap
  have hL (x : (D.H S).E) : I (L x) = K x := hfix x
  let V : Iso (D.H S) (Register (CutString S)) :=
    ⟨L.toLinearMap, fun x => by
      change ‖L x‖ = ‖x‖
      rw [← I.norm_map, hL, K.norm_map]⟩
  have hV (x : (D.H S).E) : I (V x) = K x := hL x
  have hx : x₀ ≠ 0 := by
    intro he
    apply hxy
    rw [he, show B.pair 0 y₀ = 0 from map_zero (pairWith B y₀), map_zero]
  have hv : V x₀ ≠ 0 := by
    intro he
    exact hx (V.injective (he.trans V.map_zero.symm))
  have hinter (T : Op (Register (CutString S))) (F : Op (D.H S))
      (ht : A.left.pull T = B.left.pull F) (x : (D.H S).E) :
      V (F x) = T (V x) := by
    apply I.injective
    rw [hV]
    change B.pair (F x) y = A.pair (T (V x)) z
    rw [← B.first, ← A.first, ← ht]
    exact congrArg (A.left.pull T) (hV x).symm
  have hVsurj : Function.Surjective V := by
    intro v
    let T : Op (Register (CutString S)) :=
      (⟪V x₀, V x₀⟫_ℂ)⁻¹ • outer v (V x₀)
    obtain ⟨F, hF⟩ : A.left.pull T ∈ Set.range B.left.pull := by
      rw [← hleft]
      exact ⟨T, rfl⟩
    refine ⟨F x₀, (hinter T F hF.symm x₀).trans ?_⟩
    change (⟪V x₀, V x₀⟫_ℂ)⁻¹ • (⟪V x₀, V x₀⟫_ℂ • v) = v
    rw [smul_smul, inv_mul_cancel₀ (fun h => hv ((inner_self_eq_zero (𝕜 := ℂ)).mp h)), one_smul]
  let U : Unitary (D.H S) (Register (CutString S)) := LinearIsometryEquiv.ofSurjective V hVsurj
  refine ⟨U.symm, fun T => ?_⟩
  obtain ⟨F, hF⟩ : A.left.pull T ∈ Set.range B.left.pull := by
    rw [← hleft]
    exact ⟨T, rfl⟩
  have hTF : isometry U.toLinearIsometry T = F := by
    apply operatorDiag
    intro x
    change ⟪x, sandwich U.toLinearIsometry.toContinuousLinearMap T x⟫_ℂ = ⟪x, F x⟫_ℂ
    rw [sandwichEntry]
    change ⟪V x, T (V x)⟫_ℂ = _
    rw [← hinter T F hF.symm x, V.inner_map_map]
  change B.left.pull (isometry U.toLinearIsometry T) = A.left.pull T
  rw [hTF, hF]

/-- The canonical digit action on the specified marginal spaces. -/
def marginalCutRead (P : Tape) (D : Marginals P) : CutRead P D where
  layout S := (digitLayout_exists P D S).choose
  action S T u v := by
    rw [(digitLayout_exists P D S).choose_spec T, read_entry]
    rfl

end QG.Scalar.Records
