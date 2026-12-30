import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import QG.Scalar.Measurements.Stations.Rays.StationPolarDifference

/-! Finite nearly complex real planes obtained from the two projections of a band and the two
endpoint eigenspaces. -/

noncomputable section

open scoped ClosedSubmodule InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- At either endpoint of the projection difference, one projection fixes the vector and the
other vanishes. -/
theorem stationPolarEndpoint {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ClosedSubmodule ℝ E) (S : E →L[ℂ] E)
    (hs : ∀ x, S x = K.toSubmodule.starProjection x - K.symplComp.toSubmodule.starProjection x) :
    let P := K.toSubmodule.starProjection
    let Q := K.symplComp.toSubmodule.starProjection
    ∀ y, (S y = y → P y = y ∧ Q y = 0) ∧ (S y = -y → P y = 0 ∧ Q y = y) := by
  intro P Q y
  let R : E →L[ℝ] E := P + Q - 1
  obtain ⟨T, hT, -, -, -, -, -, -, hRR, hR⟩ := stationPolarDifference K
  have hTS : T = S := ContinuousLinearMap.ext fun x => (hT x).trans (hs x).symm
  subst T
  change ∀ x, R (R x) = x - S (S x) at hRR
  change ∀ x z, ⟪R x, z⟫_ℝ = ⟪x, R z⟫_ℝ at hR
  have hSum (h : S (S y) = y) : P y + Q y = y := by
    have hZero : R y = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← hR (R y) y, hRR, h, sub_self, inner_zero_left]
    exact sub_eq_zero.mp hZero
  have hDiff : P y - Q y = S y := (hs y).symm
  have hCancel (w : E) (hw : w + w = 0) : w = 0 := by
    have hTwo : (2 : ℝ) • w = 0 := by simpa only [two_smul] using hw
    exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)
  constructor
  · intro hy
    have hAdd := hSum (by rw [hy, hy])
    have hQ : Q y = 0 := hCancel _ (calc
      _ = (P y + Q y) - (P y - Q y) := by abel
      _ = 0 := by rw [hAdd, hDiff, hy, sub_self])
    exact ⟨by simpa only [hQ, add_zero] using hAdd, hQ⟩
  · intro hy
    have hAdd := hSum (by rw [hy, map_neg, hy, neg_neg])
    have hP : P y = 0 := hCancel _ (calc
      _ = (P y + Q y) + (P y - Q y) := by abel
      _ = 0 := by rw [hAdd, hDiff, hy, add_neg_cancel])
    exact ⟨hP, by simpa only [hP, zero_add] using hAdd⟩

/-- The two finite real projection ranges, enlarged by the endpoint planes, have a sum which
is nearly closed under multiplication by `I`. -/
theorem stationPolarPlane {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : ClosedSubmodule ℝ E) (S : E →L[ℂ] E) (hS : IsSelfAdjoint S)
    (hs : ∀ x, S x = K.toSubmodule.starProjection x - K.symplComp.toSubmodule.starProjection x)
    (U A B : Submodule ℂ E) [Module.Finite ℂ U] [Module.Finite ℂ A] [Module.Finite ℂ B]
    (hA : ∀ x ∈ A, S x = x) (hB : ∀ x ∈ B, S x = -x)
    {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 0 < m)
    (hOrth : ∀ x ∈ U, ∀ y, S y = y ∨ S y = -y → ⟪x, y⟫_ℝ = 0)
    (hBand : ∀ u ∈ U, ∀ v ∈ U, c * ‖u + v‖ ≤
      2 * ‖K.toSubmodule.starProjection u + K.symplComp.toSubmodule.starProjection v‖)
    (hInv : ∀ x ∈ U, ∃ y ∈ U, ‖x - S y‖ ≤ (1 / (c * m)) * ‖x‖) :
    ∃ L G : Submodule ℝ E, Module.Finite ℝ L ∧ Module.Finite ℝ G ∧
      L ≤ K.toSubmodule ∧ G ≤ K.symplComp.toSubmodule ∧
      Module.finrank ℝ ↥(L ⊔ G) ≤ 4 * Module.finrank ℂ U +
        2 * (Module.finrank ℂ A + Module.finrank ℂ B) ∧
      (∀ u ∈ U, ∀ v ∈ U, ∀ a ∈ A, ∀ b ∈ B,
        K.toSubmodule.starProjection u + K.symplComp.toSubmodule.starProjection v + a + b ∈
          L ⊔ G) ∧
      ∀ x ∈ L ⊔ G, ∃ y ∈ L ⊔ G, ‖Complex.I • x - y‖ ≤ (2 / (c ^ 2 * m)) * ‖x‖ := by
  let P := K.toSubmodule.starProjection
  let Q := K.symplComp.toSubmodule.starProjection
  let Ureal := U.restrictScalars ℝ
  let Areal := A.restrictScalars ℝ
  let Breal := B.restrictScalars ℝ
  let PU := Ureal.map (P : E →ₗ[ℝ] E)
  let QU := Ureal.map (Q : E →ₗ[ℝ] E)
  let L := PU ⊔ Areal
  let G := QU ⊔ Breal
  have : Module.Finite ℝ Ureal := FiniteDimensional.complexToReal U
  have : Module.Finite ℝ Areal := FiniteDimensional.complexToReal A
  have : Module.Finite ℝ Breal := FiniteDimensional.complexToReal B
  have : Module.Finite ℝ PU := Module.Finite.map Ureal (P : E →ₗ[ℝ] E)
  have : Module.Finite ℝ QU := Module.Finite.map Ureal (Q : E →ₗ[ℝ] E)
  have hLFinite : Module.Finite ℝ L := Submodule.finiteDimensional_sup PU Areal
  have hGFinite : Module.Finite ℝ G := Submodule.finiteDimensional_sup QU Breal
  have hEndA (x : E) (hx : x ∈ A) : P x = x ∧ Q x = 0 :=
    ((stationPolarEndpoint K S hs) x).1 (hA x hx)
  have hEndB (x : E) (hx : x ∈ B) : P x = 0 ∧ Q x = x :=
    ((stationPolarEndpoint K S hs) x).2 (hB x hx)
  have hL : L ≤ K.toSubmodule := sup_le
    (fun _ ⟨u, _, hu⟩ => hu ▸ K.toSubmodule.starProjection_apply_mem u)
    (fun a ha => (hEndA a ha).1 ▸ K.toSubmodule.starProjection_apply_mem a)
  have hG : G ≤ K.symplComp.toSubmodule := sup_le
    (fun _ ⟨v, _, hv⟩ => hv ▸ K.symplComp.toSubmodule.starProjection_apply_mem v)
    (fun b hb => (hEndB b hb).2 ▸ K.symplComp.toSubmodule.starProjection_apply_mem b)
  have hRank : Module.finrank ℝ ↥(L ⊔ G) ≤ 4 * Module.finrank ℂ U +
      2 * (Module.finrank ℂ A + Module.finrank ℂ B) := calc
    _ ≤ Module.finrank ℝ L + Module.finrank ℝ G :=
      Submodule.finrank_add_le_finrank_add_finrank L G
    _ ≤ (Module.finrank ℝ Ureal + Module.finrank ℝ Areal) +
        (Module.finrank ℝ Ureal + Module.finrank ℝ Breal) :=
      Nat.add_le_add
        ((Submodule.finrank_add_le_finrank_add_finrank PU Areal).trans
          (Nat.add_le_add_right (Submodule.finrank_map_le (P : E →ₗ[ℝ] E) Ureal) _))
        ((Submodule.finrank_add_le_finrank_add_finrank QU Breal).trans
          (Nat.add_le_add_right (Submodule.finrank_map_le (Q : E →ₗ[ℝ] E) Ureal) _))
    _ = _ := by
      rw [show Module.finrank ℝ Ureal = _ from finrank_real_of_complex U,
        show Module.finrank ℝ Areal = _ from finrank_real_of_complex A,
        show Module.finrank ℝ Breal = _ from finrank_real_of_complex B]
      omega
  have hContain (u : E) (hu : u ∈ U) (v : E) (hv : v ∈ U)
      (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ B) : P u + Q v + a + b ∈ L ⊔ G := by
    have hPu : P u ∈ L := Submodule.mem_sup_left (show P u ∈ PU from ⟨u, hu, rfl⟩)
    have hQv : Q v ∈ G := Submodule.mem_sup_left (show Q v ∈ QU from ⟨v, hv, rfl⟩)
    have haL : a ∈ L := Submodule.mem_sup_right (show a ∈ Areal from ha)
    have hbG : b ∈ G := Submodule.mem_sup_right (show b ∈ Breal from hb)
    exact (L ⊔ G).add_mem ((L ⊔ G).add_mem (Submodule.add_mem_sup hPu hQv)
      (Submodule.mem_sup_left haL)) (Submodule.mem_sup_right hbG)
  refine ⟨L, G, hLFinite, hGFinite, hL, hG, hRank, hContain, ?_⟩
  intro x hx
  obtain ⟨l, hl, g, hg, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨p, hp, a, ha, rfl⟩ := Submodule.mem_sup.mp hl
  obtain ⟨q, hq, b, hb, rfl⟩ := Submodule.mem_sup.mp hg
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, rfl⟩ := hq
  change u ∈ U at hu
  change v ∈ U at hv
  change a ∈ A at ha
  change b ∈ B at hb
  change ∃ y ∈ L ⊔ G, ‖Complex.I • ((P u + a) + (Q v + b)) - y‖ ≤
    (2 / (c ^ 2 * m)) * ‖(P u + a) + (Q v + b)‖
  have hQSym (x z : E) : ⟪Q x, z⟫_ℝ = ⟪x, Q z⟫_ℝ :=
    K.symplComp.toSubmodule.inner_starProjection_left_eq_right x z
  have hPSym (x z : E) : ⟪P x, z⟫_ℝ = ⟪x, P z⟫_ℝ := by
    have hSum (w : E) : S w + Q w = P w :=
      (congrArg (· + Q w) (hs w)).trans (sub_add_cancel _ _)
    have hSSym : ⟪S x, z⟫_ℝ = ⟪x, S z⟫_ℝ :=
      congrArg Complex.re (hS.isSymmetric.apply_clm x z)
    rw [← hSum x, ← hSum z, inner_add_left, inner_add_right, hSSym, hQSym]
  have hPartsOrth : ⟪P u + Q v, a + b⟫_ℝ = 0 := by
    simp only [inner_add_left, inner_add_right, hPSym, hQSym, (hEndA a ha).1,
      (hEndA a ha).2, (hEndB b hb).1, (hEndB b hb).2, inner_zero_right,
      hOrth u hu a (Or.inl (hA a ha)), hOrth v hv b (Or.inr (hB b hb)), add_zero]
  have hPart : ‖P u + Q v‖ ≤ ‖(P u + a) + (Q v + b)‖ := by
    have hReorder : (P u + a) + (Q v + b) = (P u + Q v) + (a + b) := by abel
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hReorder, norm_add_sq_real (P u + Q v) (a + b), hPartsOrth, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg ‖a + b‖)
  obtain ⟨k, hk, hkBound⟩ := hInv (u + v) (U.add_mem hu hv)
  let uk := -(Complex.I • v) + Complex.I • k
  let vk := -(Complex.I • u) - Complex.I • k
  let y := P uk + Q vk + Complex.I • a + Complex.I • b
  have huk : uk ∈ U := U.add_mem (U.neg_mem (U.smul_mem _ hv)) (U.smul_mem _ hk)
  have hvk : vk ∈ U := U.sub_mem (U.neg_mem (U.smul_mem _ hu)) (U.smul_mem _ hk)
  refine ⟨y, hContain uk huk vk hvk _ (A.smul_mem _ ha) _ (B.smul_mem _ hb), ?_⟩
  obtain ⟨-, -, -, -, hPI, hQI, -, -, -, -⟩ := stationPolarDifference K
  change ∀ w, P (Complex.I • w) = Complex.I • (w - Q w) at hPI
  change ∀ w, Q (Complex.I • w) = Complex.I • (w - P w) at hQI
  have hDiff : P (Complex.I • k) - Q (Complex.I • k) = Complex.I • S k := by
    have hsk : S (Complex.I • k) = P (Complex.I • k) - Q (Complex.I • k) := hs _
    rw [← hsk, map_smul]
  have hError : Complex.I • ((P u + a) + (Q v + b)) - y = Complex.I • (u + v - S k) := calc
    _ = Complex.I • ((P u + a) + (Q v + b)) -
        (-P (Complex.I • v) - Q (Complex.I • u) +
          (P (Complex.I • k) - Q (Complex.I • k)) + Complex.I • a + Complex.I • b) := by
      simp only [y, uk, vk, map_add, map_sub, map_neg]
      abel
    _ = _ := by
      rw [hDiff, hPI v, hQI u]
      simp only [smul_add, smul_sub]
      abel
  have hmReal : (0 : ℝ) < m := by exact_mod_cast hm
  have hBand' : c * ‖u + v‖ ≤ 2 * ‖P u + Q v‖ := hBand u hu v hv
  rw [hError, norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ (1 / (c * m)) * ‖u + v‖ := hkBound
    _ = (1 / (c ^ 2 * m)) * (c * ‖u + v‖) := by
      field_simp [hc.ne', hmReal.ne']
    _ ≤ (1 / (c ^ 2 * m)) * (2 * ‖P u + Q v‖) :=
      mul_le_mul_of_nonneg_left hBand' (by positivity)
    _ = (2 / (c ^ 2 * m)) * ‖P u + Q v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPart (by positivity)

end QG.Scalar.Measurements.Stations
