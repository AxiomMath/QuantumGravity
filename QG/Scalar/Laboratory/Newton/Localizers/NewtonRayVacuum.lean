import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup

/-! At the two adjacent square gaps the high-frequency vacuum is
invariant along the physical partial orbits and on their Stone graphs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open private closing_lower_choose_blocks from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A wave criterion for the actual square-gap projection. -/
theorem newton_ray_vacuum_iff (K : ℕ) (v : completedHilbert.E) :
    newtonLocalVacuum K v = v ↔
      ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
        ∀ i, ‖k i‖ ≤ 6/(2:ℝ)^(K*K) := by
  let A := {p : Space3 | ‖p‖ ∈ Ioi (6/(2:ℝ)^(K*K))}
  let N := relativeEntry_countBandNumber A (measurableSet_Ioi.preimage continuous_norm.measurable)
  have hWave (n : ℕ) := N.spectral_event completedSectors (Iio 1) measurableSet_Iio n v
  constructor
  · intro hv n
    filter_upwards [hWave n] with k hk hne i
    have h : N.value n k ∈ Iio (1:ℝ) := by
      by_contra hout
      rw [show (N.spectral completedSectors).P (Iio 1) v = v from hv, ite_eq_right hout] at hk
      exact hne hk
    refine le_of_not_gt fun hi => (show N.value n k < 1 from h).not_ge ?_
    have hSum := Finset.single_le_sum (f := fun j : Fin n => if k j ∈ A then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
    rwa [ite_eq_left (show k i ∈ A from hi)] at hSum
  · intro h
    apply completedSectors.ext
    intro n
    filter_upwards [hWave n,h n] with k hk hw
    refine hk.trans ?_
    by_cases hz : completedSectors.wave n v k = 0
    · rw [hz, ite_self]
    have hEmpty : N.value n k = 0 := by
      change (∑ j : Fin n, if k j ∈ A then (1:ℝ) else 0) = 0
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (show k j ∉ A from not_lt.mpr (hw hz j))
    exact ite_eq_left (show N.value n k < 1 from hEmpty.trans_lt zero_lt_one)

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}

/-- Differentiating at zero transfers the vacuum identity from the
rotation to its generator on every finite count. -/
theorem newton_ray_vacuum_row (rotation : NewtonLocalRotation Z D)
    (i : Bool) {K : ℕ} (hK : K % 2 = (if i then 1 else 0))
    {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v)
    (hFix : newtonLocalVacuum K v = v) :
    newtonLocalVacuum K ((D i).row n v) = (D i).row n v := by
  let P := newtonLocalVacuum K
  let G := D i
  have hGraph := (G.step n v hv).1
  have hCurve := (G.stone.2 _ _).mpr hGraph
  have hDeriv : HasDerivAt (fun t : ℝ => P (G.flow t v))
      (P (Complex.I • G.row n v)) 0 :=
    (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hCurve
  have hEq : (fun t : ℝ => P (G.flow t v)) = fun t => G.flow t v := by
    funext t
    exact (rotation.2.1 i K hK t v).trans (congrArg (G.flow t) hFix)
  rw [hEq,map_smul] at hDeriv
  exact graphUnique ((G.stone.2 v _).mp hDeriv) hGraph

private theorem ray_blocks (c : Constants) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∃ K₀ K₁ : ℕ, K₀ % 2 = 0 ∧ K₁ % 2 = 1 ∧
      L^(-(3/4):ℝ) ≤ c.length * (6/(2:ℝ)^(K₀*K₀)) ∧
      6/(2:ℝ)^(K₀*K₀) ≤ 6/(2:ℝ)^(K₁*K₁) ∧
      L^(183/256:ℝ) ≤ (2:ℝ)^(K₁*K₁) ∧
      ∀ d : ℝ, 0 < d → d ≤ B*L →
        c.length * (6/(2:ℝ)^(K₁*K₁)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have choose := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).eventually
    (closing_lower_choose_blocks (by norm_num : (0:ℝ) < 1/64) (by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℝ), choose,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/256)).eventually_ge_atTop (1/(c.length*6)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 55/256)).eventually_ge_atTop
      (c.length*6*Real.sqrt (8*B/c.mass))] with L hL blocks small large
  obtain ⟨K₀,K₁,h₀,h₁,hNest,hLo,hHi⟩ := blocks
  rw [← Real.rpow_mul hL.le, show (3/4:ℝ)*(1-3*(1/64)) = 183/256 by norm_num] at hLo
  rw [← Real.rpow_mul hL.le, show (3/4:ℝ)*(1-1/64) = 189/256 by norm_num] at hHi
  refine ⟨K₀,K₁,h₀,h₁,?_,div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hNest hNest)),hLo,?_⟩
  · rw [Real.rpow_neg hL.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (L^(3/4:ℝ))⁻¹ * L^(189/256:ℝ) := mul_le_mul_of_nonneg_left hHi (by positivity)
      _ = (L^(3/256:ℝ))⁻¹ := by
        rw [← Real.rpow_neg hL.le, ← Real.rpow_add hL, ← Real.rpow_neg hL.le]
        norm_num
      _ ≤ c.length*6 := by
        rw [one_div] at small
        exact (inv_anti₀ (by positivity) small).trans_eq (inv_inv _)
  · intro d hd hdB
    have hS : Real.sqrt (8*d/c.mass) ≤ Real.sqrt (8*B/c.mass) * L^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [div_mul_eq_mul_div, mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdB (by norm_num)) hm.le
    rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ c.length*6*(Real.sqrt (8*B/c.mass)*L^(1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ L^(55/256:ℝ)*L^(1/2:ℝ) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right large (by positivity)
      _ = L^(183/256:ℝ) := by rw [← Real.rpow_add hL]; norm_num
      _ ≤ _ := hLo

/-- The same two square gaps work for all partial times, including
the first output at the entrance of the second colour. -/
theorem newton_ray_vacuum_pair (rotation : NewtonLocalRotation Z D) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, 0 < d → d ≤ B*L →
      ∀ {u z : completedHilbert.E}, ‖u-z‖ ≤ (L^8)⁻¹ →
      (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n z k ≠ 0 →
        ∀ j, frequency c (k j) < L^(-(3/4):ℝ)) →
      ∀ (i : Bool) (t : ℝ),
        let x := if i then (D false).flow (-1/c.hbar) u else u
        ∃ K : ℕ, K % 2 = (if i then 1 else 0) ∧
          c.length * (6/(2:ℝ)^(K*K)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ ∧
          L^(183/256:ℝ) ≤ (2:ℝ)^(K*K) ∧
          ∃ w, ‖(D i).flow t x - w‖ ≤ (L^8)⁻¹ ∧ newtonLocalVacuum K w = w := by
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  filter_upwards [ray_blocks c hB] with L blocks
  intro d hd hB' u z hz hSoft i t x
  obtain ⟨K₀,K₁,h₀,h₁,entry,order,lower,cap⟩ := blocks
  have hStart : newtonLocalVacuum K₀ z = z := by
    apply (newton_ray_vacuum_iff _ _).mpr
    intro n
    filter_upwards [hSoft n] with k hk hne j
    exact (mul_le_mul_iff_right₀ hc).mp ((hk hne j).le.trans entry)
  let K := if i then K₁ else K₀
  let U := (D false).flow (-1/c.hbar)
  let y := if i then U z else z
  have hK : K % 2 = (if i then 1 else 0) := by cases i <;> first | exact h₀ | exact h₁
  have hFix : newtonLocalVacuum K y = y := by
    cases i
    · exact hStart
    · have hFirst : newtonLocalVacuum K₀ (U z) = U z :=
        (rotation.2.1 false K₀ h₀ _ _).trans (congrArg U hStart)
      apply (newton_ray_vacuum_iff K₁ (U z)).mpr
      intro n
      filter_upwards [(newton_ray_vacuum_iff _ _).mp hFirst n] with k hk hne j
      exact (hk hne j).trans order
  have hGap : 6/(2:ℝ)^(K*K) ≤ 6/(2:ℝ)^(K₁*K₁) := by
    cases i
    · exact order
    · exact le_rfl
  have hRadius : L^(183/256:ℝ) ≤ (2:ℝ)^(K*K) := by
    apply lower.trans
    exact (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ) < 6) (by positivity)
      (by positivity)).mp hGap
  refine ⟨K,hK,(mul_le_mul_of_nonneg_left hGap hc.le).trans (cap d hd hB'),hRadius,
    (D i).flow t y,
    ?_,(rotation.2.1 i K hK t y).trans (congrArg ((D i).flow t) hFix)⟩
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  cases i
  · exact hz
  · change ‖U u - U z‖ ≤ _
    rwa [← map_sub, LinearIsometryEquiv.norm_map]

end QG.Scalar.Laboratory
