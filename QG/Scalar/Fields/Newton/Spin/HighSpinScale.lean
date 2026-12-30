import QG.Scalar.Fields.Newton.Spin.HighSpinSlice
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

/-! The same physical spin row acts with a half-degree price on the
free cap and on the joint cap after the comoving dilation. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (bandScale)
open private spin_series_bound from QG.Scalar.Fields.Newton.Spin.NewtonSpinSeries
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)

set_option quotPrecheck false in
local notation "E" => (S.fock c.hbar).energy
local notation "J" => S.jointEnergy c.hbar 1
local notation "V" => trialPhysicalAnnulus c j 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

private theorem high_spin_series_cap {l k : ℕ} {t : ℝ} (ht : 0 < t)
    (B : NewtonSpin k →L[ℂ] NewtonSpin l)
    {R : ℝ} (hR : ∀ x ∈ V, ‖x‖ ≤ R) {b : ℝ} (hb : 0 ≤ b)
    (v : movingEnergyCore (S.jointEnergy t 1)) (hv : (E).P (Iic b) v.val = v.val) :
    let z := newtonSpinSeries S c.hbar ht hV B v
    let A := b/c.mass/(Real.exp (-(j:ℝ)^4)/2) + l
    (E).P (Iic (b+k+l*(c.hbar*R))) z = z ∧
      ‖z‖ ≤ ‖B‖ * Real.sqrt (A^(l+k)) * ‖v.val‖ := by
  intro z A
  constructor
  · have col := newtonSpinSeries_hasSum S c.hbar ht hV B v
    exact (col.mapL ((E).P (Iic (b+k+l*(c.hbar*R))))).unique
      (col.congr_fun fun w => high_spin_block_cap S c hV B hR w.1 w.2 hv)
  · exact (spin_series_bound S c.hbar hV B (x := v.val) (y := v.val)
      (C := ‖B‖ * Real.sqrt (A^(l+k))) (by positivity)
      (fun s d => high_spin_block_norm S c j B s d hb hv)).2

private theorem high_free_cap_dilation {u : ℝ} (hu : 0 < u) (b : ℝ) (v : H.E) :
    (E).P (Iic (b/u)) (S.scaling u v) = S.scaling u ((E).P (Iic b) v) := by
  have z := moving_free_energy_gate_dilation c S hu
    (indBB (measurableSet_Iic (a := b/u))) v
  have hs : (fun t : ℝ => ind (Iic (b/u)) (t/u)) = ind (Iic b) := by
    funext t
    simp only [ind, indicator, mem_Iic, div_le_div_iff_of_pos_right hu, Pi.one_apply]
  dsimp only at z
  rw [hs, boundedInd E measurableSet_Iic, boundedInd E measurableSet_Iic] at z
  exact z

theorem high_cap_mono {G : Spectrum H} {b d : ℝ} (hd : b ≤ d) {v : H.E}
    (hv : G.P (Iic b) v = v) : G.P (Iic d) v = v := by
  have h := outer_projection_of_subset G measurableSet_Iic measurableSet_Iic
    (Iic_subset_Iic.mpr hd) v
  rwa [hv] at h

/-- The bound is uniform over both scale ratios on a near dyad.
The incoming state can have arbitrarily many soft spectators. -/
theorem high_spin_scaled_cap (l k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ d ≥ (1:ℝ), ∃ K ≥ (0:ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ M → 1 ≤ u*M →
      ∀ B : NewtonSpin k →L[ℂ] NewtonSpin l,
      ∀ G : Spectrum H, G = J ∨ G = E →
      ∀ b : ℝ, 0 ≤ b → ∀ v : movingEnergyCore J, G.P (Iic b) v.val = v.val →
        let z := newtonSpinScaled S hu c.quantum hV B v
        G.P (Iic (b+d)) z = z ∧ ‖z‖ ≤ K*‖B‖*Real.sqrt ((1+b)^(l+k))*‖v.val‖ := by
  let R := (2 * bandScale j ^ 16)*c.mass/c.hbar
  let α := M/c.mass/(Real.exp (-(j:ℝ)^4)/2)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hM₀ := zero_lt_one.trans_le hM
  have hR : 0 ≤ R := by unfold R; positivity [c.quantum]
  have hα : 0 ≤ α := by unfold α; positivity
  have radius (x : Space3) (hx : x ∈ V) : ‖x‖ ≤ R := by
    apply (le_div_iff₀ c.quantum).mpr
    rw [mul_comm ‖x‖]
    exact (div_le_iff₀ hm).mp (by
      simpa only [div_one, legEnergy] using (trialPhysicalAnnulus_legEnergy c j zero_lt_one hx).2)
  let d := 1 + M*k + l*(1+M*c.hbar*R)
  let K := max ((1+(l:ℝ))^l) (Real.sqrt ((α+l)^(l+k)))
  have hd : 1 ≤ d := by
    unfold d
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity [c.quantum]))
  refine ⟨d,hd,K,(Real.sqrt_nonneg _).trans (le_max_right _ _),?_⟩
  intro u hu huM hMu B G hG b hb v hv z
  let U := S.scaling u
  let y := newtonSpinScale S (h := c.hbar) hu v
  let w := newtonSpinSeries S c.hbar (mul_pos hu c.quantum) hV B y
  have hVal : y.val = U v.val := rfl
  have hz : U z = w := U.apply_symm_apply _
  have hNz : ‖z‖ = ‖w‖ := (U.norm_map z).symm.trans (congrArg norm hz)
  have hNy : ‖y.val‖ = ‖v.val‖ := U.norm_map _
  have hPrice : 1+u*c.hbar*R ≤ 1+M*c.hbar*R := by gcongr; exact c.quantum.le
  rcases hG with rfl | rfl
  · have hy : (S.jointEnergy (u*c.hbar) 1).P (Iic b) y.val = y.val :=
      (newton_cubic_joint_cap_dilation S hu b _).trans (congrArg U hv)
    obtain ⟨hJ,hN⟩ := newtonSpinSeries_cap S c.hbar (mul_pos hu c.quantum) hV B radius hb y hy
    constructor
    · apply U.injective
      rw [← newton_cubic_joint_cap_dilation S hu, hz]
      exact high_cap_mono (by
        dsimp only [d]
        linarith only [mul_le_mul_of_nonneg_left hPrice (Nat.cast_nonneg (α := ℝ) l),
          mul_nonneg hM₀.le (Nat.cast_nonneg (α := ℝ) k)]) hJ
    · rw [hNz]
      rw [hNy,mul_comm ‖B‖] at hN
      exact hN.trans (by dsimp only [K]; gcongr; exact le_max_left ..)
  · have hy : (E).P (Iic (b/u)) y.val = y.val :=
      (high_free_cap_dilation S c hu b _).trans (congrArg U hv)
    obtain ⟨hE,hN⟩ := high_spin_series_cap S c j (mul_pos hu c.quantum) B radius
      (div_nonneg hb hu.le) y hy
    constructor
    · apply U.injective
      rw [← high_free_cap_dilation S c hu,hz]
      refine high_cap_mono ?_ hE
      rw [add_div]
      have hd' : ((k:ℝ)+l*(c.hbar*R))*u ≤ d := by
        have h₁ := mul_le_mul_of_nonneg_right huM
          (show (0:ℝ) ≤ k+l*(c.hbar*R) by positivity [c.quantum])
        unfold d
        linarith only [h₁,Nat.cast_nonneg (α := ℝ) l]
      rw [add_assoc]
      exact add_le_add_right ((le_div_iff₀ hu).mpr hd') _
    · have hu' : b/u ≤ b*M := (div_le_iff₀ hu).mpr (by
        rw [mul_assoc,mul_comm M]
        exact le_mul_of_one_le_right hb hMu)
      have hA : b/u/c.mass/(Real.exp (-(j:ℝ)^4)/2) + l ≤ (α+l)*(1+b) := by
        calc
          _ ≤ b*M/c.mass/(Real.exp (-(j:ℝ)^4)/2) + l := by gcongr
          _ = b*α+l := by unfold α; ring
          _ ≤ _ := by linarith only [hα,mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hb]
      have hRoot := Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hA (l+k))
      rw [mul_pow,Real.sqrt_mul (by positivity)] at hRoot
      rw [hNz]
      rw [hNy] at hN
      refine hN.trans ?_
      rw [mul_comm K, mul_assoc ‖B‖ K]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hRoot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
        (norm_nonneg B)) (norm_nonneg v.val)

end QG.Scalar.Fields
