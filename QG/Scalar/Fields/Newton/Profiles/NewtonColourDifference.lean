import QG.Scalar.Fields.Newton.Profiles.NewtonColourVisible
import QG.Scalar.Integration.LocalTests.RegisteredColourInterior
import QG.Scalar.Integration.LocalTests.RegisteredColourSeries
import QG.Scalar.Integration.LocalTests.RegisteredMiddleCut
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! The exponential commutator of the literal guarded colour difference. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_wave middle_project middle_count middle_energy)
open Scattering.RadialRegistration (base)
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- The middle guard preserves the exponential commutator estimate for the
raw row minus the visible sum, with one copy of the bound for each row. -/
theorem newton_colour_difference (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (T : ℕ → Op completedHilbert) (A K : ℕ → ℕ → Op completedHilbert)
    (j : ℕ) (hj : first ≤ j) {C : ℝ} (hT : Difference c visible first stage T C)
    (D : ℝ) (hD : c.mass * (16 * r j) ≤ D) {κ : ℝ} (hκ : 0 ≤ κ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G : Op completedHilbert := E.bounded (closingColourExpSymbol D 1)
    let M := middle c visible stage j
    let Z := difference c visible stage T j
    (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      Z v = M (A n j (M v) -
        ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0)) →
    (∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
      boundedEnergy (base c) D x → boundedEnergy (base c) D y →
      ‖⟪x, G (A n j y) - A n j (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖) →
    (∀ i, visible ≤ i → c.mass * (r j / 16) ≤ c.mass * (10^5 * r i) →
      ∀ n (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
        boundedEnergy (base c) D x → boundedEnergy (base c) D y →
        ‖⟪x, G (K n i y) - K n i (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖) →
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖G (Z v) - Z (G v)‖ ≤ 2 * κ * ‖G v‖ := by
  intro E G M Z hRead hA hK n v hv
  let lo := c.mass * (r j / 16)
  let hi := c.mass * (16 * r j)
  let I := commonIndices c visible hi
  let V (m : ℕ) := visibleSum c visible stage K I m
  have hProject := middle_project c visible stage j
  have hM : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hContract (u : completedHilbert.E) : ‖M u‖ ≤ ‖u‖ := by
    apply (M.le_opNorm u).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hM.norm_le _) (norm_nonneg u)
  have hBand (u : completedHilbert.E) : E.P (Icc lo hi) (M u) = M u := by
    let B := band c j
    have hB : MeasurableSet B := measurableSet_Icc
    have hRight : M * E.P B = M := by
      let S := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
      change (S * E.P B) * E.P B = S * E.P B
      rw [mul_assoc, ← E.inter _ _ hB hB, inter_self]
    have hLeft : E.P B * M = M := by
      simpa only [star_mul, (E.symm B hB).star_eq, hM.isSelfAdjoint.star_eq]
        using congrArg star hRight
    exact congrArg (fun L : Op completedHilbert => L u) hLeft
  have hWave (m : ℕ) (u : completedHilbert.E) :
      ∀ᵐ k ∂volume, completedSectors.wave m (G u) k =
        closingColourExpSymbol D 1 (freeTotal c.hbar k).1 • completedSectors.wave m u k :=
    fock_energy_bounded_wave (base c).F (closingColourExpSymbol_borel D zero_le_one) m u
  have hComm (u : completedHilbert.E) : M (G u) = G (M u) := by
    apply completedSectors.ext
    intro m
    filter_upwards [middle_wave c visible stage j m (G u), middle_wave c visible stage j m u,
      hWave m (M u), hWave m u] with k hMG hM' hGM hG
    rw [hMG, hGM, hM', hG]
    split <;> simp
  have hGCount {m : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) m u) :
      finiteCount (base c) m (G u) := by
    refine (finiteCount_iff (x := base c) m (G u)).mpr fun k hk => ?_
    filter_upwards [hWave k u, (finiteCount_iff (x := base c) m u).mp hu k hk] with p hG hZero
    change completedSectors.wave k u p = (0 : Spins k → ℂ) at hZero
    change completedSectors.wave k (G u) p = (0 : Spins k → ℂ)
    rw [hG, hZero, smul_zero]
  have hReadFinite (m : ℕ) (u : completedHilbert.E) (hu : finiteCount (base c) m u) :
      Z u = M (A m j (M u) - V m (M u)) := by
    have hUnit : E.P univ (M u) = M u := by rw [E.unit, one_apply_eq_self]
    have hSum := (common_hasSum visible stage K m MeasurableSet.univ
      (middle_energy c visible stage j u)).tsum_eq
    change (∑' i, if visible ≤ i then commonTerm c visible stage K m i (E.P univ (M u)) else 0) =
      ∑ i ∈ I, commonTerm c visible stage K m i (E.P univ (M u)) at hSum
    rw [hUnit] at hSum
    rw [hRead m u hu, hSum]
    simp only [V, visibleSum, sum_apply, mul_apply_eq_comp, commonTerm]
  have hEnergyBand {u : completedHilbert.E} (hu : E.P (Icc lo hi) u = u) :
      boundedEnergy (base c) D u := by
    apply boundedEnergy_mono hD
    change E.P (Iic hi) u = u
    calc
      _ = (E.P (Iic hi) * E.P (Icc lo hi)) u := congrArg (E.P (Iic hi)) hu.symm
      _ = u := by
        rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc,
          inter_eq_right.mpr (fun _ h => h.2), hu]
  have hTest (m : ℕ) (x u : completedHilbert.E)
      (hx : finiteCount (base c) m x) (hu : finiteCount (base c) m u) :
      ‖⟪x, G (Z u) - Z (G u)⟫_ℂ‖ ≤ 2 * κ * ‖x‖ * ‖G u‖ := by
    have hxM := middle_count c visible stage j hx
    have huM := middle_count c visible stage j hu
    have hEnergy (w : completedHilbert.E) : boundedEnergy (base c) D (M w) :=
      boundedEnergy_mono hD (middle_energy c visible stage j w)
    let a := G (A m j (M u)) - A m j (G (M u))
    let b := G (V m (M u)) - V m (G (M u))
    have hRaw : ‖⟪M x, a⟫_ℂ‖ ≤ κ * ‖M x‖ * ‖G (M u)‖ :=
      hA m (M x) (M u) hxM huM (hEnergy x) (hEnergy u)
    have hVisible : ‖⟪M x, b⟫_ℂ‖ ≤ κ * ‖M x‖ * ‖G (M u)‖ :=
      newton_colour_visible c visible stage K I m lo hi D hκ
        (fun i hiI hActive p q hp hq hpB hqB =>
          hK i (Finset.mem_Ico.mp hiI).1 hActive m p q hp hq (hEnergyBand hpB) (hEnergyBand hqB))
        (M x) (M u) hxM huM (hBand x) (hBand u)
    have hExpand : G (Z u) - Z (G u) = M (a - b) := by
      rw [hReadFinite m u hu, hReadFinite m (G u) (hGCount hu), ← hComm, hComm u]
      rw [← map_sub]
      congr 1
      dsimp only [a, b]
      rw [map_sub]
      abel
    rw [hExpand, ← ContinuousLinearMap.adjoint_inner_left, hM.isSelfAdjoint.adjoint_eq,
      inner_sub_right]
    calc
      _ ≤ ‖⟪M x, a⟫_ℂ‖ + ‖⟪M x, b⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ κ * ‖M x‖ * ‖G (M u)‖ + κ * ‖M x‖ * ‖G (M u)‖ := add_le_add hRaw hVisible
      _ = (2 * κ) * (‖M x‖ * ‖G (M u)‖) := by ring
      _ ≤ (2 * κ) * (‖x‖ * ‖G u‖) := by
        rw [← hComm u]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hContract x) (hContract (G u)) (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (by norm_num) hκ)
      _ = _ := (mul_assoc _ _ _).symm
  let z := G (Z v) - Z (G v)
  have hzCount : finiteCount (base c) (n + 1) z := by
    let N : Op completedHilbert := (base c).F.number.P (Iic ((n + 1 : ℕ) : ℝ))
    have h₁ : N (G (Z v)) = G (Z v) := hGCount (hT.step j hj n v hv).1
    have h₂ : N (Z (G v)) = Z (G v) := (hT.step j hj n (G v) (hGCount hv)).1
    change N (G (Z v) - Z (G v)) = _
    rw [map_sub N, h₁, h₂]
  change ‖z‖ ≤ _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · have hPair := hTest (n + 1) z v hzCount (finiteCount_mono (Nat.le_succ n) hv)
    change ‖⟪z, z⟫_ℂ‖ ≤ 2 * κ * ‖z‖ * ‖G v‖ at hPair
    rw [inner_self_eq_norm_sq_to_K] at hPair
    have hSq : ‖z‖ ^ 2 ≤ (2 * κ * ‖G v‖) * ‖z‖ := by
      rw [mul_right_comm _ ‖G v‖ ‖z‖]
      simpa using hPair
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

end QG.Scalar.Fields
