import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalProbe
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasDiagonal
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindowLeak

/-! The prepared coherent diagonal on the actual native column, with the
physical Jacobian and the two outer active-energy windows accounted for. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel BH Boson Recognition QG.Spectral
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.NativeAntiWickCoherent
open QG.Scalar.Geometry.NativePhysicalHeatMiddle

open private regularPairing_diagonal_window from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows

private theorem physical_fit_length_pos (c : Constants) (j : ℕ) : 0 < length c (r j) := by
  have hr : 0 < r j := by unfold r; positivity
  exact mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))

/-- The prepared generator on the physical native column estimates the
supplied local energy symbol with the quartic middle price, the original wide pair
tails, and the narrow active-energy tail. The supplied factorization is
only for the fitted energy spectrum. -/
theorem regularPhysicalEnergyFit_native_diagonal {c : Constants} {x : Realized c}
    {s : Schedule} {J : ℝ} {g : Guard.Cut x s J} (W : Canonical.BH.Windows g) {j : ℕ} (S : Stage s j)
    (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (wide : Plateau) (taper : ℝ → ℝ) (htaper : Measurable taper)
    (A : RegularCutPairAnalysis x.H (Fin S.count)) (lower : ℝ)
    (hSupp : ∀ i k p, ‖k‖ ∉ Icc lower ((s.band j) ^ 2) → S.probe i k p = 0)
    (symbol : Amp → ℝ) (B : MeshSpace S.modes → ℝ) (hB : ContDiff ℝ 4 B)
    (hcomp : HasCompactSupport B)
    {C₄ : ℝ≥0} (hC₄ : ∀ w, ‖iteratedFDeriv ℝ 4 B w‖ ≤ C₄)
    {z : Amp} (hz : Amplitude z)
    (hAgree : ∀ y : Space3, B (label S.modes (DS.translate y z)) =
      symbol (S.project (DS.translate y z))) :
    let L := length c (r j)
    let P := physicalModes S.modes (physical_fit_length_pos c j)
    let b : ℝ≥0 := ⟨(L ^ 3)⁻¹, by have := physical_fit_length_pos c j; positivity⟩
    let Bphys : MeshSpace P → ℝ := fun w => (b : ℝ) * B w
    let hBphys : ContDiff ℝ 4 Bphys := hB.const_smul (b : ℝ)
    let hcphys : HasCompactSupport Bphys := hcomp.mul_left
    let hB₂ : ContDiff ℝ 2 Bphys := hBphys.of_le (by norm_num)
    let probe := fun i => dilate L (S.probe i)
    let M := regularCoherentIntegral F P _ (regularFitLocalSymbol_integrable P
      (by unfold r; positivity : r j ≠ 0) hB₂ hcphys)
    let free := regularCoherentFitFree F c (s.band j) (r j) taper htaper wide j
    let K := regularTransportedEnergyFitSeed F P c s j c.hbar c.quantum
      taper htaper wide Bphys hB₂ hcphys A
    let D := (activeObservable c (s.band j) (r j)).spectral F
    let T := W.energy.window (W.activeEnergy j) j 1
    let cap := wide.edge j - 2 * ((s.band j)^2 / (r j)^2)
    let u := nativeVector (x := x) j z
    let f := (r j : ℂ) • dilate L z
    let value := fun i k => regularCoherentPairValue j (probe i) (probe k) f
    RegularCutPairRealizes F c s j wide probe A →
    (W.fit j).operator = everywhere (T * K * T) →
    ∃ hLp : ∀ i k, MemLp (value i k) 2 volume,
      let p := fun i k => (hLp i k).toLp (value i k)
      let ε := fun i k => (‖A i k‖ + ‖p i k‖) * Real.sqrt ((D.law u).real (Ioi cap))
      let κ := (r j)⁻¹ ^ 4 * (C₄ : ℝ) *
        (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2)
      u ∈ (W.fit j).operator.domain ∧
      |rawMean (W.fit j) u - ((⟪u, free u⟫_ℂ).re +
        ∫ y : Space3, probePower S.probe (DS.translate y z) ^ 2 *
          symbol (S.project (DS.translate y z)))| ≤
          2 * ‖K‖ * Real.sqrt ((D.law u).real (Ioi (W.energy.edge j))) +
          ((∑ i, ∑ k, ‖M‖ * (ε i k * ‖p i k‖ + ‖p i k‖ * ε i k + ε i k * ε i k)) +
            κ * ∫ y : Space3, probePower S.probe (DS.translate y z) ^ 2) := by
  intro L P b Bphys hBphys hcphys hB₂ probe M free K D T cap u f value hA hFit
  have hL : 0 < L := physical_fit_length_pos c j
  obtain ⟨hLp, hMass⟩ := regularPhysicalEnergyFit_pair_mass S hL hz
  refine ⟨hLp, ?_⟩
  intro p ε κ
  have hzphys : Amplitude (dilate L z) := dilate_valid hL hz
  have hp : ∀ i, Amplitude (probe i) := fun i => dilate_valid hL (S.probes i).1.1
  have hs : ∀ i k p, k ∉ regularRemovalAnnulus c s j lower → probe i k p = 0 := by
    intro i k p hk
    have hi : ‖L • k‖ ∉ Icc lower ((s.band j) ^ 2) :=
      fun h => hk ((regularPhysicalEnergyFit_removalAnnulus c s j lower k).mpr h)
    change (dilate L (S.probe i)) k p = 0
    rw [dilate, hSupp i (L • k) p hi, mul_zero]
  have hCphys (w : MeshSpace P) :
      ‖iteratedFDeriv ℝ 4 Bphys w‖ ≤ ((b * C₄ : ℝ≥0) : ℝ) := by
    change MeshSpace S.modes at w
    change ‖iteratedFDeriv ℝ 4 (fun v : MeshSpace S.modes => (b : ℝ) • B v) w‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hB.contDiffAt, norm_smul,
      Real.norm_of_nonneg b.coe_nonneg, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hC₄ w) b.coe_nonneg
  have hColumn : u = (F.fock c.hbar).D f (F.fock c.hbar).o := by
    change x.F.D (r j • dilate L z) x.F.o = _
    rw [hF]
    rfl
  have hWin : T = W.energy.window D j 1 := regularPairing_diagonal_window W F hF j
  have hGraph : Graph (W.fit j).operator u ((T * K * T) u) := by
    rw [hFit, everywhereGraph]
  have hMean : rawMean (W.fit j) u = (⟪u, (T * K * T) u⟫_ℂ).re :=
    (operatorPair hGraph).symm
  have hTail := regularTransportedEnergyFitSeed_window_leak F P c s j c.hbar c.quantum
    W.energy wide taper htaper Bphys hB₂ hcphys A f
  dsimp only at hTail
  rw [← hColumn, ← hWin] at hTail
  have hRead := regularTransportedEnergyFitSeed_native_trace_diagonal F P c s j c.hbar c.quantum
    wide taper htaper probe hp A hA lower hs Bphys hBphys hcphys hCphys hzphys hLp
  dsimp only at hRead
  rw [← hColumn] at hRead
  have hIntegral :
      (∫ y : Space3, regularEnergyProbePower probe (DS.translate y (dilate L z)) ^ 2 *
        Bphys (label P (DS.translate y (dilate L z)))) =
      ∫ y : Space3, probePower S.probe (DS.translate y z) ^ 2 *
        symbol (S.project (DS.translate y z)) := by
    change (∫ y : Space3, regularEnergyProbePower (fun i => dilate L (S.probe i))
      (DS.translate y (dilate L z)) ^ 2 * ((L ^ 3)⁻¹ *
        B (label (physicalModes S.modes (physical_fit_length_pos c j))
          (DS.translate y (dilate L z))))) = _
    rw [regularPhysicalEnergyFit_integral S hL B z]
    simp_rw [hAgree]
  rw [hIntegral] at hRead
  let E (i k : Fin S.count) := ‖M‖ * (ε i k * ‖p i k‖ + ‖p i k‖ * ε i k + ε i k * ε i k)
  let κphys := (r j)⁻¹ ^ 4 * ((b * C₄ : ℝ≥0) : ℝ) *
    (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2)
  change _ ≤ ∑ i, ∑ k, (E i k + κphys * ∫ y : Space3, ‖value i k y‖ ^ 2) at hRead
  have hSplit :
      (∑ i, ∑ k, (E i k + κphys * ∫ y : Space3, ‖value i k y‖ ^ 2)) =
      (∑ i, ∑ k, E i k) + κphys * (∑ i, ∑ k, ∫ y : Space3, ‖value i k y‖ ^ 2) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    simp_rw [← Finset.mul_sum]
  rw [hSplit] at hRead
  change (∑ i, ∑ k, ∫ y : Space3, ‖value i k y‖ ^ 2) =
    L ^ 3 * ∫ y : Space3, probePower S.probe (DS.translate y z) ^ 2 at hMass
  rw [hMass] at hRead
  let N := ∫ y : Space3, probePower S.probe (DS.translate y z) ^ 2
  have hPrice : κphys * (L ^ 3 * N) = κ * N := by
    simp only [κphys, κ, NNReal.coe_mul]
    have hJac : (b : ℝ) * L ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hL.ne')
    linear_combination
      ((r j)⁻¹ ^ 4 * (C₄ : ℝ) *
        (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2) * N) * hJac
  rw [hPrice] at hRead
  refine ⟨hGraph.choose, ?_⟩
  rw [hMean, ← Real.norm_eq_abs]
  refine le_trans ?_ (add_le_add hTail hRead)
  simpa only [dist_eq_norm] using dist_triangle
    (⟪u, (T * K * T) u⟫_ℂ).re (⟪u, K u⟫_ℂ).re _

end QG.Scalar.Fields
