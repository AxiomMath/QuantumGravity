import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramRounded
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalCoarseMesh
import QG.Spectral.Forms

/-! The initial rounded trial band below the reserve start misses the active
carrier. The estimate uses the actual compressed free energy and interaction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral Canonical RadialDelay UpperClock
open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)

open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
variable {ϑ : LogMass.Cutoff}
variable (d : Design c M) (V : CellReserve.Data x M ϑ)
variable (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)

private theorem activeSet_energy_lower {n : ℕ} {k : Shell n}
    (hk : k ∈ CellRegion.activeSet c d.windows A.profiles V.blocks.a A.carrierStart
      V.blocks.trialPower n) :
    2 * V.blocks.Eres ≤ energy c k := by
  obtain ⟨i, hi, hregion⟩ := hk
  have hScale : 0 < CellRegion.scale i := by unfold CellRegion.scale; positivity
  have hLower : V.blocks.a / 2 ≤ energy c k / CellRegion.scale i := hregion.2.2.2.1.1
  have hMono : (2 : ℝ) ^ V.blocks.trialPower ≤ 2 ^ i :=
    pow_le_pow_right₀ (by norm_num) hi
  have hBound := mul_le_mul_of_nonneg_left hMono V.blocks.a_pos.le
  have h := (le_div_iff₀ hScale).mp hLower
  dsimp [CellRegion.scale] at h
  change 2 * (V.blocks.a * 2 ^ V.blocks.trialPower / 4) ≤ energy c k
  linarith

/-- The active multiplication range has physical free energy at least twice
the reserve start. The spectral event includes its lower endpoint. -/
theorem activeProjection_above_reserveStart :
    x.F.energy.P (Ici (2 * (c.mass * V.blocks.Eres))) * A.active = A.active := by
  let B := Ici (2 * (c.mass * V.blocks.Eres))
  let D : Set Four := Prod.fst ⁻¹' B
  rw [x.F.totalEnergy _ (measurableSet_Ici (a := 2 * (c.mass * V.blocks.Eres)))]
  ext v : 1
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles D (measurable_fst measurableSet_Ici) n (A.active v), A.wave n v]
    with k hD hk
  change x.F.wave n (x.F.charge.P D (A.active v)) k = x.F.wave n (A.active v) k
  rw [hD, hk]
  by_cases h : k ∈ CellRegion.activeSet c d.windows A.profiles V.blocks.a A.carrierStart
      V.blocks.trialPower n
  · have he := activeSet_energy_lower d V A h
    change 2 * V.blocks.Eres ≤ (freeTotal c.hbar k).1 / c.mass at he
    have hmem : freeTotal c.hbar k ∈ D := by
      change 2 * (c.mass * V.blocks.Eres) ≤ (freeTotal c.hbar k).1
      convert (le_div_iff₀ (upperMass_pos c)).mp he using 1; ring
    simp only [ite_eq_left hmem]
  · simp only [ite_eq_right h, ite_self]

private theorem initialCoarseEdge_bounds :
    let r := c.mass * V.blocks.Eres
    let q := trialPhysicalCoarseEdge c V.blocks
    4 * r ≤ q 0 ∧ q 0 < 32 * r := by
  intro r q
  have hm := upperMass_pos c
  have hlo := mul_le_mul_of_nonneg_left V.blocks.firstUpper hm.le
  have hPrev : (8 : ℝ) ^ (V.blocks.firstPower - 1) < 4 * V.blocks.Eres :=
    V.blocks.firstLeast _ (by omega)
  have hPow : (8 : ℝ) ^ V.blocks.firstPower = 8 * (8 : ℝ) ^ (V.blocks.firstPower - 1) := by
    calc
      _ = (8 : ℝ) ^ ((1 : ℤ) + (V.blocks.firstPower - 1)) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_one]
  refine ⟨?_, ?_⟩
  · change c.mass * (4 * V.blocks.Eres) ≤ q 0 at hlo
    linarith [show c.mass * (4 * V.blocks.Eres) = 4 * r by dsimp [r]; ring]
  · have hQ : q 0 = c.mass * (8 : ℝ) ^ V.blocks.firstPower := by
      simp [q, trialPhysicalCoarseEdge, CellReserve.coarseEdge]
    rw [hQ, hPow]
    have h := mul_lt_mul_of_pos_left hPrev hm
    dsimp [r]
    linarith

private theorem law_ae_mem_of_projection {H : Hilbert} {Y : Type} [MeasurableSpace Y]
    (E : Spectral H Y) {B : Set Y} (hB : MeasurableSet B) {v : H.E} (hv : E.P B v = v) :
    ∀ᵐ p ∂E.law v, p ∈ B := by
  have h : ∀ᵐ p ∂(E.law v).restrict B, p ∈ B := ae_restrict_mem hB
  rwa [← projLaw E hB v, hv] at h

private theorem integral_const_spectralLaw {H : Hilbert} (E : Spectrum H) (v : H.E) (b : ℝ) :
    (∫ _ : ℝ, b ∂E.law v) = b * ‖v‖ ^ 2 := by
  rw [integral_const, lawMass, smul_eq_mul, mul_comm]

private theorem projectedTrial_pair_le {H : Hilbert} (T : Op H) (hT : IsSelfAdjoint T)
    {r : ℝ} {v : H.E} (hv : (boundedSpectrum T hT).P (Iio r) v = v) :
    (⟪v, T v⟫_ℂ).re ≤ r * ‖v‖ ^ 2 := by
  let B := boundedSpectrum T hT
  let := B.finite v
  have hGraph : Graph B.operator v (T v) := by rw [boundedSpectrum_operator, everywhereGraph]
  rw [operatorPair hGraph, ← integral_const_spectralLaw B v r]
  apply integral_mono_ae (firstMoment hGraph) (integrable_const r)
  exact (law_ae_mem_of_projection B measurableSet_Iio hv).mono fun e he =>
    le_of_lt (show e < r from he)

private theorem freeRow_pair_and_norm {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    {v : x.H.E} (hGraph : Graph x.F.energy.operator v (coarseFreeEnergy x b v))
    (hLower : x.F.energy.P (Ici (2*r)) v = v) (hUpper : x.F.energy.P (Iio (2*b)) v = v) :
    2*r * ‖v‖ ^ 2 ≤ (⟪v, coarseFreeEnergy x b v⟫_ℂ).re ∧
      ‖coarseFreeEnergy x b v‖ ≤ (2*b) * ‖v‖ := by
  let B := x.F.energy
  let := B.finite v
  have hlo := law_ae_mem_of_projection B measurableSet_Ici hLower
  have hhi := law_ae_mem_of_projection B measurableSet_Iio hUpper
  constructor
  · rw [operatorPair hGraph, ← integral_const_spectralLaw B v (2*r)]
    exact integral_mono_ae (integrable_const _) (firstMoment hGraph) hlo
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [graphNorm B freqMeas hGraph, mul_pow, ← integral_const_spectralLaw B v ((2*b)^2)]
    have hi := (B.domain freq freqMeas v).mp hGraph.choose
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [hlo, hhi] with e he₀ he₁
    have he : 0 ≤ e := (by positivity : 0 ≤ 2*r).trans he₀
    simpa only [freq, Complex.norm_real, Real.norm_of_nonneg he] using
      pow_le_pow_left₀ he (le_of_lt (show e < 2*b from he₁)) 2

private theorem subsequentCoarseRow_initial_preimage (q : ℕ → ℝ) (r : ℝ)
    (hMono : Monotone q) (hStart : r ≤ q 0)
    (hHeadroom : ∀ i, q i ≤ q (i+1) - Real.exp (-q (i+1))) (i : ℕ) :
    coarseRowTrialCharge q (i+1) ⁻¹' {p : Four | max p.1 ‖p.2‖ < r} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  change max (roundedTrialCharge (some (q i)) (q (i+1)) p).1 ‖p.2‖ < r at hp
  have hStart' : r ≤ q i := hStart.trans (hMono (Nat.zero_le _))
  have hSpace : ‖p.2‖ < q (i+1) := (max_lt_iff.mp hp).2.trans_le
    (hStart'.trans (hMono (Nat.le_succ i)))
  exact hp.not_ge (hStart'.trans (roundedTrialCharge_later_band hSpace (hHeadroom i)).1)

private theorem firstCoarseRow_initial_preimage (q : ℕ → ℝ) (r : ℝ)
    (hCap : r ≤ q 0 - Real.exp (-q 0)) :
    coarseRowTrialCharge q 0 ⁻¹' {p : Four | max p.1 ‖p.2‖ < r} =
      {p : Four | max p.1 ‖p.2‖ < r} := by
  ext p
  change (max (if q 0 ≤ p.1 then q 0 - Real.exp (-q 0) else p.1) ‖p.2‖ < r) ↔
    max p.1 ‖p.2‖ < r
  split_ifs with h
  · have h' : r ≤ p.1 := hCap.trans ((sub_le_self _ (Real.exp_pos _).le).trans h)
    simp only [max_lt_iff, not_lt_of_ge hCap, not_lt_of_ge h', false_and]
  · rfl

/-- The actual rounded trial resolution has no contribution below the reserve
start on the active summand. The cap constant is the ordered Gram relative
price, and the only second rounding coefficient used is the first one's sign. -/
theorem fittedTrial_initialBand_exclusion {r ζ : ℝ} {C : ℕ → Op x.H}
    (G : TrialShellBounds x.F.energy C r ζ) (hSmall : ζ ≤ 1/200)
    (hFloor : 4 / c.mass ≤ V.blocks.Eres)
    (hq : ∀ i, 0 < trialPhysicalCoarseEdge c V.blocks i)
    (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four) (s₁ : ℕ → ℝ) (hs₁ : 0 ≤ s₁ 0)
    (hFixed : F.fixed = 1)
    (hRowUpper : ∀ i,
      x.F.energy.P (Iio (2 * trialPhysicalCoarseEdge c V.blocks i)) * F.row i = F.row i)
    (hActive : ∀ B, MeasurableSet B → Commute A.active (E.P B))
    (hEnergy : ∀ i B, MeasurableSet B → (R i).P (Prod.fst ⁻¹' B) =
      (boundedSpectrum (shellSecondTrialRow x G F (trialPhysicalCoarseEdge c V.blocks) hq s₁ i)
        (shellSecondTrialRow_selfAdjoint x G F (trialPhysicalCoarseEdge c V.blocks) hq s₁ i)).P B)
    (hCoordinates : ∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
      F.coordinates (E.P B (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge (trialPhysicalCoarseEdge c V.blocks) i ⁻¹' B)
          (F.coordinates (A.active v) (some i))) :
    E.P {p : Four | max p.1 ‖p.2‖ < c.mass * V.blocks.Eres} * A.active = 0 := by
  let q := trialPhysicalCoarseEdge c V.blocks
  let a := c.mass * V.blocks.Eres
  let B : Set Four := {p | max p.1 ‖p.2‖ < a}
  have hB : MeasurableSet B := measurableSet_lt (measurable_fst.max measurable_snd.norm) measurable_const
  have ha : 0 < a := mul_pos (upperMass_pos c) ((div_pos (by norm_num) (upperMass_pos c)).trans_le hFloor)
  obtain ⟨hQlow, hQhigh⟩ : 4*a ≤ q 0 ∧ q 0 < 32*a := initialCoarseEdge_bounds V
  obtain ⟨hQ₀, hMono, _, _, hHeadroom, _⟩ := trialPhysicalCoarseEdge_spec c V.blocks hFloor
  have hStart : a ≤ q 0 := by linarith
  have hCap : a ≤ q 0 - Real.exp (-q 0) := by
    have hLarge : 16 ≤ q 0 := hQ₀ 0
    have he : Real.exp (-q 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  ext v : 1
  let u := E.P B (A.active v)
  change u = 0
  have hA : A.active u = u := by
    dsimp only [u]
    rw [show A.active (E.P B (A.active v)) = E.P B (A.active (A.active v)) from
      DFunLike.congr_fun (hActive B hB).eq (A.active v),
      show A.active (A.active v) = A.active v from DFunLike.congr_fun A.projection.2 v]
  let w := F.coordinates u (some 0)
  have hOnly (i : Option ℕ) (hi : i ≠ some 0) : (F.coordinates u i).val = 0 := by
    cases i with
    | none => rw [F.coordinates_none, hFixed, sub_self, zero_apply]
    | some i =>
      cases i with
      | zero => exact (hi rfl).elim
      | succ i =>
        change (F.coordinates (E.P B (A.active v)) (some (i+1))).val = 0
        rw [hCoordinates _ _ hB, subsequentCoarseRow_initial_preimage q a hMono hStart hHeadroom]
        have he : (R (some (i+1))).P ∅ = 0 := by
          ext z : 1
          exact (lawZero _ MeasurableSet.empty z).mp measure_empty
        rw [he, zero_apply]
        rfl
  have hw : w.val = u :=
    ((F.hasSum_coordinates u).unique (hasSum_single (some 0) hOnly)).symm
  have huRow : F.row 0 u = u := (F.coordinates_some u 0).symm.trans hw
  have huLower : x.F.energy.P (Ici (2*a)) u = u := by
    have h := DFunLike.congr_fun (activeProjection_above_reserveStart d V A) u
    change x.F.energy.P (Ici (2*a)) (A.active u) = A.active u at h
    rwa [hA] at h
  have huUpper : x.F.energy.P (Iio (2*q 0)) u = u := by
    have h := DFunLike.congr_fun (hRowUpper 0) u
    change x.F.energy.P (Iio (2*q 0)) (F.row 0 u) = F.row 0 u at h
    rwa [huRow] at h
  let T := shellSecondTrialRow x G F q hq s₁ (some 0)
  have hT : IsSelfAdjoint T := shellSecondTrialRow_selfAdjoint x G F q hq s₁ (some 0)
  have hwBand : (boundedSpectrum T hT).P (Iio a) w = w := by
    have h := hCoordinates 0 B hB v
    change w = (R (some 0)).P (coarseRowTrialCharge q 0 ⁻¹' B) _ at h
    rw [firstCoarseRow_initial_preimage q a hCap] at h
    rw [← hEnergy _ _ measurableSet_Iio]
    rw [h, ← mul_apply_eq_comp, ← (R (some 0)).inter _ _
      (measurable_fst measurableSet_Iio) hB, inter_eq_right.mpr]
    exact fun p hp => (le_max_left p.1 ‖p.2‖).trans_lt hp
  let U₀ := F.row 0
  let J := coarseFreeEnergy x (q 0)
  let K := G.compression (32*q 0)
  have hUpper : (⟪u, secondTrialBlock U₀ J K (s₁ 0) u⟫_ℂ).re ≤ a * ‖u‖ ^ 2 := by
    have h := projectedTrial_pair_le T hT hwBand
    change (⟪w.val, (T w).val⟫_ℂ).re ≤ a * ‖w.val‖ ^ 2 at h
    change (⟪w.val, secondTrialBlock U₀ J K (s₁ 0) w.val⟫_ℂ).re ≤ a * ‖w.val‖ ^ 2 at h
    rwa [hw] at h
  obtain ⟨hGraph, _⟩ := shellSecondTrialColumns x G (hq 0) u huUpper
  obtain ⟨hFree, hNorm⟩ := freeRow_pair_and_norm (hq 0) ha.le hGraph huLower huUpper
  have hComp : ‖K u‖ ≤ (8/25*a) * ‖u‖ := by
    calc
      _ ≤ ζ * ‖J u‖ := coarseShellCompression_relativeCap x G (hq 0) u
      _ ≤ (1/200 : ℝ) * ((2*q 0) * ‖u‖) :=
        mul_le_mul hSmall hNorm (norm_nonneg _) (by norm_num)
      _ = (2*q 0/200) * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hInteraction : -(8/25*a * ‖u‖^2) ≤ (⟪u, K u⟫_ℂ).re := by
    have h := re_inner_le_norm (𝕜 := ℂ) u (-(K u))
    change (⟪u, -(K u)⟫_ℂ).re ≤ ‖u‖ * ‖-(K u)‖ at h
    rw [inner_neg_right, Complex.neg_re, norm_neg] at h
    have hc := mul_le_mul_of_nonneg_left hComp (norm_nonneg u)
    nlinarith only [h, hc]
  have hGram : 0 ≤ (⟪u, secondTrialGram U₀ J K u⟫_ℂ).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (secondTrialGram_nonneg U₀ J K)).re_inner_nonneg_right u
  have hScalar := mul_nonneg hs₁ hGram
  have hPair : (⟪u, secondTrialBlock U₀ J K (s₁ 0) u⟫_ℂ).re =
      (⟪u, J u⟫_ℂ).re + (⟪u, K u⟫_ℂ).re + s₁ 0 * (⟪u, secondTrialGram U₀ J K u⟫_ℂ).re := by
    have hU : U₀.adjoint = U₀ := (F.rowProjection 0).isSelfAdjoint.star_eq
    have hLeft (z : x.H.E) : ⟪u, U₀ z⟫_ℂ = ⟪u, z⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hU, show U₀ u = u from huRow]
    simp only [secondTrialBlock, add_apply, smul_apply, mul_apply_eq_comp,
      show U₀ u = u from huRow, inner_add_right, inner_smul_right, hLeft,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  by_contra hne
  have hPos : 0 < a * ‖u‖^2 := mul_pos ha (pow_pos (norm_pos_iff.mpr hne) _)
  change 2*a * ‖u‖^2 ≤ (⟪u, J u⟫_ℂ).re at hFree
  nlinarith only [hUpper, hFree, hInteraction, hPair, hScalar, hPos]

end QG.Scalar.Scattering
