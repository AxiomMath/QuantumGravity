import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedLabelCollar

/-! Physical chart coverage on the original fitted and reference activation labels. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture NativeAntiWickCoherent
  NativeMeshInputSymbol
open QG.Canonical.ClockMargins (referencePath)
open private fixedAnnulusRate_nonneg from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The strict order-six budget can be paid before the dyadic starts
are chosen. A fixed chart aperture, shear and pair of reference norm caps
give one bandwidth threshold. The fitted mesh error can use just the first
rapid power when the bandwidth is no larger than the physical radius. -/
theorem regularEnergyPrepared_activation_budget {lo hi : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) {M₆ M₇ ε : ℝ}
    (h₆ : 0 ≤ M₆) (h₇ : 0 ≤ M₇) (hε : 0 < ε) :
    ∃ W ≥ (0 : ℝ), ∀ {b R : ℝ}, W ≤ 2 * b → 1 ≤ b → b ≤ R →
      ∀ {N₆ N₇ : ℝ}, N₆ ≤ M₆ → N₇ ≤ M₇ →
      let E := (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) + regularEnergyNativeReferenceRate) /
        b + (2 * 4 ^ (6 : ℕ)) ^ 2 * R⁻¹
      let N := 2 * 4 ^ (6 : ℕ) * N₆
      (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (E + 2 * N)) * E +
        (2 * 4 ^ (6 : ℕ)) * ((2 / b) * (2 * 4 ^ (7 : ℕ) * N₇)) < ε := by
  let A : ℝ := 2 * 4 ^ (6 : ℕ)
  let B : ℝ := 2 * 4 ^ (7 : ℕ)
  let c := 3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) + regularEnergyNativeReferenceRate
  let d := regularEnergyPreparedFixedAnnulusRate D 6
  let K := c + A ^ 2
  let T := (A + d * (K + 2 * (A * M₆))) * K + A * (2 * (B * M₇))
  have hd : 0 ≤ d := fixedAnnulusRate_nonneg D 6
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact add_nonneg (by positivity) (by unfold regularEnergyNativeReferenceRate; positivity)
  have hK : 0 ≤ K := add_nonneg hc (sq_nonneg _)
  have hT : 0 ≤ T := by dsimp only [T, A, B]; positivity
  refine ⟨2 * (T / ε + 1), by positivity, ?_⟩
  intro b R hW hb hR N₆ N₇ hN₆ hN₇ E N
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hR₀ : 0 < R := hb₀.trans_le hR
  have hE : E ≤ K / b := by
    change c / b + A ^ 2 * R⁻¹ ≤ (c + A ^ 2) / b
    have h := mul_le_mul_of_nonneg_left (inv_anti₀ hb₀ hR) (sq_nonneg A)
    simpa only [div_eq_mul_inv, add_mul] using add_le_add_right h (c / b)
  have hE₀ : 0 ≤ E := by
    change 0 ≤ c / b + A ^ 2 * R⁻¹
    exact add_nonneg (div_nonneg hc hb₀.le) (mul_nonneg (sq_nonneg A) (inv_nonneg.mpr hR₀.le))
  have hNear : E ≤ K := hE.trans (div_le_self hK hb)
  have hA : 0 ≤ A := by norm_num [A]
  have hB : 0 ≤ B := by norm_num [B]
  have hN : N ≤ A * M₆ := mul_le_mul_of_nonneg_left hN₆ hA
  have hFirst : A + d * (E + 2 * N) ≤ A + d * (K + 2 * (A * M₆)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hNear (mul_le_mul_of_nonneg_left hN (by norm_num : 0 ≤ (2 : ℝ)))) hd)
  have hScale : 0 ≤ (2 : ℝ) / b := div_nonneg (by norm_num) hb₀.le
  have hSecond : A * ((2 / b) * (B * N₇)) ≤ A * ((2 / b) * (B * M₇)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN₇ hB) hScale) hA
  change (A + d * (E + 2 * N)) * E + A * ((2 / b) * (B * N₇)) < ε
  calc
    _ ≤ (A + d * (K + 2 * (A * M₆))) * (K / b) + A * ((2 / b) * (B * M₇)) :=
      add_le_add (mul_le_mul hFirst hE hE₀ (by positivity)) hSecond
    _ = T / b := by dsimp only [T]; ring
    _ < ε := by
      apply (div_lt_iff₀ hb₀).2
      have hThreshold : T / ε < b := by linarith only [hW]
      exact (div_lt_iff₀ hε).1 hThreshold |>.trans_eq (mul_comm b ε)

/-- The paid reference mesh and the rapid certified fitted energy error
give the physical chart throughout the original coefficient collar. The
remaining inequality is the displayed scalar bandwidth and clock budget
against the aperture chosen for the compact date set. -/
theorem regularEnergyPrepared_activation_collar {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a) (S : ∀ j, Stage s j)
    (hInstalled : ∀ᶠ j in atTop,
      (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes ∧
      (S j).project = nativeRadialPhysicalProject s j)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j))
    (n : ℕ) :
    ∃ R₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ R₁ ≥ R₀, ∀ {σ : ℝ},
      s.band j ^ (8 : ℕ) * (6 * σ) * ((S j).modes.d : ℝ) ≤ 1 →
      ∀ {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi), 0 < lo → lo ≤ hi →
      ∀ (γ : regularHeatScheduledTubeActivationIndex s R₁ j) (f : Bool) (x : Space3),
        x ∈ closedBall (0 : Space3) (s.band j) → ∀ p : Coeff (S j),
      let R := γ.val.1
      let i := γ.val.2.1
      let t := γ.val.2.2
      let A := (a.ref i).evolution
      let τ := A.launch 8 + t
      let L := R / r j
      let u := DS.translate x (native R j (regularHeatScheduledPath (referencePath a) P.z f i R t))
      let E := (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) + regularEnergyNativeReferenceRate) /
        s.band j + (2 * 4 ^ (6 : ℕ)) ^ 2 * (R ^ n)⁻¹
      let N := 2 * 4 ^ (6 : ℕ) * xNorm 6 (A.y τ)
      dist p (projectCoefficients (S j) (label (S j).modes u)) ≤ 6 * σ →
      ∀ {ε : ℝ},
      (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (E + 2 * N)) * E +
        (2 * 4 ^ (6 : ℕ)) * ((2 / s.band j) * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y τ))) < ε →
      L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 ∧
        xNorm 6 (DS.translate (-(L⁻¹ • x))
          (dilatedEnergy L⁻¹
            (regularEnergyInverseShearPrepare (S j) (regularEnergyAnnularInverse D) (amplitude (S j) p))) -
          A.y τ) < ε ∧
        normAmp (toEnergy units (weightedAmp (amplitude (S j) p)
          fun k => (S j).taper ‖k‖)) ≤ 2 * (E + N) := by
  have hFit := eventually_all.mpr (fun i => fittedPath_native_projected_energy_error P i 6 n)
  have hRef := regularEnergyNativeMesh_activation_reference_energy a S (hInstalled.mono fun _ h => h.2) hCost
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hFit.and hRef)
  let R₀ := max 1 Q
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R₀, hR₀, hInstalled.mono fun j hj R₁ hR₁ σ hWidth lo hi D hlo hhi γ f x hx p => ?_⟩
  intro R i t A τ L u E N hp ε hBudget
  have hR := (le_max_right 1 Q).trans (hR₁.trans γ.property.1)
  have hRpos : 0 < R := hR₀.trans_le (hR₁.trans γ.property.1)
  obtain ⟨hF, hW⟩ := hQ R hR
  let w := DS.translate x (native R j (referencePath a i t))
  have hRef' : X 6 (toEnergy units ((S j).project w - w)) ∧
      xNorm 6 (toEnergy units ((S j).project w - w)) ≤ regularEnergyNativeReferenceRate / s.band j := by
    rw [hj.2]
    exact hW j γ.property.2.1 i t γ.property.2.2 x hx
  have hFit' : X 6 (toEnergy units ((S j).project u - (S j).project w)) ∧
      xNorm 6 (toEnergy units ((S j).project u - (S j).project w)) ≤
        (2 * 4 ^ (6 : ℕ)) ^ 2 * (R ^ n)⁻¹ := by
    cases f
    · have hu : u = w := rfl
      have hz : toEnergy units (0 : Amp) = 0 := by funext k; simp [toEnergy, weightedAmp]
      rw [hu, sub_self, hz, xNorm_zero]
      exact ⟨x_zero 6, mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hRpos.le _))⟩
    · rw [hj.2]
      exact hF i t γ.property.2.2 j γ.property.2.1 x
  exact regularEnergyPrepared_recentered_of_label_collar P (S j) hj.1 D hlo hhi
    γ.property.2.1 i f x p hWidth hp hFit'.1 hFit'.2 hRef'.1 hRef'.2 le_rfl le_rfl hBudget

end QG.Scalar.Fields
