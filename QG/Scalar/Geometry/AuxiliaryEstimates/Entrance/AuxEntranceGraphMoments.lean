import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxEntranceOrbitMoments
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationarySeed

/-! Shifted spatial frequency moments on the original complete Newton graph. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem physicalTranslateModes_axis_apply (Q t : ℝ) (i : Axis)
    (f : ModeDensity) (l : ℤ) (k : Space3) :
    physicalTranslateModes Q (t • axis i) f l k =
      cis (shiftedFrequency Q l k i * t) * f l k := by
  unfold physicalTranslateModes
  congr 2
  rw [real_inner_smul_right, show ⟪k, axis i⟫_ℝ = k i by simp [axis, EuclideanSpace.inner_single_right]]
  simp only [shiftedFrequency, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h : axis i 2 = axis (2 : Axis) i := by
    by_cases hi : i = 2 <;> simp [axis, hi, eq_comm]
  rw [h]
  ring

/-- Each power of a shifted physical coordinate has a finite value price
and finite derivative prices in the original weighted modal graph. -/
theorem auxModeCost_shiftedAxisMoment_of_translationOrbit {Q : ℝ} {s : ℕ} (z : ModeGraph Q)
    (hZ : ContDiff ℝ (∞ : ℕ∞ω) (fun x => physicalTranslateModeGraph s x z))
    (i : Axis) (n : ℕ) :
    auxModeCost s Q (fun l k => (shiftedFrequency Q l k i : ℂ)^n * graphDensity s z l k) < ⊤ := by
  let Z (t : ℝ) := physicalTranslateModeGraph s (t • axis i) z
  let freq (l : ℤ) (k : Space3) := shiftedFrequency Q l k i
  have hZt : ContDiff ℝ (∞ : ℕ∞ω) Z := hZ.comp (contDiff_id.smul contDiff_const)
  have hZA : ContDiff ℝ (∞ : ℕ∞ω) (fun t => (Z t).val) :=
    ((ModeGraph Q).subtypeL.restrictScalars ℝ).contDiff.comp hZt
  have hm (l : ℤ) : Measurable (freq l) := by
    unfold freq shiftedFrequency
    fun_prop
  have hv (t : ℝ) (l : ℤ) : ((Z t).val.1 l : Space3 → ℂ) =ᵐ[volume]
      fun k => cis (freq l k * t) * weightedMode s (graphDensity s z) l k := by
    filter_upwards [graphDensity_physicalTranslateModeGraph s (t • axis i) z l] with k hk
    rw [← congrFun (weightedMode_graphDensity s (Z t) l) k, weightedMode, hk,
      physicalTranslateModes_axis_apply]
    unfold weightedMode freq
    ring
  have h₀ := harmonic_frequency_moment_of_smooth_orbit hZA.fst hm hv n
  have h₁ (j : Axis) := harmonic_frequency_moment_of_smooth_orbit
    ((contDiff_apply ℝ (HarmonicLp 1) j).comp hZA.snd.fst) hm
    (f := fun l k => graphDerivative Q s (graphDensity s z) j l k) (fun t l => by
      filter_upwards [(Z t).property.1 j l, hv t l] with k hd hk
      dsimp only [Function.comp_apply]
      rw [hd,hk]
      unfold graphDerivative
      ring) n
  have h₂ (j : Axis) := harmonic_frequency_moment_of_smooth_orbit
    ((contDiff_apply ℝ (HarmonicLp 2) j).comp hZA.snd.snd) hm
    (f := fun l k => graphDerivative Q s (graphDensity s z) j l k) (fun t l => by
      filter_upwards [(Z t).property.2 j l, hv t l] with k hd hk
      dsimp only [Function.comp_apply]
      rw [hd,hk]
      unfold graphDerivative
      ring) n
  let b (l : ℤ) (k : Space3) := (freq l k : ℂ)^n * graphDensity s z l k
  have hb (l : ℤ) : weightedMode s b l =
      fun k => (freq l k : ℂ)^n * weightedMode s (graphDensity s z) l k := by
    funext k
    unfold b weightedMode
    ring
  have hD (j : Axis) (l : ℤ) : graphDerivative Q s b j l =
      fun k => (freq l k : ℂ)^n * graphDerivative Q s (graphDensity s z) j l k := by
    funext k
    unfold graphDerivative
    rw [hb]
    ring
  change (∑' l : ℤ, (eLpNorm (weightedMode s b l) 1 volume +
    ∑ j : Axis, (eLpNorm (graphDerivative Q s b j l) 1 volume +
      eLpNorm (graphDerivative Q s b j l) 2 volume))) < ⊤
  simp only [ENNReal.tsum_add, Axis, Fin.sum_univ_three, hb, hD]
  exact ENNReal.add_lt_top.mpr ⟨h₀, ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h₁ 0,h₂ 0⟩,
      ENNReal.add_lt_top.mpr ⟨h₁ 1,h₂ 1⟩⟩, ENNReal.add_lt_top.mpr ⟨h₁ 2,h₂ 2⟩⟩⟩

/-- The original order-45 stationary solve provides finite moments of every
fixed spatial order in its weighted value and first-derivative norms.
The graph and its reconstruction are chosen before the moment order. -/
theorem exists_initialCarrierFourierGraph_shiftedAxisMoments (c : Constants)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        auxPrice Q 45 (reconstructedAux Q (fun j => graphDensity 45 (z j)))
          (7 * (L * weakScale S ^ 2)) ∧
        ∀ (j : AuxiliarySlot) (i : Axis) (n : ℕ),
          auxModeCost 45 Q
            (fun l k => (shiftedFrequency Q l k i : ℂ)^n * graphDensity 45 (z j) l k) < ⊤ := by
  obtain ⟨_,_,_,_,_,L,hL,hSolve⟩ :=
    exists_initialCarrierFourierGraph_translationOrbit (s := 45) le_rfl c B hB
  refine ⟨L,hL,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z,hz,hn,hPrice,_,hOrbit⟩ := hS.2.2 Q u hu
  exact ⟨z,hz,hn,hPrice,fun j i n => auxModeCost_shiftedAxisMoment_of_translationOrbit (z j)
    ((contDiff_apply ℝ (ModeGraph Q) j).comp hOrbit) i n⟩

end QG.Scalar.Geometry.AuxiliaryPrice
