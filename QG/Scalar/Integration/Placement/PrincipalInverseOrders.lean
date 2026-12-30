import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Spectral.Interpolate

/-! The common inverse before the late factors uses the original spectral
energy. The particle factor and its inverse cancel at the junction of the
spectral and field maps. -/

noncomputable section

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Witness QG.Spectral

variable {H : Hilbert} {A : Spectrum H}

/-- Higher same-order estimates on a unitary suffice at every lower
nonnegative real order, with no change to the underlying map. -/
theorem powerOrderOn_of_higher {U : Unitary H H} {p r : ℝ} (hA : A.nonnegative)
    (hp : 0 ≤ p) (hr : p ≤ r) (hU : PowerOrderOn A U Set.univ r r) :
    PowerOrderOn A U Set.univ p p := by
  obtain ⟨C, hC, h⟩ := hU
  rcases (hp.trans hr).eq_or_lt with hz | hpos
  · have hp0 : p = 0 := (hr.trans hz.ge).antisymm hp
    subst p
    refine ⟨1, zero_le_one, fun v _ w hw => ?_⟩
    have he := (powerZero A v w).mp hw
    refine ⟨U v, (powerZero A _ _).mpr rfl, ?_⟩
    rw [U.norm_map, he, one_mul]
  have ht : p / r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp hpos.le, (div_le_one₀ hpos).mpr hr⟩
  let B := max 1 C
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hU' : ‖U.toLinearIsometry.toContinuousLinearMap‖ ≤ B :=
    U.toLinearIsometry.norm_toContinuousLinearMap_le.trans (le_max_left _ _)
  refine ⟨B, hB, fun v _ w hw => ?_⟩
  have he (u z : H.E) (hu : Graph (A.power r) u z) :
      A.graphBound r (U.toLinearIsometry.toContinuousLinearMap u) (B * ‖z‖) := by
    obtain ⟨y, hy, hb⟩ := h u (Set.mem_univ _) z hu
    exact ⟨y, hy, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  have hh := powerGraphBoundInterpolate A A hA hA hpos.le hpos.le _ hB hU' he (p / r) ht
  change A.graphBound p (U.toLinearIsometry.toContinuousLinearMap v) (B * ‖w‖)
  simpa only [mul_div_cancel₀ _ hpos.ne'] using hh v w
    (by simpa only [mul_div_cancel₀ _ hpos.ne'] using hw)

variable {c : Constants} {b : ElementaryBoundary c} (F : FactorFamily b)

/-- Cancel the particle map in the actual ordered principal inverse. -/
theorem principalInverse_apply (v : b.H.E) :
    principalInverse F v =
      F.placement.map.symm (F.regular.map.symm (F.radial.map.symm v)) := by
  change F.placement.map.symm
    (F.regular.map.symm (F.particle.map.symm (F.particle.map (F.radial.map.symm v)))) = _
  rw [F.particle.map.symm_apply_apply]

/-- The three remaining inverse factors preserve the specified order on
the full original spectral graph. Each has its own bound at that order. -/
theorem principalInverse_power {p : ℝ}
    (radial : PowerOrderOn b.boundary.fock.energy F.radial.map.symm Set.univ p p)
    (regular : PowerOrderOn b.boundary.fock.energy F.regular.map.symm Set.univ p p)
    (placement : PowerOrderOn b.boundary.fock.energy F.placement.map.symm Set.univ p p) :
    PowerOrderOn b.boundary.fock.energy (principalInverse F) Set.univ p p := by
  obtain ⟨C₁, hC₁, h₁⟩ := radial
  obtain ⟨C₂, hC₂, h₂⟩ := regular
  obtain ⟨C₃, hC₃, h₃⟩ := placement
  refine ⟨C₃ * (C₂ * C₁), mul_nonneg hC₃ (mul_nonneg hC₂ hC₁), ?_⟩
  intro v _ w hw
  obtain ⟨u₁, hu₁, hb₁⟩ := h₁ v (Set.mem_univ _) w hw
  obtain ⟨u₂, hu₂, hb₂⟩ := h₂ _ (Set.mem_univ _) u₁ hu₁
  obtain ⟨u₃, hu₃, hb₃⟩ := h₃ _ (Set.mem_univ _) u₂ hu₂
  have hb₂' : ‖u₂‖ ≤ (C₂ * C₁) * ‖w‖ := calc
    ‖u₂‖ ≤ C₂ * ‖u₁‖ := hb₂
    _ ≤ C₂ * (C₁ * ‖w‖) := mul_le_mul_of_nonneg_left hb₁ hC₂
    _ = (C₂ * C₁) * ‖w‖ := (mul_assoc _ _ _).symm
  rw [principalInverse_apply]
  exact ⟨u₃, hu₃, by
    rw [mul_assoc]
    exact hb₃.trans (mul_le_mul_of_nonneg_left hb₂' hC₃)⟩

open Construction Boson QG.Approximation

/-- Both registered inverse cuts use the same principal estimate. Each
late inverse uses its own routing and the same fixed source order. -/
theorem registeredCut_inverse_powers_of_principal
    {P : WeightedAxes} {m k : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (f : CutPlan F.finalLaws P m) (s : CutPlan F.stopLaws P k)
    (o₁ o₂ : OperatingData completedHilbert) {q : ℝ} (hq : 0 ≤ q)
    (finalRoutes : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F.binding.map.symm
      F.clockRotation.map F.occupied.map.symm F.emission.map.symm)
    (stoppedRoutes : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F.binding.map.symm
      (LinearIsometryEquiv.refl ℂ _) F.occupied.map.symm (LinearIsometryEquiv.refl ℂ _))
    (radial : PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.radial.map.symm Set.univ
      (lateInverseOrder q) (lateInverseOrder q))
    (regular : PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.regular.map.symm Set.univ
      (lateInverseOrder q) (lateInverseOrder q))
    (placement : PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.placement.map.symm Set.univ
      (lateInverseOrder q) (lateInverseOrder q)) :
    ∃ C ≥ (0 : ℝ),
      (∀ v w, Graph ((finalCut F f o₁).D.energy.power (lateInverseOrder q)) v w →
        (elementaryBoundary c).boundary.fock.energy.graphBound q ((finalCut F f o₁).J.symm v) (C * ‖w‖)) ∧
      (∀ v w, Graph ((stoppedCut F s o₂).D.energy.power (lateInverseOrder q)) v w →
        (elementaryBoundary c).boundary.fock.energy.graphBound q ((stoppedCut F s o₂).J.symm v) (C * ‖w‖)) := by
  have h := principalInverse_power F radial regular placement
  obtain ⟨C₁, hC₁, h₁⟩ := finalCut_inverse_power_of_routes F f o₁ hq finalRoutes h
  obtain ⟨C₂, _, h₂⟩ := stoppedCut_inverse_power_of_routes F s o₂ hq stoppedRoutes h
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_, ?_⟩
  · intro v w hw
    obtain ⟨u, hu, hb⟩ := h₁ v w hw
    exact ⟨u, hu, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · intro v w hw
    obtain ⟨u, hu, hb⟩ := h₂ v w hw
    exact ⟨u, hu, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end QG.Scalar.Integration
