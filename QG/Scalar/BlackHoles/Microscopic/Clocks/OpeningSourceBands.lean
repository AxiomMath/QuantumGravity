import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningInstallation

/-! Exact support tests on the full two-sided late block of the original
clock, including its inactive indices. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition QG.Witness
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.OpeningSourceBands

open private lateIso lateLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private lowNumber_eq_zero_of_waves from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private mass_pos freeTotal_eq_mass_mul energyProjection_of_shell
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
  (D : QG.Canonical.BH.HighClock x f J)

/-- The full two-sided line cut put into the field, before either inverse. -/
def cutPut (j : ℕ) (u : (D.H j).E) : x.H.E :=
  D.put j (lateLeg D j u)

/-- The cut carrier after undoing just placement. -/
def inversePlaced (j : ℕ) (u : (D.H j).E) : x.H.E :=
  f.placement.symm (cutPut D j u)

/-- The entire image of the joined two-sided line cut in the original field. -/
def transported (j : ℕ) (u : (D.H j).E) : x.H.E :=
  f.binding.symm (inversePlaced D j u)

theorem lateProjection_put {j : ℕ} (hj : D.s.floor ≤ j) (u : (D.H j).E) :
    lateProjection D j (lateIso D j u) = transported D j u := by
  rw [lateProjection, ite_eq_left hj]
  change lateIso D j (lateLeg D j ((lateIso D j).toContinuousLinearMap.adjoint
    (lateIso D j u))) = _
  rw [adjointIso]
  rfl

/-- Exact equality of ranges above the floor, with no closure operation. -/
theorem range_lateProjection {j : ℕ} (hj : D.s.floor ≤ j) :
    Set.range (lateProjection D j) = Set.range (transported D j) := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(lateIso D j).toContinuousLinearMap.adjoint v, ?_⟩
    rw [lateProjection, ite_eq_left hj]
    rfl
  · rintro ⟨u, rfl⟩
    exact ⟨lateIso D j u, lateProjection_put D hj u⟩

/-- Any property holding at zero is tested exactly on the transported cut.
The statement includes the inactive indices of the canonical late family. -/
theorem forall_lateProjection_iff {j : ℕ} {p : x.H.E → Prop} (hZero : p 0) :
    (∀ v, p (lateProjection D j v)) ↔
      (D.s.floor ≤ j → ∀ u, p (transported D j u)) := by
  by_cases hj : D.s.floor ≤ j
  · constructor
    · intro h _ u
      rw [← lateProjection_put D hj u]
      exact h _
    · intro h v
      have hv : lateProjection D j v ∈ Set.range (transported D j) := by
        rw [← range_lateProjection D hj]
        exact ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := hv
      rw [← hu]
      exact h hj u
  · rw [lateProjection, ite_eq_right hj]
    exact ⟨fun _ h => (hj h).elim, fun _ _ => hZero⟩

theorem absorbs_lateProjection_iff (j : ℕ) (A : Op x.H) :
    A * lateProjection D j = lateProjection D j ↔
      (D.s.floor ≤ j → ∀ u, A (transported D j u) = transported D j u) := by
  exact ⟨fun h => (forall_lateProjection_iff D (p := fun v => A v = v) (map_zero A)).mp (DFunLike.congr_fun h),
    fun h => ContinuousLinearMap.ext ((forall_lateProjection_iff D (p := fun v => A v = v) (map_zero A)).mpr h)⟩

theorem annihilates_lateProjection_iff (j : ℕ) (A : Op x.H) :
    A * lateProjection D j = 0 ↔
      (D.s.floor ≤ j → ∀ u, A (transported D j u) = 0) := by
  exact ⟨fun h => (forall_lateProjection_iff D (p := fun v => A v = 0) (map_zero A)).mp (DFunLike.congr_fun h),
    fun h => ContinuousLinearMap.ext ((forall_lateProjection_iff D (p := fun v => A v = 0) (map_zero A)).mpr h)⟩

/-- Test a bank on the exact original occupied preimage of the full
late range. -/
theorem occupied_annihilates_iff (j : ℕ) (A : Op x.H) :
    (∀ v, A (f.occupied.symm (lateProjection D j v)) = 0) ↔
      (D.s.floor ≤ j → ∀ u, A (f.occupied.symm (transported D j u)) = 0) :=
  forall_lateProjection_iff D (p := fun v => A (f.occupied.symm v) = 0)
    (by rw [map_zero, map_zero])

variable {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

private theorem lowNumber_zero_symm_iff (G : Unitary x.H x.H)
    (fixes : ∀ w, G (BindingChainAssembly.lowNumber x w) = BindingChainAssembly.lowNumber x w)
    (v : x.H.E) :
    BindingChainAssembly.lowNumber x (G.symm v) = 0 ↔ BindingChainAssembly.lowNumber x v = 0 := by
  let P := BindingChainAssembly.lowNumber x
  have hP : IsSelfAdjoint P := x.F.number.symm _ measurableSet_Iic
  have h (w : x.H.E) : ⟪w, P (G.symm v)⟫_ℂ = ⟪w, P v⟫_ℂ := by
    calc
      ⟪w, P (G.symm v)⟫_ℂ = ⟪P w, G.symm v⟫_ℂ := by
        rw [← P.adjoint_inner_left, hP.adjoint_eq]
      _ = ⟪P w, v⟫_ℂ := by
        rw [← G.inner_map_map (P w) (G.symm v), fixes w, G.apply_symm_apply]
      _ = ⟪w, P v⟫_ℂ := by rw [← P.adjoint_inner_left, hP.adjoint_eq]
  have he : P (G.symm v) = P v := ext_inner_left ℂ h
  rw [he]

/-- The installed binding can be removed from the low-number test. -/
theorem lowNumber_iff_inversePlaced (B : Binding M) (j : ℕ) :
    (∀ v, BindingChainAssembly.lowNumber x (lateProjection D j v) = 0) ↔
      (D.s.floor ≤ j → ∀ u, BindingChainAssembly.lowNumber x (inversePlaced D j u) = 0) := by
  rw [forall_lateProjection_iff D (p := fun v => BindingChainAssembly.lowNumber x v = 0)
    (map_zero (BindingChainAssembly.lowNumber x))]
  exact ⟨fun h hj u => (lowNumber_zero_symm_iff f.binding
    (fun v => (BindingChainAssembly.binding_fixes_lowNumber B v).1) _).mp (h hj u),
    fun h hj u => (lowNumber_zero_symm_iff f.binding
      (fun v => (BindingChainAssembly.binding_fixes_lowNumber B v).1) _).mpr (h hj u)⟩

/-- The inverse-placed waves can supply the low-number test directly
when no number identity for the placement is used. -/
theorem lowNumber_of_inversePlaced_waves
    (waves : ∀ j ≥ D.s.floor, ∀ u : (D.H j).E, ∀ n ≤ 2,
      x.F.wave n (inversePlaced D j u) =ᵐ[volume] 0) :
    ∀ j ≥ D.s.floor, ∀ u : (D.H j).E,
      BindingChainAssembly.lowNumber x (inversePlaced D j u) = 0 :=
  fun j hj u => lowNumber_eq_zero_of_waves (waves j hj u)

/-- If the actual placement fixes the low-number cut, that inverse can
also be removed. Vanishing of the degrees zero, one and two on the
cut put carrier then suffices. -/
theorem lowNumber_of_put_waves (B : Binding M)
    (placementLow : ∀ v, f.placement (BindingChainAssembly.lowNumber x v) =
      BindingChainAssembly.lowNumber x v)
    (waves : ∀ j ≥ D.s.floor, ∀ u : (D.H j).E, ∀ n ≤ 2,
      x.F.wave n (cutPut D j u) =ᵐ[volume] 0) :
    ∀ j v, BindingChainAssembly.lowNumber x (lateProjection D j v) = 0 := by
  intro j
  apply (lowNumber_iff_inversePlaced D B j).mpr
  intro hj u
  exact (lowNumber_zero_symm_iff f.placement placementLow _).mpr
    (lowNumber_eq_zero_of_waves (waves j hj u))

/-- Particle count on the inverse-placed full cut, in the ordinary Fock sectors. The
carrier input requested by binding uses a lower count of eight. -/
def InversePlacedCount (count : ℕ) : Prop :=
  ∀ j ≥ D.s.floor, ∀ u : (D.H j).E, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
    x.F.wave n (inversePlaced D j u) k σ ≠ 0 → count ≤ n

theorem inversePlaced_wave_zero_of_count {count : ℕ} (support : InversePlacedCount D count)
    {j : ℕ} (hj : D.s.floor ≤ j) (u : (D.H j).E) {n : ℕ} (hn : n < count) :
    x.F.wave n (inversePlaced D j u) =ᵐ[volume] 0 := by
  filter_upwards [support j hj u n] with k hk
  funext σ
  exact not_ne_iff.mp (fun h => hn.not_ge (hk σ h))

theorem lowNumber_of_count (count : InversePlacedCount D 8) :
    ∀ j ≥ D.s.floor, ∀ u : (D.H j).E,
      BindingChainAssembly.lowNumber x (inversePlaced D j u) = 0 :=
  lowNumber_of_inversePlaced_waves D (fun _ hj u _ hn =>
    inversePlaced_wave_zero_of_count D count hj u (hn.trans_lt (by decide)))

/-- The energy enclosure is on the inverse-placed cut and uses the
ordinary dimensionless shell energy in every particle sector. -/
def InversePlacedEnergy (lo hi : ℝ) : Prop :=
  ∀ j ≥ D.s.floor, ∀ u : (D.H j).E, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
    x.F.wave n (inversePlaced D j u) k σ ≠ 0 →
      Body.energy c k ∈ Icc (lo * r j) (hi * r j)

/-- Transfer the actual inverse-placed shell enclosure to the physical
energy projection. The band constants are independent of the bin. -/
theorem energy_of_inversePlaced {lo hi : ℝ} (waves : InversePlacedEnergy D lo hi)
    (bindingFixed : ∀ j v, f.binding (lateProjection D j v) = lateProjection D j v) :
    ∀ j v, x.F.energy.P (Icc ((c.mass * lo) * r j) ((c.mass * hi) * r j))
      (lateProjection D j v) = lateProjection D j v := by
  intro j
  let P := x.F.energy.P (Icc ((c.mass * lo) * r j) ((c.mass * hi) * r j))
  apply (forall_lateProjection_iff D (p := fun v => P v = v) (map_zero P)).mpr
  intro hj u
  have he := bindingFixed j (lateIso D j u)
  rw [lateProjection_put D hj u] at he
  change f.binding (f.binding.symm (inversePlaced D j u)) = transported D j u at he
  rw [f.binding.apply_symm_apply] at he
  rw [← he]
  apply energyProjection_of_shell x measurableSet_Icc
  intro n
  filter_upwards [waves j hj u n] with k hk σ hσ
  obtain ⟨hlo, hhi⟩ := hk σ hσ
  rw [freeTotal_eq_mass_mul, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hlo (mass_pos (c := c)).le,
    mul_le_mul_of_nonneg_left hhi (mass_pos (c := c)).le⟩

open OpeningInactiveStore ReleasedClockResolution PhysicalClockResolution RadialEmissionBank
open QG.Canonical.BH.IdleLaw (Table)

variable {w : Field x} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {S : PhysicalSources x} {E : FactorInputs S}

/-- Install the same repaired rotation with the original cut's number and
dimensionless energy suppliers. -/
def clockRotation (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
    (C : PhysicalClockFactor.ColumnInputs E f) (T : Table B) (full : FullLate B C)
    (boundary : ElementaryBoundary c)
    (actions : PhysicalClockFactor.Actions (OpeningInstallation.inputs reads C T full))
    (same : (⟨boundary.H, boundary.boundary⟩ : Sigma (BoundaryData c)) = ⟨x.H, x.θ.boundary⟩)
    (binding : Binding M)
    (low : ∀ j ≥ B.clock.s.floor, ∀ u : (B.clock.H j).E,
      BindingChainAssembly.lowNumber x (inversePlaced B.clock j u) = 0)
    (bindingFixed : ∀ j v, f.binding (lateProjection B.clock j v) = lateProjection B.clock j v)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (energy : InversePlacedEnergy B.clock lo hi) :
    FactorMap boundary :=
  OpeningInstallation.clockRotation reads C T full boundary actions same
    (fun j => (lowNumber_iff_inversePlaced B.clock binding j).mpr (low j))
    (mul_pos mass_pos hlo) (mul_le_mul_of_nonneg_left hhi mass_pos.le)
    (energy_of_inversePlaced B.clock energy bindingFixed)

end QG.Scalar.Microscopic.OpeningSourceBands
