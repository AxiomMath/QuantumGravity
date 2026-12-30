import QG.Scalar.Geometry.CalibrationNative.NativeLaunchCountHeadroom
import QG.Scalar.Fields.Energy.Traces.RegularPlateauAbsorption

/-! Enlargement of the two physical clock plateaux without changing
the Hamiltonian, the fraction operator, or clock entry. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Geometry.PhysicalClockPlateaux

open ScalarModel Recognition
open QG.ScalarModel.BH hiding HighClock Windows
open QG.Canonical.BH (HighClock Windows)

open private probe_cutoff_rescale from QG.Scalar.Geometry.Radial.Mesh.RadialNativeProbeInstall

/-- The existing taper can be enlarged to dominate any
subpower threshold while retaining a subpower edge. -/
def widen (b : Plateau) (M : ℕ → ℝ) (hM : subpower atTop r M 0) : Plateau where
  edge j := max (2 * b.edge j) (M j)
  taper j t := b.taper j ((b.edge j / max (2 * b.edge j) (M j)) * t)
  slow := by
    intro ε hε
    have hr : Tendsto r atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hε₂ := half_pos hε
    filter_upwards [b.slow (ε / 2) hε₂,
      ((tendsto_rpow_atTop hε₂).comp hr).eventually_ge_atTop 2,
      hM ε hε] with j hsmall htwo hMajor
    have he := (b.smooth j).1
    rw [zero_add, abs_of_pos he] at hsmall
    rw [zero_add, abs_of_pos (lt_of_lt_of_le (by positivity : 0 < 2 * b.edge j)
      (le_max_left _ _))]
    refine max_le ?_ ((le_abs_self _).trans (by simpa only [zero_add] using hMajor))
    calc
      2 * b.edge j ≤ r j ^ (ε / 2) * r j ^ (ε / 2) :=
        mul_le_mul htwo hsmall he.le (by positivity)
      _ = r j ^ ε := by
        rw [← Real.rpow_add (show 0 < r j by unfold r; positivity)]
        congr 1
        ring
  smooth j := by
    have h₀ := (b.smooth j).1
    have h₁ : 0 < max (2 * b.edge j) (M j) :=
      (show 0 < 2 * b.edge j by positivity).trans_le (le_max_left _ _)
    exact ⟨h₁, probe_cutoff_rescale (b.smooth j).2 h₀ h₁⟩

theorem widen_edge (b : Plateau) (M : ℕ → ℝ) (hM : subpower atTop r M 0) (j : ℕ) :
    2 * b.edge j ≤ (widen b M hM).edge j ∧ M j ≤ (widen b M hM).edge j :=
  ⟨le_max_left _ _, le_max_right _ _⟩

theorem bothSides_widen {H : Hilbert} (D : Spectrum H) (b B : Plateau)
    (j : ℕ) (scale : ℝ) (hEdge : 2 * b.edge j ≤ B.edge j)
    (A : Op H) (hA : bothSides (b.window D j scale) A) :
    bothSides (B.window D j scale) A := by
  obtain ⟨K,hK,rfl⟩ := hA
  have hT := (Fields.plateauWindow_spec b D j scale).1
  exact ⟨_, hK.conjugate_self hT, (Fields.regularPlateau_sandwich D b B j scale hEdge K).symm⟩

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

/-- Enlarging the plateaux preserves the three operator letters and
constructs their wider self-adjoint sandwich witnesses. -/
def widenWindows {b : Guard.Cut x s J} (W : Windows b) (E N : ℕ → ℝ) (hE : subpower atTop r E 0) (hN : subpower atTop r N 0) : Windows b where
  activeEnergy := W.activeEnergy
  low := W.low
  energy := widen W.energy E hE
  counts := widen W.counts N hN
  fit := W.fit
  correction := W.correction
  Z := W.Z
  main j hj := by
    obtain ⟨⟨A,hA,hFit⟩,hCorr⟩ := W.main j hj
    have transfer := bothSides_widen (W.activeEnergy j) W.energy (widen W.energy E hE)
      j 1 (widen_edge W.energy E hE j).1
    exact ⟨⟨A, hA, transfer A hFit⟩, transfer _ hCorr⟩
  small := W.small
  fraction j := ⟨(W.fraction j).1, fun hj =>
    bothSides_widen x.F.number W.counts (widen W.counts N hN) j ((r j) ^ 2)
      (widen_edge W.counts N hN j).1 _ ((W.fraction j).2 hj)⟩
  clip := W.clip
  bounded := W.bounded
  ξ := W.ξ
  wide := W.wide

/-- The clock generator, entry map and reflection are identical after
enlarging the external plateaux. -/
def widenClock {f : Factors x} (d : HighClock x f J) (E N : ℕ → ℝ) (hE : subpower atTop r E 0) (hN : subpower atTop r N 0) : HighClock x f J :=
  { d with data := { d.data with windows := widenWindows d.data.windows E N hE hN } }

theorem widenClock_edge {f : Factors x} (d : HighClock x f J) (E N : ℕ → ℝ) (hE : subpower atTop r E 0) (hN : subpower atTop r N 0) (j : ℕ) :
    E j ≤ (widenClock d E N hE hN).data.windows.energy.edge j ∧
      N j ≤ (widenClock d E N hE hN).data.windows.counts.edge j :=
  ⟨(widen_edge d.data.windows.energy E hE j).2, (widen_edge d.data.windows.counts N hN j).2⟩

end QG.Scalar.Geometry.PhysicalClockPlateaux
