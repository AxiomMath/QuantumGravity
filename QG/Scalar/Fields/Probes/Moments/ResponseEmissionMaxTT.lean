import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Canonical.BlackHoles.ClockChart

/-! The physical maximum TT frequency on the emitted clock copies. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.PolygonView (Chart Occupied)
open scoped InnerProductSpace

namespace QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

/-- The window for the largest TT leg read from the carrier energy
and the possible scalar leg in the polygon chart. -/
def responseEmissionTTBand (s : QG.ScalarModel.BH.IdleLaw.Setting) : Set ℝ :=
  Icc ((1 / 16 : ℝ) * (reserve s / 2 - 2 * r s.1 ^ (11 / 20 : ℝ))) (2 * reserve s)

def ResponseMaxTTIn {n : ℕ} (c : Constants) (I : Set ℝ) (k : Shell n) (σ : Spins n) : Prop :=
  ∃ i, σ i ≠ sc ∧ frequency c (k i) ∈ I ∧
    ∀ j, σ j ≠ sc → frequency c (k j) ≤ frequency c (k i)

/-- The last ordered tensor leg is maximal among all tensor legs of the
literal occupied shell, including its residual sector. Its frequency is
between one sixteenth of the low tensor energy edge and the high edge. -/
theorem response_emission_occupied_max_tt {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} {A : Chart s μ shape}
    {n : ℕ} {k : Shell n} {σ : Spins n} (h : Occupied A c k σ) :
    ResponseMaxTTIn c (responseEmissionTTBand s) k σ := by
  classical
  obtain ⟨i, sign, a, ha, hLeg, hScalar, hIndices⟩ := h
  obtain ⟨_, he, _, _, hs, _, _, _, _, hh, hm, hHigh⟩ := A.regular _ a ha
  let l : Fin 16 := Fin.last 15
  let z := QG.Canonical.PolygonView.legs (shape a.shape) a (A.scale a)
  have hfreq (j : Fin 16) : frequency c (k (i j)) = ‖z j‖ := by
    have hc : 0 ≤ c.length := Real.sqrt_nonneg _
    rw [frequency, ← Real.norm_of_nonneg hc, ← norm_smul, (hLeg j).2]
    rfl
  have hMax (j : Fin 16) : frequency c (k (i j)) ≤ frequency c (k (i l)) := by
    rw [hfreq, hfreq]
    exact hm.monotone (Fin.le_last j)
  have hSum : (∑ j : Fin 16, frequency c (k (i j))) = a.energy - ‖a.scalar‖ := by
    simp_rw [hfreq]
    exact hh
  have hScalarBound : ‖a.scalar‖ ≤ 2 * r s.1 ^ (11 / 20 : ℝ) := by
    cases sign with
    | none =>
      have heq : a.scalar = 0 := hs
      rw [heq, norm_zero]
      unfold r
      positivity
    | some j =>
      have hmem : ‖a.scalar‖ ∈ Ioo (r s.1 ^ (11 / 20 : ℝ)) (2 * r s.1 ^ (11 / 20 : ℝ)) := hs
      exact hmem.2.le
  have hLow : a.energy - ‖a.scalar‖ ≤ 16 * frequency c (k (i l)) := by
    rw [← hSum]
    calc
      _ ≤ ∑ _ : Fin 16, frequency c (k (i l)) := Finset.sum_le_sum fun j _ => hMax j
      _ = _ := by simp [nsmul_eq_mul]
  have hUpper : frequency c (k (i l)) ≤ a.energy - ‖a.scalar‖ := by
    rw [← hSum]
    exact Finset.single_le_sum (f := fun j => frequency c (k (i j)))
      (fun j _ => by rw [hfreq]; exact norm_nonneg _) (Finset.mem_univ l)
  have hCarrier : r s.1 ^ (4 / 5 : ℝ) < frequency c (k (i l)) := by
    rw [hfreq]
    exact hHigh l
  refine ⟨i l, (hLeg l).1, ?_, ?_⟩
  · change (1 / 16 : ℝ) * (reserve s / 2 - 2 * r s.1 ^ (11 / 20 : ℝ)) ≤
      frequency c (k (i l)) ∧ frequency c (k (i l)) ≤ 2 * reserve s
    exact ⟨by linarith only [he.1, hScalarBound, hLow],
      by linarith only [he.2, norm_nonneg a.scalar, hUpper]⟩
  · intro j hj
    by_cases hsmall : frequency c (k j) ≤ r s.1 ^ (4 / 5 : ℝ)
    · exact hsmall.trans hCarrier.le
    have hmem : j ∈ clockParticles c (r s.1) k σ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl ⟨hj, lt_of_not_ge hsmall⟩⟩
    rcases (Set.ext_iff.mp hIndices j).mp hmem with ⟨z, rfl⟩ | hz
    · exact hMax z
    · change sign = some j at hz
      subst sign
      exact (hj hScalar.1).elim

/-- Every generator of every clock source copy has the same true
maximum-TT window for its live dyad, on the original sector measures. -/
theorem response_emission_generator_max_tt {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : QG.Canonical.BH.IdleLaw.Table B} {D : QG.Canonical.BH.IdleLaw.Placement M T}
    {L : QG.Canonical.BH.IdleLaw.Chart D} (E : QG.Canonical.BH.IdleLaw.Link D L)
    (s : QG.Canonical.BH.IdleLaw.Live B) (level : ℕ) {v : x.H.E}
    (hv : v ∈ (E.copies s).generators level) :
    QG.Canonical.BodyPlacement.Supported x v (fun _ k σ => ResponseMaxTTIn c (responseEmissionTTBand s.val) k σ) := by
  obtain ⟨_, _, _, _, _, hg⟩ := hv
  intro n
  filter_upwards [hg.1 n] with k hk σ hσ
  exact response_emission_occupied_max_tt (hk σ hσ)

/-- Disjoint frequency windows for the maximum TT leg give orthogonal
vectors, with the test on each spin coefficient in the original sectors. -/
theorem response_emission_max_tt_orthogonal {I J : Set ℝ} (h : Disjoint I J) {v u : x.H.E}
    (hv : QG.Canonical.BodyPlacement.Supported x v (fun _ k σ => ResponseMaxTTIn c I k σ))
    (hu : QG.Canonical.BodyPlacement.Supported x u (fun _ k σ => ResponseMaxTTIn c J k σ)) :
    ⟪v, u⟫_ℂ = 0 := by
  apply inner_eq_zero_of_wave_disjoint
  intro n
  filter_upwards [hv n, hu n] with k hk hl σ hvσ
  by_contra huσ
  obtain ⟨i, hi, hI, hMaxI⟩ := hk σ hvσ
  obtain ⟨j, hj, hJ, hMaxJ⟩ := hl σ huσ
  rw [le_antisymm (hMaxJ i hi) (hMaxI j hj)] at hI
  exact Set.disjoint_left.mp h hI hJ

/-- A signed free phase preserves the same spin-dependent maximum-TT
window on every original Cartesian sector. -/
theorem response_free_max_tt_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {I : Set ℝ} {v : x.H.E}
    (hv : QG.Canonical.BodyPlacement.Supported x v (fun _ k σ => ResponseMaxTTIn c I k σ)) :
    QG.Canonical.BodyPlacement.Supported x (x.F.free t v) (fun _ k σ => ResponseMaxTTIn c I k σ) := by
  intro n
  have hWave : ∀ᵐ k ∂volume, S.wave n (x.F.free t v) k =
      forward c.hbar t (freeTotal c.hbar k).1 • S.wave n v k := by
    rw [hF, Fock.free]
    exact ((S.energy_graph (forwardBB c.hbar t).1 _ _).mp
      (graphBounded (S.fock c.hbar).energy (forwardBB c.hbar t) v)) n
  have hOriginal := hv n
  rw [hF] at hOriginal hWave ⊢
  filter_upwards [hWave, hOriginal] with k hk hs σ hσ
  apply hs σ
  intro hz
  change S.wave n v k σ = 0 at hz
  apply hσ
  change S.wave n ((S.fock c.hbar).free t v) k σ = 0
  rw [hk, Pi.smul_apply, hz, smul_zero]

end QG.Scalar.Fields
