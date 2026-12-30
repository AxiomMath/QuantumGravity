import QG.Scalar.Scattering.UpperClock.Operators.UpperReserveRegion
import QG.Scalar.Scattering.Reserves.ReserveSupport

/-! The fitted multiplication projection with both exact exclusions and
the full radial reserve in its range. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay LogMass QG.Scalar.Scattering
open CellReserve (transportedProfile)

open private CellReserve.Data.spaceComplete from QG.Canonical.CellReserve
open private reserveDataLane reserveDataLane_space from QG.Scalar.Scattering.Reserves.ReserveDataDecay
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}

private theorem largeTensorRange_reserve_support (C : CellReserve.Blocks M) {j m : ℕ}
    (A : CellReserve.Large x C ϑ j m) (hj : C.active j) (hm : (C.d j)^8 < (m : ℝ))
    {v : x.H.E} (hv : CellReserve.tensorRange x A.profile A.shapes v) :
    ∀ᵐ k ∂volume, x.F.wave (m+4) v k ≠ 0 → freeReserve c C k := by
  obtain ⟨_, s, hs, hw⟩ := hv
  filter_upwards [hw] with k hk hn
  let p := c.hbar • k
  let P := total p
  let y := logCoordinate ϑ P
  have hn' : transportedProfile A.profile s p ≠ 0 := by
    intro hz
    apply hn
    rw [hk]
    funext i
    simp [cartesian, p, hz]
  have hp : massShell p := by
    by_cases h : massShell p
    · exact h
    · exact False.elim (hn' (by
        funext i
        rw [transportedProfile, ite_eq_right h]
        rfl))
  have hval : A.profile.value P.2 y ≠ 0 := by
    intro h
    exact hn' (by funext i; simp [transportedProfile, hp, P, y, h])
  have hP : CellReserve.eligible c M j P.2 := by
    by_contra h
    exact hval (congrFun (A.profile.absent _ h) y)
  have hy := A.profile.supported _ hP (subset_tsupport _ hval)
  have hshape : restShape p ∈ A.shapes P.2 := by
    by_contra h
    exact hn' (by
      funext i
      simp only [transportedProfile, ite_eq_left hp]
      change (A.profile.value P.2 y : ℂ) *
        transport (boostTo P) (restShape p) (s P.2 (restShape p)) i /
          (LogMass.halfDensity (m+4) (invariantMass P) P.1 : ℂ) = 0
      rw [hs P.2 (restShape p) h]
      have hz : transport (boostTo P) (restShape p) (0 : Spins (m+4) → ℂ) i = 0 := by
        change transport (boostTo P) (restShape p) (fun _ => 0) i = 0
        simpa only [zero_mul] using transport_const_mul (boostTo P) (restShape p)
          0 (0 : Spins (m+4) → ℂ) i
      rw [hz, mul_zero, zero_div])
  have hg := A.geometry P.2 hP (restShape p) hshape y hy
  rw [show shellAt (restShape p) (massAt ϑ y) (momentumAt ϑ P.2 y) = p from
    shellAt_logCoordinate_restShape ϑ p (future_total_of_massShell hp)] at hg
  have henergy : energy c k = (total p).1 / c.mass := by rw [energy, freeTotal_eq_total]
  have hleg (i : Fin (m+4)) : legEnergy c (k i) = ‖p i‖ / c.mass := by
    simp [legEnergy, p, norm_smul, Real.norm_of_nonneg c.quantum.le]
  refine ⟨j, hj, henergy ▸ hg.1, Or.inr ⟨m, rfl, hm, ?_⟩⟩
  rw [henergy]
  simp only [hleg]
  exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.2⟩

private theorem fourTensorRange_reserve_support (C : CellReserve.Blocks M) {j : ℕ}
    (A : CellReserve.Four x M ϑ j) (hj : C.active j) {v : x.H.E}
    (hv : CellReserve.tensorRange x A.profile (fun _ => CellReserve.unitShapes 4) v) :
    ∀ᵐ k ∂volume, x.F.wave 4 v k ≠ 0 → freeReserve c C k :=
  (reserveTensorRange_spatial_support x A.profile hv).mono fun _ h hk =>
    ⟨j, hj, (h hk).1, Or.inl rfl⟩

/-- A fitted region consists of the prescribed active part and every free
reserve in the same upper mesh. -/
def fittedRegion (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (n : ℕ) : Set (Shell n) :=
  {k | freeReserve c V.blocks k} ∪
    CellRegion.activeSet c d.windows A.profiles V.blocks.a A.carrierStart V.blocks.trialPower n

private theorem fittedRegion_measurable (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (n : ℕ) :
    MeasurableSet (fittedRegion d V A n) :=
  (freeReserve_measurable c V.blocks n).union (A.measurable n)

private theorem fittedRegion_perm (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ fittedRegion d V A n ↔ k ∈ fittedRegion d V A n := by
  simp only [fittedRegion, mem_union, mem_ofPred_eq, freeReserve_perm, CellRegion.activeSet_perm]

def fittedProjection (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) : Op x.H :=
  CellRegion.shellSetProjection x _ (fittedRegion_measurable d V A) (fittedRegion_perm d V A)

theorem fittedProjection_projection (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) :
    CellFrame.IsProjection (fittedProjection d V A) :=
  CellRegion.shellSetProjection_projection x _ _ _

theorem fittedProjection_wave (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (n : ℕ) (v : x.H.E) :
    x.F.wave n (fittedProjection d V A v) =ᵐ[volume] fun k =>
      if freeReserve c V.blocks k then x.F.wave n v k else x.F.wave n (A.active v) k := by
  filter_upwards [CellRegion.shellSetProjection_wave x _ _ _ n v, A.wave n v] with k hk ha
  change x.F.wave n (fittedProjection d V A v) k = _ at hk
  rw [hk, ha]
  by_cases hr : freeReserve c V.blocks k <;> simp [fittedRegion, hr]

theorem fittedProjection_excludes (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (hfloor : 1 ≤ V.blocks.Eres)
    (hslow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, k ∈ windowSet c d.windows n ∨
      CellRegion.carrier c d.windows A.carrierStart k →
        x.F.wave n (fittedProjection d V A v) k = 0 := by
  filter_upwards [CellRegion.shellSetProjection_wave x _ _ _ n v] with k hk hex
  change x.F.wave n (fittedProjection d V A v) k = _ at hk
  refine hk.trans (ite_eq_right (show k ∉ fittedRegion d V A n from ?_))
  rintro (hr | ha)
  · have h := freeReserve_excludes V.blocks d.windows hfloor hslow A.carrierStart hr
    exact hex.elim h.1 h.2
  · have h := CellRegion.activeSet_excludes c d.windows A.profiles _ _ _ ha
    exact hex.elim h.1 h.2

private theorem fittedProjection_fixes_supported (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (v : x.H.E) (h : ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 → freeReserve c V.blocks k) :
    fittedProjection d V A v = v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [CellRegion.shellSetProjection_wave x _ _ _ n v, h n] with k hk hs
  change x.F.wave n (fittedProjection d V A v) k = _ at hk
  refine hk.trans ?_
  by_cases hv : x.F.wave n v k = 0
  · rw [hv, ite_self]
  · exact ite_eq_left (Or.inl (hs hv))

theorem fittedProjection_reserve (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (j : ℕ) :
    fittedProjection d V A * V.R j = V.R j := by
  let X := fittedProjection d V A
  let L := (X - 1).ker
  have hL : IsClosed (L : Set x.H.E) := (X - 1).isClosed_ker
  have h4 : V.fourSpace j ≤ L := by
    intro v hv
    rw [CellReserve.Data.fourSpace] at hv
    split at hv
    next hj =>
      have hw := (V.four j hj).lane.exactRange v |>.mp hv
      have hsup := fourTensorRange_reserve_support V.blocks (V.four j hj) hj hw
      change (X - 1) v = 0
      rw [sub_apply, one_apply_eq_self, sub_eq_zero]
      apply fittedProjection_fixes_supported d V A
      intro n
      by_cases hn : n = 4
      · subst n
        exact hsup
      · exact (hw.1 n hn).mono fun _ he hne => False.elim (hne he)
    next _ =>
      rw [show v = 0 from (Submodule.mem_bot ℂ).mp hv]
      exact L.zero_mem
  have hm (m : ℕ) : V.largeSpace j m ≤ L := by
    intro v hv
    rw [CellReserve.Data.largeSpace] at hv
    split at hv
    next hj =>
      have hw := (V.large j m hj.1 hj.2).lane.exactRange v |>.mp hv
      have hsup := largeTensorRange_reserve_support V.blocks (V.large j m hj.1 hj.2) hj.1 hj.2 hw
      change (X - 1) v = 0
      rw [sub_apply, one_apply_eq_self, sub_eq_zero]
      apply fittedProjection_fixes_supported d V A
      intro n
      by_cases hn : n = m+4
      · subst n
        exact hsup
      · exact (hw.1 n hn).mono fun _ he hne => False.elim (hne he)
    next _ =>
      rw [show v = 0 from (Submodule.mem_bot ℂ).mp hv]
      exact L.zero_mem
  have hspace : V.space j ≤ L :=
    Submodule.topologicalClosure_minimal _ (sup_le h4 (iSup_le hm)) hL
  apply ContinuousLinearMap.ext
  intro v
  have hv := hspace ((V.space j).starProjection_apply_mem v)
  change (X - 1) (V.R j v) = 0 at hv
  exact sub_eq_zero.mp hv

end QG.Canonical.UpperClock
