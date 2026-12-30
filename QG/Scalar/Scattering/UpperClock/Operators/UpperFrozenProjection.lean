import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenEnergy
import QG.Boson.Diagonal
import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Scattering.Radial.OccupationRadialValid

/-! The upper-cell frozen count as a spectral observable on realized Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {ϑ : Cutoff}

private theorem measurable_upperFrozenObservable (c : Constants) (u : ℝ) (n : ℕ) :
    Measurable (fun k : Shell n => upperFrozenCount c u (c.hbar • k)) := by
  have hscale : Measurable (fun k : Shell n => c.hbar • k) := measurable_const_smul c.hbar
  have hu : Measurable (fun _ : Shell n => u) := measurable_const
  have hm := (measurable_upperFrozenCount c n).comp (hu.prodMk hscale)
  convert hm using 1
  funext k
  rfl

private def upperFrozenObservable (c : Constants) (u : ℝ) : Boson.ShellObservable ℕ where
  value n k := upperFrozenCount c u (n := n) (c.hbar • k)
  measurable n := measurable_upperFrozenObservable c u n
  perm n σ k := upperFrozenCount_perm c u (n := n) (c.hbar • k) σ

private def frozenSectors (x : Realized c) : Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- The spectral observable of the frozen soft-leg count at endpoint `u`. -/
def upperFrozenSpectral (x : Realized c) (u : ℝ) : Spectral x.H ℕ :=
  (upperFrozenObservable c u).spectral (frozenSectors x)

theorem upperFrozenSpectral_wave (x : Realized c) (u : ℝ) (B : Set ℕ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n ((upperFrozenSpectral x u).P B v) k =
      if upperFrozenCount c u (c.hbar • k) ∈ B then x.F.wave n v k else 0 :=
  (upperFrozenObservable c u).spectral_event (frozenSectors x) B MeasurableSet.of_discrete n v

theorem upperFrozenSpectral_number_commute (x : Realized c) (u : ℝ) (B : Set ℕ)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    Commute ((upperFrozenSpectral x u).P B) (x.F.number.P J) := by
  apply ContinuousLinearMap.ext
  intro v
  change (upperFrozenSpectral x u).P B (x.F.number.P J v) =
    x.F.number.P J ((upperFrozenSpectral x u).P B v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [upperFrozenSpectral_wave x u B n (x.F.number.P J v),
    x.F.count J hJ n v, x.F.count J hJ n ((upperFrozenSpectral x u).P B v),
    upperFrozenSpectral_wave x u B n v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  by_cases hB : upperFrozenCount c u (c.hbar • k) ∈ B <;>
    by_cases hn : (n : ℝ) ∈ J <;> simp [hB, hn]

theorem upperFrozenSpectral_charge_commute (x : Realized c) (u : ℝ) (B : Set ℕ)
    {J : Set Four} (hJ : MeasurableSet J) :
    Commute ((upperFrozenSpectral x u).P B) (x.F.charge.P J) := by
  apply ContinuousLinearMap.ext
  intro v
  change (upperFrozenSpectral x u).P B (x.F.charge.P J v) =
    x.F.charge.P J ((upperFrozenSpectral x u).P B v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [upperFrozenSpectral_wave x u B n (x.F.charge.P J v),
    x.F.particles J hJ n v, x.F.particles J hJ n ((upperFrozenSpectral x u).P B v),
    upperFrozenSpectral_wave x u B n v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  by_cases hB : upperFrozenCount c u (c.hbar • k) ∈ B <;>
    by_cases hP : freeTotal c.hbar k ∈ J <;> simp [hB, hP]

private theorem truncated_upperFrozenMask (c : Constants) (u : ℝ) (B : Set ℕ)
    (ϑ : Cutoff) (width : Option ℝ) (ε : ℝ) {n : ℕ} (f : Sector n)
    (p : Shell n) (i : Spins n) :
    truncated ϑ width ε (fun q => if upperFrozenCount c u q ∈ B then f q else 0) p i =
      if upperFrozenCount c u p ∈ B then truncated ϑ width ε f p i else 0 := by
  by_cases hp : 2 ≤ n ∧ massShell p
  · have hP := future_total_of_massShell hp.2
    have hcount (y : ℝ) :
        upperFrozenCount c u
          (shellAt (restShape p) (massAt ϑ y) (momentumAt ϑ (total p).2 y)) =
        upperFrozenCount c u p := by
      have h := upperFrozenCount_shellAt_momentumAt c u ϑ (restShape p)
        (total_restShape p hP) (total p).2 y (logCoordinate ϑ (total p))
      rwa [shellAt_logCoordinate_restShape ϑ p hP] at h
    by_cases hB : upperFrozenCount c u p ∈ B
    · have hintegrand (j : Spins n) (y : ℝ) :
          radialIntegrand ϑ width (fun q => if upperFrozenCount c u q ∈ B then f q else 0)
            p j y = radialIntegrand ϑ width f p j y := by
        simp only [radialIntegrand, restWave, hcount y, ite_eq_left hB]
      simp only [truncated, ite_eq_left hp, ite_eq_left hB, hintegrand]
    · have hintegrand (j : Spins n) (y : ℝ) :
          radialIntegrand ϑ width (fun q => if upperFrozenCount c u q ∈ B then f q else 0)
            p j y = 0 := by
        simp [radialIntegrand, restWave, hcount y, hB, transport]
      simp [truncated, hp, hB, hintegrand, transport]
  · simp [truncated, hp]

private theorem transform_upperFrozenMask (c : Constants) (u : ℝ) (B : Set ℕ)
    (ϑ : Cutoff) (width : Option ℝ) {n : ℕ} (f : Sector n) (p : Shell n) :
    transform ϑ width (fun q => if upperFrozenCount c u q ∈ B then f q else 0) p =
      if upperFrozenCount c u p ∈ B then transform ϑ width f p else 0 := by
  funext i
  by_cases hp : 2 ≤ n ∧ massShell p
  · by_cases hB : upperFrozenCount c u p ∈ B
    · simp only [Canonical.LogMass.transform, ite_eq_left hp, ite_eq_left hB, truncated_upperFrozenMask]
    · simp only [Canonical.LogMass.transform, ite_eq_left hp, ite_eq_right hB, truncated_upperFrozenMask, Pi.zero_apply]
      exact tendsto_const_nhds.limUnder_eq
  · by_cases hB : upperFrozenCount c u p ∈ B <;> simp [Canonical.LogMass.transform, hp, hB]

private theorem cartesianTransform_upperFrozenMask (c : Constants) (u : ℝ) (B : Set ℕ)
    (ϑ : Cutoff) (width : Option ℝ) {n : ℕ} (f : Sector n) (k : Shell n) :
    cartesian c (transform ϑ width (invariant c
      (fun l => if upperFrozenCount c u (c.hbar • l) ∈ B then f l else 0))) k =
      if upperFrozenCount c u (c.hbar • k) ∈ B then
        cartesian c (transform ϑ width (invariant c f)) k else 0 := by
  have hin :
      invariant c (fun l => if upperFrozenCount c u (c.hbar • l) ∈ B then f l else 0) =
        fun p => if upperFrozenCount c u p ∈ B then invariant c f p else 0 := by
    funext p i
    have hscale : c.hbar • (c.hbar⁻¹ • p) = p := smul_inv_smul₀ c.quantum.ne' p
    by_cases hB : upperFrozenCount c u p ∈ B <;> simp [invariant, hscale, hB]
  rw [hin]
  funext i
  unfold cartesian
  rw [transform_upperFrozenMask]
  by_cases hB : upperFrozenCount c u (c.hbar • k) ∈ B <;> simp [hB]

theorem upperFrozenSpectral_carrier_commute {width : ℕ → Option ℝ} (T : Carrier x ϑ width)
    (u : ℝ) (B : Set ℕ) :
    Commute T.op ((upperFrozenSpectral x u).P B) := by
  apply ContinuousLinearMap.ext
  intro v
  let E := (upperFrozenSpectral x u).P B
  change T.op (E v) = E (T.op v)
  apply wave_extensionality x.F
  intro n
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hvalid := x.F.valid (2+m) (E v)
    have hcongr := occupationCartesianRadialTransform_congr c ϑ (T.widthValid (2+m))
      ⟨hvalid.1, hvalid.2.2⟩ (upperFrozenSpectral_wave x u B (2+m) v)
    refine (T.wave (2+m) (E v)).trans (hcongr.trans ?_)
    filter_upwards [T.wave (2+m) v, upperFrozenSpectral_wave x u B (2+m) (T.op v)]
      with k h₁ h₂
    rw [h₂, h₁, cartesianTransform_upperFrozenMask]
  · refine (T.wave_small (Nat.lt_of_not_ge hn) (E v)).trans ?_
    filter_upwards [T.wave_small (Nat.lt_of_not_ge hn) v,
      upperFrozenSpectral_wave x u B n (T.op v)] with k h₁ h₂
    rw [h₂, h₁]
    exact (ite_self _).symm

private theorem upperFrozenCount_largeProfile {M : UpperMesh} {C : Blocks M} {j m : ℕ}
    (L : Large x C ϑ j m) (s : ShapeField (m+4))
    (hs : ∀ P q, q ∉ L.shapes P → s P q = 0)
    (p : Shell (m+4)) (hp : transportedProfile L.profile s p ≠ 0)
    (hhigh : 16 ≤ M.edge j)
    (hwidth : M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4) :
    upperFrozenCount c (M.edge (j+1)) p = m := by
  have hm : massShell p := by
    by_contra h
    exact hp (by funext i; simp [transportedProfile, h])
  have hv : L.profile.value (total p).2 (logCoordinate ϑ (total p)) ≠ 0 := by
    intro h
    exact hp (by funext i; simp [transportedProfile, hm, h])
  have hel : eligible c M j (total p).2 := by
    by_contra h
    exact hv (congrFun (L.profile.absent _ h) _)
  have hq : restShape p ∈ L.shapes (total p).2 := by
    by_contra h
    exact hp (by funext i; simp [transportedProfile, hm, hs _ _ h, transport])
  have hy := L.profile.supported _ hel (subset_tsupport _ hv)
  have hg := L.geometry (total p).2 hel (restShape p) hq (logCoordinate ϑ (total p)) hy
  rw [shellAt_logCoordinate_restShape ϑ p (future_total_of_massShell hm)] at hg
  exact upperFrozenCount_reserveGeometry c C j m p hg hhigh hwidth

theorem upperFrozenSpectral_largeSpace {M : UpperMesh} (V : Data x M ϑ)
    (j m : ℕ) (B : Set ℕ) {v : x.H.E} (hv : v ∈ V.largeSpace j m)
    (hhigh : 16 ≤ M.edge j)
    (hwidth : M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4) :
    (upperFrozenSpectral x (M.edge (j+1))).P B v = if m ∈ B then v else 0 := by
  unfold Data.largeSpace at hv
  split at hv
  next h =>
    let L := V.large j m h.1 h.2
    obtain ⟨hother, s, hs, hw⟩ := (L.lane.exactRange v).mp hv
    have hcount (n : ℕ) : ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
        upperFrozenCount c (M.edge (j+1)) (c.hbar • k) = m := by
      by_cases hn : n = m+4
      · subst n
        filter_upwards [hw] with k hk hne
        have hp : transportedProfile L.profile s (c.hbar • k) ≠ 0 := by
          intro hzero
          exact hne (by rw [hk]; funext i; simp [cartesian, hzero])
        exact upperFrozenCount_largeProfile L s hs (c.hbar • k) hp hhigh hwidth
      · filter_upwards [hother n hn] with k hk hne
        exact (hne hk).elim
    apply wave_extensionality x.F
    intro n
    have hwave := upperFrozenSpectral_wave x (M.edge (j+1)) B n v
    by_cases hB : m ∈ B
    · rw [ite_eq_left hB]
      filter_upwards [hwave, hcount n] with k hk hc
      rw [hk]
      by_cases hz : x.F.wave n v k = 0
      · simp [hz]
      · rw [hc hz, ite_eq_left hB]
    · rw [ite_eq_right hB]
      have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
        simpa [frozenSectors] using (frozenSectors x).wave_smul n (0 : ℂ) (0 : x.H.E)
      filter_upwards [hwave, hcount n, hzero] with k hk hc h0
      rw [hk, h0]
      by_cases hz : x.F.wave n v k = 0
      · simp [hz]
      · simp [hc hz, hB]
  next =>
    have hz : v = 0 := by simpa only [Submodule.mem_bot] using hv
    simp [hz]

end QG.Scalar.Scattering
