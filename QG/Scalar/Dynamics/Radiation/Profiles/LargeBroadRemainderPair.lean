import QG.Scalar.Dynamics.Radiation.Profiles.BroadRemainderPower
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadWindowLift
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels

/-! Compare the two broad remainders on their full laboratory columns. -/

noncomputable section

open Filter
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {L R D : ℕ → ℝ} {y : ℕ → Amp}

/-- Both remainder limits are approximated using one retained set of
radii. The finite-window cancellation operator is used on the masked moving column. -/
theorem BroadInputs.eitherRemainders (Y : NewtonRows Z visible Ec δ a) (masked : Bool)
    (P : BroadPureExtension cube Z.window) {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop, ∀ j b,
      let S := completedSectors.scaling (L n)
      let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
      let T := broadRemainder Y P (L n^32) j b
      ∃ I : Finset ℕ,
        (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ L n^32) ∧
        ∃ z w : completedHilbert.E,
          Tendsto (fun k => T masked k (U (v n))) atTop (𝓝 z) ∧
          Tendsto (fun k => T false k (S (v n))) atTop (𝓝 w) ∧
          let F := fun t => broadNewtonSum Y (2*L n^(201/200 : ℝ)) j t I
          ‖(z - U (S.symm w)) - (F masked (U (v n)) - U (S.symm (F false (S (v n)))))‖ ≤
            2*(L n^(-10 : ℝ)*D n) + 4*(L n^8)⁻¹*D n := by
  have hMove := h.window_lift hL hy.centre
  have hBare := h.window_lift hL (broad_centre_zero c L)
  filter_upwards [hL.eventually (broad_remainder_windows Y P hδ ha),
    hL.eventually (broad_remainder_energy Y P hδ ha), hMove, hBare, h.1]
    with n hWindows hEnergy hMove hBare hInput
  intro j b S U T
  obtain ⟨I, hI, Q, hQ, hRows⟩ := hWindows j b
  obtain ⟨A₁, hA₁, hEq₁, hCut₁⟩ := hRows masked (s := L n^32) le_rfl
  obtain ⟨A₀, hA₀, hEq₀, hCut₀⟩ := hRows false (s := L n^32) le_rfl
  obtain ⟨z, hz, hzPrice⟩ := hMove (T masked) A₁ hA₁ hCut₁ (hEnergy j b masked)
  obtain ⟨w, hw, hwPrice⟩ := hBare (T false) A₀ hA₀ hCut₀ (hEnergy j b false)
  have hFrameZero : pulseLabFrame (base c) completedSectors (L n) 0 = S := by
    change (completedSectors.displacement (0 : Amp)).trans S = S
    apply LinearIsometryEquiv.ext
    intro q
    change S (completedSectors.displacement 0 q) = S q
    rw [completedSectors.displacement_zero]
  rw [hFrameZero] at hw hwPrice
  refine ⟨I, hI, z, w, hz, hw, ?_⟩
  intro F
  let d := L n^(-10 : ℝ) * D n
  let e := 4 * (L n^8)⁻¹ * D n
  let Qₘ : Op completedHilbert := if masked then Q else 0
  have hA₁Eq : A₁ = F masked + Qₘ := hEq₁ rfl
  have hA₀Eq : A₀ = F false := by
    simpa only [F, Bool.false_eq_true, ite_false, add_zero] using hEq₀ rfl
  have hQₘ : ‖Qₘ‖ ≤ 4*(L n^8)⁻¹ := by
    unfold Qₘ
    split_ifs
    · exact hQ
    · rw [norm_zero]
      positivity
  have hQPrice : ‖Qₘ (U (v n))‖ ≤ e := by
    refine (Qₘ.le_of_opNorm_le hQₘ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left hInput.2.2 (by positivity)
  have hZSplit : z - F masked (U (v n)) = (z - A₁ (U (v n))) + Qₘ (U (v n)) := by
    rw [hA₁Eq, add_apply]
    abel
  have hZPrice : ‖z - F masked (U (v n))‖ ≤ d + e := by
    rw [hZSplit]
    exact (norm_add_le _ _).trans (add_le_add hzPrice hQPrice)
  have hWPrice : ‖w - F false (S (v n))‖ ≤ d := by
    rwa [hA₀Eq] at hwPrice
  calc
    _ = ‖(z - F masked (U (v n))) - U (S.symm (w - F false (S (v n))))‖ := by
      rw [map_sub, map_sub]
      congr 1
      abel
    _ ≤ ‖z - F masked (U (v n))‖ + ‖U (S.symm (w - F false (S (v n))))‖ :=
      norm_sub_le _ _
    _ ≤ d + e + d := by
      simp only [LinearIsometryEquiv.norm_map]
      exact add_le_add hZPrice hWPrice
    _ = _ := by dsimp only [d, e]; ring

theorem BroadInputs.remainders (Y : NewtonRows Z visible Ec δ a)
    (P : BroadPureExtension cube Z.window) {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop, ∀ j b,
      let S := completedSectors.scaling (L n)
      let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
      let T := broadRemainder Y P (L n^32) j b
      ∃ I : Finset ℕ,
        (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ L n^32) ∧
        ∃ z w : completedHilbert.E,
          Tendsto (fun k => T true k (U (v n))) atTop (𝓝 z) ∧
          Tendsto (fun k => T false k (S (v n))) atTop (𝓝 w) ∧
          let F := fun t => broadNewtonSum Y (2*L n^(201/200 : ℝ)) j t I
          ‖(z - U (S.symm w)) - (F true (U (v n)) - U (S.symm (F false (S (v n)))))‖ ≤
            2*(L n^(-10 : ℝ)*D n) + 4*(L n^8)⁻¹*D n :=
  BroadInputs.eitherRemainders Y true P hL hδ ha hy h

end QG.Scalar.Dynamics.Radiation
