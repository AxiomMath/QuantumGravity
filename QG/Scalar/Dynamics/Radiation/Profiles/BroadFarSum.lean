import QG.Scalar.Dynamics.Radiation.Profiles.BroadFarTight
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFarTransport
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadTight
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadRapidGraph
import QG.Scalar.Dynamics.Radiation.Profiles.BroadNearSum

/-! Uniform low-frequency translation, including the uncontracted term in
the common frame. Approximate once and recover the original energy-core vector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

theorem BroadInputs.eitherFar (masked : Bool) {T : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (hi : ∀ᶠ n in atTop, L n^(102/100:ℝ) ≤ r (Z.window.d+i n) ∧ r (Z.window.d+i n) ≤ L n^32)
    (hT : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLowRow cube Z.window (i n) hl hf (T n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ j : ℕ,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := completedSectors.scaling (L n)
      let A := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) (i n)
      let M := if masked then Y.mask j (i n) else 1
      ‖(M*A*M) (U (v n).1) - (U (S.symm (A (S (v n).1))) + U (T n (v n)).1)‖ ≤
        L n^(-931/1000:ℝ)*R n^(3/2:ℝ)*D n := by
  obtain ⟨a₀,u,cap,sub,hu,rapid⟩ := h.tight hL
  have hTight := BroadInputs.eitherFarTight Y masked (v := u) hL hδ ha hy hI hw hi hT hu sub
    (cap.mono fun _ hn => ⟨hn.1,hn.2.1⟩)
  have hSmall := h.rapid_sub hL hu rapid 18 (by norm_num)
  have hOut := BroadInputs.low (C := cube) (w := Z.window) (v := fun n => v n-u n)
    (T := T) (i := i) (R := R) hL hy hw (by
      filter_upwards [hT,hi] with n hRow hs
      exact ⟨(Real.self_le_rpow_of_one_le hRow.choose (by norm_num : (1:ℝ) ≤ 102/100)).trans
        hs.1,hRow⟩) hSmall
  filter_upwards [h.1,hL.eventually_ge_atTop 1,hi,hTight,rapid 120 (by norm_num),hOut.1,
    hL.eventually (broad_dated_wide Y),hL.eventually (broad_far_transport (H := completedHilbert))]
    with n hR hl hs hPrice hRapid hLow wide restore
  intro j U S A M
  have hD : 0 ≤ 2*L n^(201/200:ℝ) := by positivity
  have hM : ‖M‖ ≤ 1 := M.opNorm_le_bound zero_le_one fun w => by
    rw [one_mul]
    cases masked
    · exact le_rfl
    · exact (Y.masks j (i n)).contract w
  refine restore S U M A hM (wide hD le_rfl (i n) hs.2) (v n).1 (u n).1
    (T n (v n)).1 (T n (u n)).1 ((norm_nonneg _).trans hR.2.2) hR.1 hRapid ?_ (hPrice j)
  have hDiff := hLow.2.2
  rw [map_sub] at hDiff
  exact hDiff

theorem BroadInputs.far {T : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (hi : ∀ᶠ n in atTop, L n^(102/100:ℝ) ≤ r (Z.window.d+i n) ∧ r (Z.window.d+i n) ≤ L n^32)
    (hT : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLowRow cube Z.window (i n) hl hf (T n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ j : ℕ,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := completedSectors.scaling (L n)
      let A := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) (i n)
      let M := Y.mask j (i n)
      ‖(M*A*M) (U (v n).1) - (U (S.symm (A (S (v n).1))) + U (T n (v n)).1)‖ ≤
        L n^(-931/1000:ℝ)*R n^(3/2:ℝ)*D n :=
  BroadInputs.eitherFar Y true hL hδ ha hy hI hw hi hT h

private theorem broad_either_far_uniform (masked : Bool) {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ p : ℕ × Module.End ℂ EnergyCore,
      ((L n^(102/100:ℝ) ≤ r (Z.window.d+p.1) ∧ r (Z.window.d+p.1) ≤ L n^32) ∧
        ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
          BroadLowRow cube Z.window p.1 hl hf p.2) →
      ∀ j : ℕ,
        let U : Unitary completedHilbert completedHilbert :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
        let S := completedSectors.scaling (L n)
        let A := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) p.1
        let M := if masked then Y.mask j p.1 else 1
        ‖(M*A*M) (U (v n).1) - (U (S.symm (A (S (v n).1))) + U (p.2 (v n)).1)‖ ≤
          L n^(-931/1000:ℝ)*R n^(3/2:ℝ)*D n := by
  apply broad_uniform
  intro φ hφ p hp
  exact BroadInputs.eitherFar Y masked (v := v ∘ φ) (T := fun n => (p n).2) (i := fun n => (p n).1)
    (R := R ∘ φ) (D := D ∘ φ) (hL.comp hφ) hδ ha (hy.comp hφ) (hI.comp hφ)
    (hφ.eventually hw) (Eventually.of_forall fun n => (hp n).1)
    (Eventually.of_forall fun n => (hp n).2) (h.comp hφ)

/-- The bare physical term is retained in the comparison on any subset
of the far shells. It cancels only after putting both columns in the same frame. -/
theorem BroadInputs.eitherFarSum (masked : Bool) {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (j : ℕ) (I : Finset ℕ),
      (∀ i ∈ I, L n^(102/100:ℝ) ≤ r (Z.window.d+i) ∧ r (Z.window.d+i) ≤ L n^32) →
      ∀ T : ℕ → Module.End ℂ EnergyCore,
        (∀ i ∈ I, BroadLowRow cube Z.window i hl hf (T i)) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := completedSectors.scaling (L n)
      let A := fun t => broadNewtonSum Y (2*L n^(201/200:ℝ)) j t I
      ‖A masked (U (v n).1) - (U (S.symm (A false (S (v n).1))) + U (∑ i ∈ I, (T i (v n)).1))‖ ≤
        L n^(-9305/10000:ℝ)*R n^(3/2:ℝ)*D n := by
  filter_upwards [broad_either_far_uniform Y masked (v := v) (R := R) (D := D) hL hδ ha hy hI hw h,
    hL.eventually (broad_sum_price (H := completedHilbert)), h.1] with n price sum hR
  intro hl hf j I hi T hT U S A
  simp only [A,broadNewtonSum,Bool.false_eq_true,ite_false,one_mul,mul_one,
    sum_apply,map_sum,← Finset.sum_add_distrib]
  refine sum Z.window.d I (fun i h => (hi i h).2) _ _
    hR.1 ((norm_nonneg _).trans hR.2.2) ?_
  intro i hii
  exact price (i,T i) ⟨hi i hii,hl,hf,hT i hii⟩ j

theorem BroadInputs.farSum {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (j : ℕ) (I : Finset ℕ),
      (∀ i ∈ I, L n^(102/100:ℝ) ≤ r (Z.window.d+i) ∧ r (Z.window.d+i) ≤ L n^32) →
      ∀ T : ℕ → Module.End ℂ EnergyCore,
        (∀ i ∈ I, BroadLowRow cube Z.window i hl hf (T i)) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := completedSectors.scaling (L n)
      let A := fun t => broadNewtonSum Y (2*L n^(201/200:ℝ)) j t I
      ‖A true (U (v n).1) - (U (S.symm (A false (S (v n).1))) + U (∑ i ∈ I, (T i (v n)).1))‖ ≤
        L n^(-9305/10000:ℝ)*R n^(3/2:ℝ)*D n :=
  BroadInputs.eitherFarSum Y true hL hδ ha hy hI hw h

end QG.Scalar.Dynamics.Radiation
