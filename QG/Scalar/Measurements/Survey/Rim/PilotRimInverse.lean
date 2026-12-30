import QG.Scalar.Measurements.Stations.Optics.StationInverseJets
import QG.Scalar.Geometry.Flow.ScaleSlope
import QG.Scalar.Geometry.Flow.SolvedSmooth
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Smoothness and the iterated derivative formula for the registered inverse singleton. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof Filter MeasureTheory Set
open scoped ContDiff Topology

open private smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private smoothEnergy_congr from QG.Scalar.Geometry.Spacetime.Restart
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws
open private toAmp_sub_eq vectorField_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

theorem pilotRimInverse_coordinateDerivative {a b : ℝ} (g : ℝ → Amp)
    (hg : ∀ t ∈ Ioo a b, SmoothEnergy (g t))
    (hd : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ g) (Ioo a b)) :
    ∃ h : ℝ → Amp, (∀ t ∈ Ioo a b, SmoothEnergy (h t)) ∧
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ h) (Ioo a b)) ∧
      ∀ m, ∀ t ∈ Ioo a b, HasDerivAt (coordinates m ∘ g) (coordinates m (h t)) t := by
  have hOpen : IsOpen (Ioo a b) := isOpen_Ioo
  have hdAt (m : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (coordinates m ∘ g) (deriv (coordinates m ∘ g) t) t :=
    (((hd m).contDiffAt (hOpen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hPoint (t : ℝ) : ∃ u : Amp, t ∈ Ioo a b →
      SmoothEnergy u ∧ ∀ m, coordinates m u = deriv (coordinates m ∘ g) t := by
    by_cases ht : t ∈ Ioo a b
    · have hShift : HasDerivAt (fun s : ℝ => t+s) 1 0 :=
        (hasDerivAt_id' (0:ℝ)).const_add t
      have hNear : ∀ᶠ s in 𝓝 (0:ℝ), SmoothEnergy (g (t+s)) := by
        have hTend : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by
          simpa only [add_zero] using hShift.continuousAt.tendsto
        exact (hTend.eventually (hOpen.mem_nhds ht)).mono fun _ hs => hg _ hs
      have hDerivative (m : ℕ) :
          HasDerivAt (fun s => coordinates m (g (t+s))) (deriv (coordinates m ∘ g) t) 0 := by
        have h := (hdAt m t ht).scomp_of_eq (0:ℝ) hShift (add_zero t).symm
        rw [one_smul] at h
        exact h
      obtain ⟨u, hu⟩ := smooth_derivative hNear hDerivative
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose h hh using hPoint
  refine ⟨h, fun t ht => (hh t ht).1, fun m => ?_, fun m t ht => ?_⟩
  · exact ((hd m).deriv_of_isOpen hOpen (le_refl ∞)).congr fun t ht => (hh t ht).2 m
  · exact (hdAt m t ht).congr_deriv ((hh t ht).2 m).symm

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {χ : Test} {b : ℝ}
  {H : Harmonics} {P : Prior e χ b H}

theorem pilotRimInverse_jets (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f)) :
    let I := Ioo (0:ℝ) P.time
    let z := P.z θ.val
    let R := fun t => S [(z,t)]
    let y := F.flow (energyData c z)
    let g := fun t => ampLp ((R t).inverse f)
    ContDiffOn ℝ ∞ g I ∧
    ∃ v : ℕ → ℝ → Amp, (∀ n, ∀ t ∈ I, SmoothEnergy (v n t)) ∧
      (∀ n m, ContDiffOn ℝ ∞ (coordinates m ∘ v n) I) ∧
      (∀ t ∈ I, v 0 t = - F.gradient.linearization (y t) (toEnergy c f)) ∧
      (∀ n m, ∀ t ∈ I, HasDerivAt (coordinates m ∘ v n)
        (coordinates m (v (n+1) t + F.gradient.linearization (y t) (vectorField (v n t)))) t) ∧
      ∀ n, ∀ t ∈ I, iteratedDeriv (n+1) g t =
        ampLp ((R t).inverse (toAmp c (vectorField (v n t)))) := by
  intro I z R y g
  have hOpen : IsOpen I := isOpen_Ioo
  obtain ⟨K, T, hT, hInterval⟩ := stationPrior_interval hF θ
  have hSub : I ⊆ Ioo (-T) T := fun _ ht =>
    ⟨(neg_nonpos.mpr (P.future.1.le.trans hT)).trans_lt ht.1, ht.2.trans_le hT⟩
  have hy (t : ℝ) (ht : t ∈ I) :
      inBall F.gradient.radius (y t) ∧ SmoothEnergy (y t) := by
    obtain ⟨hb, hSmooth, _⟩ := hInterval.solved.2 t (Ioo_subset_Icc_self (hSub ht))
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hSmooth⟩
  have hyReg (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ y) I :=
    (F.gradient.solves_smooth F.subset hInterval.solved m).mono hSub

  let Regular (p : ℝ → Amp) := (∀ t ∈ I, SmoothEnergy (p t)) ∧
    ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ p) I
  let Path := {p : ℝ → Amp // Regular p}
  let A (p : ℝ → Amp) (t : ℝ) := F.gradient.linearization (y t) (p t)
  have hA (p : Path) : Regular (A p.val) :=
    ⟨fun t ht => F.gradient.linearization_smoothEnergy (hy t ht).1 (hy t ht).2 (p.property.1 t ht),
      F.gradient.contDiffOn_linearization hy p.property.1 hyReg p.property.2⟩
  have hVelocity (p : Path) : Regular (vectorField ∘ p.val) := by
    refine ⟨fun t ht => smooth_velocity (p.property.1 t ht), fun m => ?_⟩
    exact (scaleHamiltonian.contDiff.comp_contDiffOn (p.property.2 (m+1))).congr
      fun t ht => coordinates_vectorField (p.property.1 t ht (m+1))
  have hSubtract {p q : ℝ → Amp} (hp : Regular p) (hq : Regular q) :
      Regular (fun t => p t - q t) := by
    refine ⟨fun t ht m => x_sub (hp.1 t ht m) (hq.1 t ht m), fun m => ?_⟩
    exact ((hp.2 m).sub (hq.2 m)).congr fun t ht => coordinates_sub (hp.1 t ht m) (hq.1 t ht m)
  have hZero : Regular (fun _ => 0) := ⟨fun _ _ m => x_zero m, fun _ => contDiffOn_const⟩
  let q : Path := ⟨fun _ => toEnergy c f, fun _ _ => hs, fun _ => contDiffOn_const⟩
  let first : Path := ⟨fun t => 0 - A q.val t, hSubtract hZero (hA q)⟩
  choose d hdSmooth hdReg hd using fun p : Path =>
    pilotRimInverse_coordinateDerivative p.val p.property.1 p.property.2
  let correction (p : Path) := A (vectorField ∘ p.val)
  have hCorrection (p : Path) : Regular (correction p) := hA ⟨_, hVelocity p⟩
  let next (p : Path) : Path :=
    ⟨fun t => d p t - correction p t, hSubtract ⟨hdSmooth p, hdReg p⟩ (hCorrection p)⟩
  let paths (n : ℕ) : Path := Nat.rec first (fun _ p => next p) n
  let v (n : ℕ) := (paths n).val
  have hv (n : ℕ) : Regular (v n) := (paths n).property
  have hFirst (t : ℝ) : v 0 t = -A q.val t := zero_sub _
  have hRec (n : ℕ) (t : ℝ) : v (n+1) t + correction (paths n) t = d (paths n) t :=
    sub_add_cancel _ _

  let V (u : Amp) := toAmp c (vectorField u)
  have hVSub (u w : Amp) : V (u-w) = V u - V w := by
    dsimp only [V]
    rw [vectorField_sub_eq, toAmp_sub_eq]
  have hVZero : V 0 = 0 := by
    rw [← sub_self (0 : Amp), hVSub, sub_self, sub_zero]
  have hVAmp {u : Amp} (hu : SmoothEnergy u) : Amplitude (V u) :=
    amplitude_velocity c (hu 2)
  let G : ℕ → ℝ → RealFrameAmbient
    | 0 => g
    | n+1 => fun t => ampLp ((R t).inverse (V (v n t)))
  have dG (n : ℕ) (t : ℝ) (ht : t ∈ I) : HasDerivAt (G n) (G (n+1) t) t := by
    have hNear : ∀ᶠ s in 𝓝 t, s ∈ I := hOpen.mem_nhds ht
    cases n with
    | zero =>
      have dConst : HasDerivAt (fun _ : ℝ => ampLp f) (ampLp 0) t := by
        rw [ampLp_zero]
        exact hasDerivAt_const _ _
      have h := stationPrior_inversePath hF θ ht (fun _ => f) (Eventually.of_forall fun _ => hf)
        hs (amplitude_norm_of_order (x_zero 0)).1 dConst
      change HasDerivAt g (ampLp ((R t).inverse (0 - V (A q.val t)))) t at h
      change HasDerivAt g (ampLp ((R t).inverse (V (v 0 t)))) t
      rw [show v 0 t = 0 - A q.val t from rfl, hVSub, hVZero]
      exact h
    | succ n =>
      have hD := hdSmooth (paths n) t ht
      have dV := stationVelocityPath_derivative (c := c)
        (hNear.mono fun _ hs => (hv n).1 _ hs 2) (hD 2) (hd (paths n) 2 t ht)
      have hE : toEnergy c (V (v n t)) =ᵐ[volume] vectorField (v n t) := toEnergy_toAmp _ _
      have hESmooth := (smoothEnergy_congr hE).mpr (smooth_velocity ((hv n).1 t ht))
      have hLin : F.gradient.linearization (y t) (toEnergy c (V (v n t))) =
          correction (paths n) t := by
        change F.gradient.linearization (y t) (toEnergy c (V (v n t))) =
          F.gradient.linearization (y t) (vectorField (v n t))
        simp only [PhaseGradient.linearization, tangent_coordinates_congr 2 hE]
      have h := stationPrior_inversePath hF θ ht (fun s => V (v n s))
        (hNear.mono fun _ hs => hVAmp ((hv n).1 _ hs)) hESmooth (hVAmp hD) dV
      change HasDerivAt (G (n+1)) (ampLp ((R t).inverse
        (V (d (paths n) t) - V (F.gradient.linearization (y t) (toEnergy c (V (v n t))))))) t at h
      rw [hLin, ← hVSub] at h
      exact h

  have hDiff (n : ℕ) : DifferentiableOn ℝ (G n) I :=
    fun t ht => (dG n t ht).differentiableAt.differentiableWithinAt
  have hReg (k : ℕ) (n : ℕ) : ContDiffOn ℝ k (G n) I := by
    induction k generalizing n with
    | zero => exact contDiffOn_zero.mpr (hDiff n).continuousOn
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hOpen]
      exact ⟨hDiff n, by simp, (ih (n+1)).congr fun t ht => (dG n t ht).deriv⟩
  have hIter (n : ℕ) (t : ℝ) (ht : t ∈ I) : iteratedDeriv n g t = G n t := by
    induction n generalizing t with
    | zero => simp [G]
    | succ n ih =>
      have hNear : ∀ᶠ s in 𝓝 t, s ∈ I := hOpen.mem_nhds ht
      rw [iteratedDeriv_succ]
      exact ((dG n t ht).congr_of_eventuallyEq
        (hNear.mono fun s hs => ih s hs)).deriv
  refine ⟨contDiffOn_infty.mpr (fun k => hReg k 0), v, fun n => (hv n).1, fun n => (hv n).2,
    fun t _ => hFirst t, ?_,
    fun n t ht => hIter (n+1) t ht⟩
  intro n m t ht
  change HasDerivAt (coordinates m ∘ v n) (coordinates m (v (n+1) t + correction (paths n) t)) t
  rw [hRec]
  exact hd (paths n) m t ht

end QG.Scalar.Measurements.Stations
