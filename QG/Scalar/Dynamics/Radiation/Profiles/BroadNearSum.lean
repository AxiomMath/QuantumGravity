import QG.Scalar.Dynamics.Radiation.Profiles.BroadMasked
import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUniform

/-! Uniformity on all retained near radii and summation at one common cap.
No common choice of graph order for the whole path is needed here. -/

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


theorem BroadInputs.comp {x : Realized c} {u : ℕ → x.H.E}
    (h : BroadInputs x L R D u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BroadInputs x (L ∘ φ) (R ∘ φ) (D ∘ φ) (u ∘ φ) :=
  ⟨hφ.eventually h.1,fun m => hφ.eventually (h.2 m)⟩

private theorem broad_near_uniform {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ p : ℕ × Module.End ℂ EnergyCore,
      (L n^(98/100:ℝ) ≤ r (Z.window.d+p.1) ∧ r (Z.window.d+p.1) ≤ L n^(102/100:ℝ) ∧
        r (j n)^(2/3:ℝ) ≤ r (Z.window.d+p.1) ∧
        ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
          BroadTaylorRow cube Z.window p.1 δ a (r (j n)) hl hf p.2) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) p.1
      let B := Y.mask (j n) p.1
      ‖(B*S*B) (U (v n).1) - U (p.2 (v n)).1‖ ≤ L n^(-931/1000:ℝ)*R n^(3/2:ℝ)*D n := by
  apply broad_uniform
  intro φ hφ p hp
  have hT : @BroadContacts c N cube Z.window δ a (L ∘ φ) (y ∘ φ)
      (fun n => r (j (φ n))) (fun n => (p n).1) (fun n => (p n).2) :=
    Eventually.of_forall fun n => ⟨(hp n).1,(hp n).2.1,(hp n).2.2.2⟩
  exact BroadInputs.masked Y (v := v ∘ φ) (R := R ∘ φ) (D := D ∘ φ)
    (hL.comp hφ) (hj.comp hφ) hδ ha (hy.comp hφ) (hI.comp hφ) hT
    (Eventually.of_forall fun n => (hp n).2.2.1) (h.comp hφ)

/-- Uniform in the subset of near shells, in the realization of both
ordered contacts and in the choice of Wick contractions on the smooth core. -/
theorem BroadInputs.nearSum {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (I : Finset ℕ),
      (∀ i ∈ I, L n^(98/100:ℝ) ≤ r (Z.window.d+i) ∧ r (Z.window.d+i) ≤ L n^(102/100:ℝ) ∧
        r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i)) →
      ∀ T : ℕ → Module.End ℂ EnergyCore,
        (∀ i ∈ I, BroadTaylorRow cube Z.window i δ a (r (j n)) hl hf (T i)) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := broadNewtonSum Y (2*L n^(201/200:ℝ)) (j n) true I
      ‖S (U (v n).1) - U (∑ i ∈ I, (T i (v n)).1)‖ ≤
        L n^(-9305/10000:ℝ)*R n^(3/2:ℝ)*D n := by
  filter_upwards [broad_near_uniform Y (v := v) (R := R) (D := D) hL hj hδ ha hy hI h,
    hL.eventually (broad_sum_price (H := completedHilbert)), h.1] with n price sum hR
  intro hl hf I hi T hT U S
  have hMax := Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (102/100:ℝ) ≤ 32)
  rw [show (32:ℝ) = ((32:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hMax
  simp only [S,broadNewtonSum,ite_true,sum_apply,map_sum]
  refine sum Z.window.d I (fun i h => (hi i h).2.1.trans hMax) _ _
    hR.1 ((norm_nonneg _).trans hR.2.2) ?_
  intro i hii
  obtain ⟨hs,hs',hkeep⟩ := hi i hii
  exact price (i,T i) ⟨hs,hs',hkeep,hl,hf,hT i hii⟩

end QG.Scalar.Dynamics.Radiation
