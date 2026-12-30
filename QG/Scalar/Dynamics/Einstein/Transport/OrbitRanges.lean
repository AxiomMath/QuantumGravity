import QG.Scalar.Dynamics.Einstein.Transport.OrbitClockSplit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitConeLimit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitConeFlight
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSoftFlight
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightEntry
import QG.Scalar.Dynamics.Einstein.Transport.OrbitUnwind
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence

/-! Two free alternatives and the remaining high clock on a
bounded orbit. The cone comparison applies at moving signed dates
only after compactness forces the vanishing label test. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open Scattering (TrialOnsets)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}

variable {w : Windows} {t : ℕ → ℝ}

def OrbitFreeRange (c : Constants) (w : Windows) (L : ℕ → ℝ) (q : ℕ → Amp) : Prop :=
  BroadLowClock c w L q ∨ ∀ᶠ n in atTop,
    let y := toEnergy c (q n)
    let d := L n * xNorm 0 y^2
    L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n^(95/100:ℝ)

def OrbitActiveRange (c : Constants) (w : Windows) (L : ℕ → ℝ) (q : ℕ → Amp) : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
    let y := toEnergy c (q n)
    let E := xNorm 0 y^2
    let j := (w.stage (L n^5) : ℝ)
    ε ≤ E*(1+j)^2 ∧ j^(-(6:ℝ)) < E ∧ L n^(99/100:ℝ) ≤ L n*E ∧
      L n^(95/100:ℝ) < L n*E - ‖L n • flux y‖

theorem orbit_clock_range (hw : TrialOnsets w) (hL : Tendsto L atTop atTop)
    (hq : BroadEntry c L (fun _ => 1) q)
    (hCompact : TotallyBounded (range fun n => ampLp (toEnergy c (q n)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((OrbitFreeRange c w (L ∘ φ) (q ∘ φ) ∧
        ∀ m, Tendsto (fun n => xNorm m (toEnergy c (q (φ n)))) atTop (𝓝 0)) ∨
      OrbitActiveRange c w (L ∘ φ) (q ∘ φ)) := by
  rcases orbit_clock_split hw hL hq with ⟨hLow,hZero⟩ | ⟨φ,hφ,ε,hε,hLarge⟩
  · exact ⟨id,strictMono_id,Or.inl ⟨Or.inl hLow,hZero⟩⟩
  let y (n : ℕ) := toEnergy c (q n)
  let gap (n : ℕ) := L n * xNorm 0 (y n)^2 - ‖L n • flux (y n)‖
  by_cases hGap : ∀ᶠ n in atTop, L (φ n)^(95/100:ℝ) < gap (φ n)
  · refine ⟨φ,hφ,Or.inr ⟨ε,hε,?_⟩⟩
    filter_upwards [hLarge,hGap] with n hn hg
    exact ⟨hn.1,hn.2.1,hn.2.2,hg⟩
  obtain ⟨ψ,hψ,hMiss⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hGap).mono fun _ hn => le_of_not_gt hn)
  let θ := φ ∘ ψ
  have hθ := hφ.comp hψ
  have hL' := hL.comp hθ.tendsto_atTop
  have hq' := hq.subseq hθ.tendsto_atTop
  have hy := (orbit_entry_labels w hL' hq').1
  have hNet : TotallyBounded (range fun n => ampLp (y (θ n))) :=
    hCompact.subset (by rintro _ ⟨n,rfl⟩; exact ⟨θ n,rfl⟩)
  have hZero := orbit_cone_limit hL' (fun n => (amplitude_norm_of_order (hy.smooth n 0)).1)
    hNet (.of_forall hMiss)
  refine ⟨θ,hθ,Or.inl ⟨Or.inr ?_,orbit_entry_all_zero w hL' hq' hZero⟩⟩
  filter_upwards [hψ.tendsto_atTop.eventually hLarge,hL'.eventually_ge_atTop 0] with n hn hl
  exact ⟨(div_le_self (Real.rpow_nonneg hl _) (by norm_num : (1:ℝ) ≤ 4)).trans hn.2.2,hMiss n⟩

theorem OrbitFreeRange.flight (free : OrbitFreeRange c w L q)
    (low : SoftOrbitFlight f S w.stage) (cone : OrbitConeFlight f S w)
    (hL : Tendsto L atTop atTop) (ht : ∃ B : ℝ, ∀ᶠ n in atTop, |t n| ≤ B)
    (hq : BroadEntry c L (fun _ => 1) q)
    (hz : ∀ m, Tendsto (fun n => xNorm m (toEnergy c (q n))) atTop (𝓝 0)) :
    CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (t n) (toEnergy c (q n))
      (toEnergy c (freeFlight (t n) (q n)))) (fun n => freeCutTangent (t n)) := by
  obtain ⟨hFit,hLabels,hI⟩ := orbit_entry_labels w hL hq
  simp only [(orbit_entry_flight hq t).2]
  rcases free with hLow | hGap
  · exact low hL ht hFit hz hLow
  · exact cone hL ht ⟨hLabels.smooth,hLabels.bounded,hz 1,hLabels.size⟩ hI hGap

end QG.Scalar.Dynamics.Einstein
