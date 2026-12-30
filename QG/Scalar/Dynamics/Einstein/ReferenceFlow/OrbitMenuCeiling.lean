import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuExit
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuFlow
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuTransport

/-! `sp:II:dy:hits`, `sp:II:dy:fit`. The laboratory exit menu of a single bank at a fixed
ceiling. The dates and physical scales can vary. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering QG.Scalar.Laboratory Radiation Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X dilatedEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

/-- A signed path from the incident laboratory set H, with the scalar
interaction identified locally with a common interaction F at N. -/
structure OrbitMenuArc (c : Constants) (r N : ℝ) (F : E → ℝ) (H : Set RealFrameAmbient) where
  L : ℝ
  x : Amp
  T : ℝ
  s : ℝ
  y : ℝ → Amp
  grad : Amp → Amp
  f : E → ℝ
  one : 1 ≤ L
  scale : N/2 ≤ L ∧ L ≤ N
  date : |s| ≤ T
  time : T ≤ N
  valid : Amplitude x
  weighted : ∀ m, Amplitude (weightAmp (labelWeight m) x)
  incident : broadLabRead L x ∈ H
  start : y 0 = toEnergy c x
  smooth : ∀ t, SmoothEnergy (y t)
  sol : solves 2 grad (toEnergy c x) y T
  estimates : ∀ t, |t| ≤ T →
    xNorm 6 (y t) ≤ r/128 ∧ 1/(2*N) ≤ normAmp (y t) ∧
    SmoothEnergy (grad (y t)) ∧ xNorm 3 (grad (y t)) ≤ N ∧
    (∀ u ∈ Ioc (0:ℝ) 1,
      normAmp ((Metric.ball (0:Space3) u).indicator (grad (y t))) ≤ N * Real.sqrt u) ∧
    newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t))
  germ : ∀ t, |t| ≤ T → f =ᶠ[𝓝 (newtonPoint (y t))]
    (fun p => (L/N)⁻¹ * F (newtonPhaseDilation
      (div_pos (zero_lt_one.trans_le one) (zero_lt_one.trans_le (one.trans scale.2))) p))

/-- On a fixed bank, first compare the transported energies at the same
Hamiltonian. Undo the dilation on both ends before using velocity
clipping to recover the weighted laboratory topology. -/
theorem orbit_menu_ceiling {c : Constants} {r D N : ℝ} (hr : 0 < r) (hUnit : r ≤ 1)
    (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) (hN : 1 ≤ N)
    {F : E → ℝ} (jets : OrbitTrackingJets r D F) {H : Set RealFrameAmbient}
    (hH : TotallyBounded H) :
    TotallyBounded (range fun i : OrbitMenuArc c r N F H =>
      broadLabRead i.L (toAmp c (i.y i.s))) := by
  let ι := OrbitMenuArc c r N F H
  let a (i : ι) := i.L/N
  let Y (i : ι) (s : ℝ) := dilatedEnergy (a i) (i.y (s/a i))
  have hN₀ := zero_lt_one.trans_le hN
  have ha (i : ι) : 0 < a i := div_pos (zero_lt_one.trans_le i.one) hN₀
  have haLo (i : ι) : 1/2 ≤ a i :=
    (le_div_iff₀ hN₀).mpr ((by ring : (1/2:ℝ)*N = N/2).trans_le i.scale.1)
  have haHi (i : ι) : a i ≤ 1 := (div_le_one hN₀).mpr i.scale.2
  have hStart : TotallyBounded (range fun i : ι => broadLabRead i.L i.x) :=
    hH.subset (range_subset_iff.mpr fun i => i.incident)
  have hInitial : TotallyBounded (range fun i : ι => ampLp (Y i 0)) := by
    have hDilation := orbit_menu_lab_energy c (ι := ι) (L := fun i => i.L)
      hN₀ (fun i => ⟨i.one,i.scale.2⟩) (fun i => i.valid) (fun i => i.weighted) hStart
    simpa only [Y,a,zero_div,OrbitMenuArc.start] using hDilation
  have hd : 0 < 1/(2*N) := by positivity
  have transported (i : ι) :=
    orbit_menu_transport hr hd hN₀.le (haLo i) (haHi i) i.sol i.smooth (f := i.f) jets.pair
      (fun t ht => by
        obtain ⟨hSize,hFloor,hG,hPrice,_,hEq⟩ := i.estimates t ht
        exact ⟨hSize,hFloor,hG,hPrice,hEq,i.germ t ht⟩)
  have hEnd : TotallyBounded (range fun i : ι => ampLp (Y i (a i*i.s))) := by
    refine orbit_menu_flow hr (half_pos hd) hD hSmall (by positivity : 0 ≤ 24*N) hN₀.le jets
      (y := Y) (s := fun i => a i*i.s) (T := fun i => a i*i.T) ?_ ?_
      (fun i => (transported i).1) (fun i => (transported i).2.1)
      (fun i => (transported i).2.2) hInitial
    · intro i
      rw [abs_mul,abs_of_pos (ha i)]
      exact mul_le_mul_of_nonneg_left i.date (ha i).le
    · exact fun i => (mul_le_of_le_one_left ((abs_nonneg _).trans i.date) (haHi i)).trans i.time
  refine orbit_menu_exit c (ι := ι) (L := fun i => i.L) (y := fun i => i.y)
    (x := fun i => i.x) (s := fun i => i.s) (T := fun i => i.T) (grad := fun i => i.grad)
    hN₀ (fun i => i.one) (fun i => i.scale) (fun i => i.date) (fun i => i.time)
    (fun i => i.valid) (fun i => i.weighted) (fun i => i.sol) (fun i => i.start) ?_ ?_ hStart ?_
  · intro i t ht
    have hSize := (i.estimates t ht).1
    exact ((lower_X (by decide : 3 ≤ 6) (i.smooth t 6)).2.trans hSize).trans
      (by linarith only [hUnit,hN])
  · intro i t ht
    obtain ⟨_,_,hg,hThree,hLow,_⟩ := i.estimates t ht
    exact ⟨hg 2,(lower_X (by decide : 2 ≤ 3) (hg 3)).2.trans hThree,hLow⟩
  · have hEq (i : ι) : Y i (a i*i.s) = dilatedEnergy (i.L/N) (i.y i.s) := by
      dsimp only [Y]
      rw [mul_div_cancel_left₀ _ (ha i).ne']
    simpa only [hEq] using hEnd

end QG.Scalar.Dynamics.Einstein
