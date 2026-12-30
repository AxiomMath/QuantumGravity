import QG.Scalar.Geometry.Flow.TangentEquation

/-! Linear operations, time translation and uniqueness for the homogeneous
linearized equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem tangent_coordinates_congr (m : ℕ) {u v : Amp} (h : u =ᵐ[volume] v) :
    coordinates m u = coordinates m v := by
  funext i
  have hw : (fun k => xWeight m u k i) =ᵐ[volume] (fun k => xWeight m v k i) :=
    h.mono (fun k hk => by simp only [xWeight, weightedAmp, hk])
  by_cases hu : MemLp (fun k => xWeight m u k i) 2 volume
  · have hv := (memLp_congr_ae hw).mp hu
    simp only [coordinates, dite_eq_left hu, dite_eq_left hv]
    exact Lp.ext (hu.coeFn_toLp.trans (hw.trans hv.coeFn_toLp.symm))
  · have hv : ¬ MemLp (fun k => xWeight m v k i) 2 volume := fun hv => hu ((memLp_congr_ae hw).mpr hv)
    simp only [coordinates, dite_eq_right hu, dite_eq_right hv]

private theorem tangent_coordinates_smul (m : ℕ) (a : ℝ) (v : Amp) :
    coordinates m (a • v) = a • coordinates m v := by
  by_cases ha : a = 0
  · simp [ha]
  funext i
  have hw : (fun k => xWeight m (a • v) k i) = a • (fun k => xWeight m v k i) := by
    funext k
    simp only [xWeight, weightedAmp, Pi.smul_apply, smul_comm (bracket k ^ m) a]
  by_cases hv : MemLp (fun k => xWeight m v k i) 2 volume
  · have hu : MemLp (fun k => xWeight m (a • v) k i) 2 volume := hw ▸ hv.const_smul a
    simp only [coordinates, Pi.smul_apply, dite_eq_left hu, dite_eq_left hv]
    apply Lp.ext
    filter_upwards [hu.coeFn_toLp, Lp.coeFn_smul a (hv.toLp _), hv.coeFn_toLp] with k hk hs hvk
    rw [hk, hs, Pi.smul_apply, hvk]
    exact congrFun hw k
  · have hu : ¬ MemLp (fun k => xWeight m (a • v) k i) 2 volume := by
      intro hu
      rw [hw] at hu
      have h := hu.const_smul a⁻¹
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h
      exact hv h
    simp only [coordinates, Pi.smul_apply, dite_eq_right hu, dite_eq_right hv, smul_zero]

private theorem tangent_vectorField_smooth {v : Amp} (hv : SmoothEnergy v) :
    SmoothEnergy (vectorField v) :=
  fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hv (m + 1))).1)).1

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

theorem tangent_mono {y v : ℝ → Amp} {T S : ℝ} (h : G.Tangent y v T) (hST : S ≤ T) :
    G.Tangent y v S := fun t ht => h t (ht.trans hST)

/-- Time translation carries the homogeneous equation to the shifted base path. -/
theorem tangent_shift {y v : ℝ → Amp} {T a S : ℝ} (h : G.Tangent y v T) (ha : |a| + S ≤ T) :
    G.Tangent (fun t => y (a + t)) (fun t => v (a + t)) S := by
  intro t ht
  have hb : |a + t| ≤ T := (abs_add_le _ _).trans ((add_le_add le_rfl ht).trans ha)
  obtain ⟨hv, hd⟩ := h (a + t) hb
  refine ⟨hv, fun m => ?_⟩
  have hline : HasDerivAt (fun s : ℝ => a + s) 1 t := (hasDerivAt_id' t).const_add a
  simpa only [Function.comp_def, one_smul] using (hd m).scomp t hline

/-- Changing representatives of the base on the slab and of the tangent
near each time preserves the homogeneous equation. -/
theorem tangent_congr {y y' v v' : ℝ → Amp} {T : ℝ} (h : G.Tangent y v T)
    (hy : ∀ t, |t| ≤ T → y t =ᵐ[volume] y' t)
    (hv : ∀ t, |t| ≤ T → ∀ᶠ s in 𝓝 t, v s =ᵐ[volume] v' s) :
    G.Tangent y' v' T := by
  intro t ht
  have hmem : t ∈ {s : ℝ | v s =ᵐ[volume] v' s} := mem_of_mem_nhds (hv t ht)
  have he : v t =ᵐ[volume] v' t := hmem
  have hlin : G.linearization (y t) (v t) = G.linearization (y' t) (v' t) := by
    simp only [linearization, tangent_coordinates_congr 2 (hy t ht), tangent_coordinates_congr 2 he]
  refine ⟨fun m => x_of_ae ((h t ht).1 m) he, fun m => ?_⟩
  have hd := (h t ht).2 m
  rw [hlin] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hv t ht] with s hs
  exact (tangent_coordinates_congr m hs).symm

theorem tangent_base_congr {y y' v : ℝ → Amp} {T : ℝ} (h : G.Tangent y v T)
    (hy : ∀ t, |t| ≤ T → y t =ᵐ[volume] y' t) : G.Tangent y' v T :=
  G.tangent_congr h hy (fun _ _ => Eventually.of_forall fun _ => EventuallyEq.rfl)

/-- The difference of two tangents is a tangent wherever both paths have
smooth energy representatives on a time neighbourhood. -/
theorem tangent_sub {y v w : ℝ → Amp} {T : ℝ}
    (hy : ∀ t, |t| ≤ T → inBall G.radius (y t) ∧ SmoothEnergy (y t))
    (hv : G.Tangent y v T) (hw : G.Tangent y w T)
    (hnear : ∀ t, |t| ≤ T → ∀ᶠ s in 𝓝 t, SmoothEnergy (v s) ∧ SmoothEnergy (w s)) :
    G.Tangent y (fun t => v t - w t) T := by
  intro t ht
  obtain ⟨hyB, hyS⟩ := hy t ht
  obtain ⟨hvS, hvD⟩ := hv t ht
  obtain ⟨hwS, hwD⟩ := hw t ht
  have hdS : SmoothEnergy (v t - w t) := fun m => x_sub (hvS m) (hwS m)
  let a := vectorField (G.linearization (y t) (v t))
  let b := vectorField (G.linearization (y t) (w t))
  let d := vectorField (G.linearization (y t) (v t - w t))
  have ha := tangent_vectorField_smooth (G.linearization_smoothEnergy hyB hyS hvS)
  have hb := tangent_vectorField_smooth (G.linearization_smoothEnergy hyB hyS hwS)
  have he : d =ᵐ[volume] a - b := by
    filter_upwards [G.linearization_sub_ae hyB (hvS 2) (hwS 2)] with k hk
    funext i
    have hi := congrFun hk i
    simp only [a, b, d, vectorField, hi, Pi.sub_apply, mul_sub]
  refine ⟨hdS, fun m => ?_⟩
  have hder : HasDerivAt (fun s => coordinates m (v s) - coordinates m (w s))
      (coordinates m a - coordinates m b) t := (hvD m).sub (hwD m)
  rw [← coordinates_sub (ha m) (hb m), ← tangent_coordinates_congr m he] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [hnear t ht] with s hs
  exact coordinates_sub (hs.1 m) (hs.2 m)

theorem tangent_sub_of_lt {y v w : ℝ → Amp} {S T : ℝ} (hST : S < T)
    (hy : ∀ t, |t| ≤ S → inBall G.radius (y t) ∧ SmoothEnergy (y t))
    (hv : G.Tangent y v T) (hw : G.Tangent y w T) : G.Tangent y (fun t => v t - w t) S := by
  apply G.tangent_sub hy (G.tangent_mono hv hST.le) (G.tangent_mono hw hST.le)
  intro t ht
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp (ht.trans_lt hST))] with s hs
  exact ⟨(hv s (abs_lt.mpr hs).le).1, (hw s (abs_lt.mpr hs).le).1⟩

/-- A real multiple of a homogeneous tangent solves at the same dates. -/
theorem tangent_smul {y v : ℝ → Amp} {T : ℝ} (a : ℝ)
    (hy : ∀ t, |t| ≤ T → inBall G.radius (y t)) (hv : G.Tangent y v T) :
    G.Tangent y (fun t => a • v t) T := by
  intro t ht
  obtain ⟨hvS, hvD⟩ := hv t ht
  have hlin : G.linearization (y t) (a • v t) =ᵐ[volume] a • G.linearization (y t) (v t) := by
    apply SmallBranch.ae_eq_of_coordinates_eq (G.linearization_X _ _) (x_smul _ (G.linearization_X _ _))
    rw [coordinates_smul _ (G.linearization_X _ _), G.coordinates_linearization (hy t ht),
      G.coordinates_linearization (hy t ht), coordinates_smul a (hvS 2), map_smul]
  have he : vectorField (G.linearization (y t) (a • v t)) =ᵐ[volume]
      a • vectorField (G.linearization (y t) (v t)) := by
    filter_upwards [hlin] with k hk
    funext i
    have hi := congrFun hk i
    simp only [vectorField, hi, Pi.smul_apply, Complex.real_smul]
    ring
  refine ⟨fun m => x_smul a (hvS m), fun m => ?_⟩
  have hder := (hvD m).const_smul a
  rw [tangent_coordinates_congr m he, tangent_coordinates_smul]
  exact hder.congr_of_eventuallyEq (Eventually.of_forall fun s => tangent_coordinates_smul m a (v s))

/-- Real linear combinations of tangents remain solutions on any
strictly smaller slab. -/
theorem tangent_linearCombination {y v w : ℝ → Amp} {S T : ℝ} (hST : S < T)
    (hy : ∀ t, |t| ≤ S → inBall G.radius (y t) ∧ SmoothEnergy (y t))
    (hv : G.Tangent y v T) (hw : G.Tangent y w T) (a b : ℝ) :
    G.Tangent y (fun t => a • v t + b • w t) S := by
  have hva := G.tangent_smul a (fun t ht => (hy t ht).1) (G.tangent_mono hv hST.le)
  have hwb := G.tangent_smul (-b) (fun t ht => (hy t ht).1) (G.tangent_mono hw hST.le)
  have h := G.tangent_sub hy hva hwb (fun t ht => ?_)
  · simpa only [neg_smul, sub_neg_eq_add] using h
  · filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp (ht.trans_lt hST))] with s hs
    have hs' := (abs_lt.mpr hs).le
    exact ⟨fun m => x_smul a ((hv s hs').1 m), fun m => x_smul (-b) ((hw s hs').1 m)⟩

/-- Tangents along the same sufficiently small solved base are determined
by their initial physical amplitude. -/
theorem tangent_unique :
    ∃ r > 0, r ≤ G.radius ∧ ∀ {s T : ℝ} {x : Amp} {y v w : ℝ → Amp},
      s ≤ r → solves s G.grad x y T → G.Tangent y v T → G.Tangent y w T →
      v 0 =ᵐ[volume] w 0 → ∀ t, |t| ≤ T → v t =ᵐ[volume] w t := by
  obtain ⟨rU, hrU, hrUG, hU⟩ := G.variation_unique_full
  obtain ⟨rS, hrS, _, C, hC, hspeed⟩ := G.hamiltonian_speed
  refine ⟨min rU rS, lt_min hrU hrS, (min_le_left ..).trans hrUG, ?_⟩
  intro s T x y v w hs hy hv hw h0 t ht
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  obtain ⟨M, hM⟩ := solves_xNorm_bounded hy 3
  let A (u : ℝ) := vectorField (G.grad (y u))
  let L := C * max 0 M
  have hL : 0 ≤ L := mul_nonneg hC.le (le_max_left ..)
  have hfull {q : ℝ → Amp} (hq : G.Tangent y q T) : G.FullVariation rU T L y q A (fun _ => 0) := by
    intro u hu
    have hp := hy.2 u (abs_le.mp hu)
    have hyU : inBall rU (y u) := ⟨hp.1.1, hp.1.2.trans_le (hs.trans (min_le_left ..))⟩
    have hyS : inBall rS (y u) := ⟨hp.1.1, hp.1.2.trans_le (hs.trans (min_le_right ..))⟩
    have hyG : inBall G.radius (y u) := ⟨hyU.1, hyU.2.trans_le hrUG⟩
    have hqS := (hq u hu).1
    have hvS := tangent_vectorField_smooth (G.linearization_smoothEnergy hyG hp.2.1 hqS)
    obtain ⟨hA, hbound⟩ := hspeed (y u) hyS hp.2.1
    have hAu : ‖coordinates 2 (A u)‖ ≤ L :=
      (coordinates_norm_le_xNorm hA).trans (hbound.trans
        (mul_le_mul_of_nonneg_left ((hM u hu).trans (le_max_right ..)) hC.le))
    refine ⟨hyU, hqS 2, hA, ?_, x_zero _, solves_coordinates_hasDerivAt hy 2 u (abs_le.mp hu),
      ?_, hAu⟩
    · simpa only [add_zero] using hvS 2
    · simpa only [add_zero] using (hq u hu).2 2
  exact hU hT hL (hfull hv) (hfull hw) h0 t ht

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
