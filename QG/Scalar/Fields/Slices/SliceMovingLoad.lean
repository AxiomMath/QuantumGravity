import QG.Scalar.Fields.Slices.SliceAdjointInverse
import QG.Scalar.Fields.Slices.SliceMixedFamily
import QG.Scalar.Fields.Slices.SliceEnergyLoadNorm

/-! Continuity of the reduced slice load in the ordinary physical label
dual, from continuous direct and elliptic compact coefficient loads. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- On a source-independent radius, continuity of the direct ordinary
load and the elliptic auxiliary load gives ordinary operator-norm
continuity of the full derivative along the stationary branch. -/
theorem stationarySlice_labelVariation_continuous {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {I : Set ℝ} {y : ℝ → Amp},
      (∀ t ∈ I, inBall r (y t) ∧ SmoothEnergy (y t)) →
      ContinuousOn (coordinates 2 ∘ y) I →
      ∀ (L : ℝ → (FieldInput →L[ℝ] ℝ)) (S : ℝ → (Auxiliary 2 →L[ℝ] ℝ)),
        (∀ t ∈ I, ∀ b : TestAux, S t (includeAux 2 b) = L t (0,includeAux 2 (ellipticAux b))) →
        ContinuousOn S I →
        (∀ t ∈ I, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[I] t, ∀ z : Label,
          |L s (sliceLabelPhase c z,0) - L t (sliceLabelPhase c z,0)| ≤
            ε * normAmp (amplitude c.hbar z)) →
        ∀ t ∈ I, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[I] t, ∀ z : Label,
          |L s (sliceLabelPhase c z, fderiv ℝ B.w (coordinates 2 (y s)) (sliceLabelPhase c z)) -
            L t (sliceLabelPhase c z, fderiv ℝ B.w (coordinates 2 (y t)) (sliceLabelPhase c z))| ≤
            ε * normAmp (amplitude c.hbar z) := by
  obtain ⟨ra, hra, hraB, A, hA, hsolve⟩ := stationarySlice_aux_adjoint_family B
  obtain ⟨rm, hrm, _, M, hM, hmix⟩ := stationarySlice_mixed_load_family B
  let r := min ra rm
  refine ⟨r, lt_min hra hrm, (min_le_left ..).trans hraB, ?_⟩
  intro I y hy hq L S hS hSc hDirect t ht ε hε
  let q := coordinates 2 ∘ y
  let a (t : ℝ) := A (q t) (flatInverse c 2 (S t))
  let m (t : ℝ) := M (q t,a t)
  have hya (s : ℝ) (hs : s ∈ I) : inBall ra (y s) :=
    ⟨(hy s hs).1.1, (hy s hs).1.2.trans_le (min_le_left ..)⟩
  have hym (s : ℝ) (hs : s ∈ I) : inBall rm (y s) :=
    ⟨(hy s hs).1.1, (hy s hs).1.2.trans_le (min_le_right ..)⟩
  have hqball {R : ℝ} (s : ℝ) (hy' : inBall R (y s)) : q s ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy'.1).trans_lt hy'.2
  have ha : ContinuousOn a I := (hA.comp hq (fun s hs => hqball s (hya s hs))).clm_apply
    ((flatInverse c 2).continuous.comp_continuousOn hSc)
  have hm : ContinuousOn m I := hM.continuousOn.comp (hq.prodMk ha)
    (fun s hs => ⟨hqball s (hym s hs),mem_univ _⟩)
  have hp (s : ℝ) (hs : s ∈ I) (z : Label) :
      L s (sliceLabelPhase c z, fderiv ℝ B.w (q s) (sliceLabelPhase c z)) =
        L s (sliceLabelPhase c z,0) -
          2 * (pairAmp (energyData c z) (loadAmplitude (m s))).re := by
    let u := fderiv ℝ B.w (q s) (sliceLabelPhase c z)
    have hsplit : L s (sliceLabelPhase c z,u) =
        L s (sliceLabelPhase c z,0) + L s (0,u) := by
      rw [← map_add]
      congr 1
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    have haux := hsolve (hya s hs) (hy s hs).2 (L s) (S s) (hS s hs) u
    have hsB : inBall B.radius (y s) := ⟨(hya s hs).1, (hya s hs).2.trans_le hraB⟩
    let H := fderiv ℝ (fderiv ℝ B.A) (q s, B.w (q s))
    change H (0,u) (0,a s) = L s (0,u) at haux
    have hlin : H (0,u) (0,a s) = -H (sliceLabelPhase c z,0) (0,a s) :=
      stationarySlice_linearized B hsB (hy s hs).2 z (a s)
    have hrep : H (sliceLabelPhase c z,0) (0,a s) =
        2 * (pairAmp (energyData c z) (loadAmplitude (m s))).re :=
      hmix (hym s hs) (hy s hs).2 (a s) z
    rw [hsplit, ← haux, hlin, hrep, sub_eq_add_neg]
  let C := 2 * (Real.sqrt c.hbar * (Real.sqrt (Fintype.card Component) * ‖physicalRiesz‖))
  have hlim : Tendsto (fun s => C * ‖m s - m t‖) (𝓝[I] t) (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp (hm t ht)
    simpa only [mul_zero] using h.const_mul C
  filter_upwards [hDirect t ht (ε/2) (half_pos hε),
    hlim.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin] with s hs hsmall hsI z
  have hz : 0 ≤ normAmp (amplitude c.hbar z) := by
    rw [← ampLp_norm (amplitude_valid c.quantum z)]
    positivity
  change |L s (sliceLabelPhase c z, fderiv ℝ B.w (q s) (sliceLabelPhase c z)) -
    L t (sliceLabelPhase c z, fderiv ℝ B.w (q t) (sliceLabelPhase c z))| ≤ _
  rw [hp s hsI z, hp t ht z, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ (ε / 2) * normAmp (amplitude c.hbar z) +
        (C * ‖m s - m t‖) * normAmp (amplitude c.hbar z) :=
      add_le_add (hs z) (sliceMixedLoad_norm_difference c (m s) (m t) z)
    _ ≤ (ε / 2) * normAmp (amplitude c.hbar z) +
        (ε / 2) * normAmp (amplitude c.hbar z) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hsmall.le hz) _
    _ = _ := by ring

end QG.Scalar.Fields
