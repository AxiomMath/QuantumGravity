import QG.Canonical.BlackHoles.Composite
import QG.Scalar.Geometry.Flow.ReadingInstall

/-! Uniform second readings on the covariance rays of an identified continuation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel ScalarModel.BH Canonical Canonical.BH.RegularFlow Canonical.BH.Calibration

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1350000

/-- A common order-six entrance size and signed date window give one bound
on all actual covariance-ray second readings. The comparison uses equality
of the solved amplitudes almost everywhere on each ray near its centre. -/
theorem calibration_readings_of_ray_germs (F : EinsteinFlow units)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
    ∀ {δ : ℝ}, δ ∈ Ioc 0 d → ∃ C : Amp → ℝ, (∀ b, 0 ≤ C b) ∧
      ∀ {a t : ℝ}, xNorm 6 (A.y a) ≤ δ → |t - a| ≤ τ / δ →
        ∀ {c : Constants} {x : Realized c} {w : Field x} {p : Composite.Prior}
          (T : ∀ n, Control p w A a n),
        (∀ n (i : Fin (T n).diff.size), ∀ᶠ h : ℝ in 𝓝 0,
          A.flow a t (packet (A.y a) ((T n).diff.dir i) h) =ᵐ[volume]
            F.flow (packet (A.y a) ((T n).diff.dir i) h) (t - a)) →
        ∀ b, Annular b → ∃ L : Bilinear, ‖L‖ ≤ C b ∧
          (∀ n (i : Fin (T n).diff.size),
            let v := (T n).diff.dir i
            let f := fun h : ℝ => ell units b (A.flow a t (packet (A.y a) v h))
            ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 =
              L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v))) ∧
          ∀ n, Canonical.BH.Calibration.relative (T n) t b =
            multiplier (T n).diff (T n).mass * signal ((A.tangent a t).direct (T n).velocity) b +
              (T n).diff.contract (fun v =>
                L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v))) / 2 := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, H⟩ := F.reading_second_jets
  refine ⟨d, hd, hdF, τ, hτ, hτF, ?_⟩
  intro δ hδ
  obtain ⟨C, hC, H'⟩ := H hδ
  refine ⟨C, hC, ?_⟩
  intro a t hsize ht c x w p T hgerm b hb
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  obtain ⟨L, hL, hray, _⟩ := H' hy hsize ht b hb
  have hr (n : ℕ) (i : Fin (T n).diff.size) :
      let v := (T n).diff.dir i
      let f := fun h : ℝ => ell units b (A.flow a t (packet (A.y a) v h))
      ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 =
        L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v)) := by
    let v := (T n).diff.dir i
    let f := fun h : ℝ => ell units b (A.flow a t (packet (A.y a) v h))
    let q := fun h : ℝ => ell units b (F.flow (ray (A.y a) v h) (t - a))
    have he : f =ᶠ[𝓝 0] q := (hgerm n i).mono fun _ hh => reading_congr hh b
    obtain ⟨hs, hd⟩ := hray v ((T n).diff.regular i).1 ((T n).diff.regular i).2
    exact ⟨hs.congr_of_eventuallyEq he, (he.iteratedDeriv_eq 2).trans hd⟩
  refine ⟨L, hL, hr, fun n => ?_⟩
  suffices hh : (T n).diff.contract (fun v => iteratedDeriv 2
      (fun h => ell units b (A.flow a t (packet (A.y a) v h))) 0) =
      (T n).diff.contract (fun v =>
        L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v))) by
    simp only [Canonical.BH.Calibration.relative, hh]
  exact Finset.sum_congr rfl fun i _ => congrArg ((T n).diff.weight i * ·) (hr n i).2

/-- The canonical motion supplies a common reading bound over compact
entrance and observation dates, including dates outside the small-data
Einstein window. At a given pair of dates and test, the same bilinear
form contracts every supplied control. -/
theorem continuation_readings_on_compact_dates
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : Amp → ℝ, (∀ b, 0 ≤ C b) ∧
      ∀ {a t : ℝ}, a ∈ K → t ∈ K →
        ∀ b, Annular b → ∃ L : Bilinear, ‖L‖ ≤ C b ∧
          (∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
            let f := fun h : ℝ => ell units b (A.flow a t (packet (A.y a) v h))
            ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 =
              L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v))) ∧
          ∀ {c : Constants} {x : Realized c} {w : Field x} {p : Composite.Prior} {n : ℕ}
            (T : Control p w A a n), Canonical.BH.Calibration.relative T t b =
              multiplier T.diff T.mass * signal ((A.tangent a t).direct T.velocity) b +
                (T.diff.contract (fun v =>
                  L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v)))) / 2 := by
  obtain ⟨_, _, _, _, _, _, C, _, _, _, _, _, _, _, _, hmove⟩ := A.moves K hK
  refine ⟨fun b => max 0 (C b), fun b => le_max_left _ _, fun {a t} ha ht b hb => ?_⟩
  obtain ⟨L, hL, hray, _⟩ := ((hmove a ha).2.2.1 t ht).readingSecond b hb
  refine ⟨L, hL.trans (le_max_right _ _), hray, fun {c x w p n} T => ?_⟩
  have he : T.diff.contract (fun v => iteratedDeriv 2
      (fun h => ell units b (A.flow a t (packet (A.y a) v h))) 0) =
      T.diff.contract (fun v => L (coordinates 6 (toEnergy units v))
        (coordinates 6 (toEnergy units v))) := by
    exact Finset.sum_congr rfl fun i _ => congrArg (T.diff.weight i * ·)
      (hray (T.diff.dir i) (T.diff.regular i).1 (T.diff.regular i).2).2
  simp only [Canonical.BH.Calibration.relative, he]

end QG.Scalar.Geometry.EinsteinFlow
