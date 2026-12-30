import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular

/-! Finite small-measure covers of short intervals on the nonnegative axis. -/

noncomputable section

open MeasureTheory Metric Set

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- A finite atomless law admits finitely many small-measure sets such that
every sufficiently short closed interval in the nonnegative axis lies in one. -/
theorem newton_carrier_cover (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ I : Finset (Set ℝ),
      (∀ s ∈ I, MeasurableSet s ∧ μ.real s ≤ ε) ∧
      (∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi - lo ≤ δ → ∃ s ∈ I, Icc lo hi ⊆ s) := by
  classical
  have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hReal {s : Set ℝ} (hs : μ s ≤ ENNReal.ofReal ε) : μ.real s ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hε.le)
  have hAntitone : Antitone (fun n : ℕ => Ici (n : ℝ)) :=
    fun _ _ hmn => Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)
  have hInter : (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact hn.not_ge (mem_iInter.mp hx n)
  have hInf : (⨅ n : ℕ, μ (Ici (n : ℝ))) = 0 := by
    rw [← hAntitone.measure_iInter (fun _ => measurableSet_Ici.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩, hInter, measure_empty]
  obtain ⟨N, hN⟩ := iInf_lt_iff.mp (hInf.trans_lt hε')
  have hBall (p : ℝ) : ∃ r > (0 : ℝ), μ.real (ball p r) ≤ ε := by
    obtain ⟨s, hSub, hOpen, hs⟩ :=
      ({p} : Set ℝ).exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal ε) (by
        simpa only [measure_singleton] using hε')
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hOpen p (hSub (mem_singleton p))
    exact ⟨r, hr, hReal ((measure_mono hrs).trans hs.le)⟩
  choose radius hRadius hMeasure using hBall
  let U (p : ℝ) := ball p (radius p / 2)
  obtain ⟨F, hCover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (N : ℝ))).elim_finite_subcover
    U (fun _ => isOpen_ball)
    (fun p _ => mem_iUnion.mpr ⟨p, mem_ball_self (half_pos (hRadius p))⟩)
  have hF : F.Nonempty := by
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hCover
      (show (0 : ℝ) ∈ Icc 0 (N : ℝ) from ⟨le_rfl, Nat.cast_nonneg N⟩))
    obtain ⟨hpF, _⟩ := mem_iUnion.mp hp
    exact ⟨p, hpF⟩
  let δ := F.inf' hF (fun p => radius p / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun p _ => half_pos (hRadius p))
  let I := insert (Ici (N : ℝ)) (F.image fun p => ball p (radius p))
  refine ⟨δ, hδ, I, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨measurableSet_Ici, hReal hN.le⟩
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨isOpen_ball.measurableSet, hMeasure p⟩
  · intro lo hi hlo _ hLength
    by_cases hTail : (N : ℝ) ≤ lo
    · exact ⟨_, Finset.mem_insert_self _ _, fun _ hx => hTail.trans hx.1⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.mp (hCover (show lo ∈ Icc 0 (N : ℝ) from
        ⟨hlo, (lt_of_not_ge hTail).le⟩))
      obtain ⟨hpF, hNear⟩ := mem_iUnion.mp hp
      refine ⟨ball p (radius p), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpF), ?_⟩
      intro x hx
      have hxDist : dist x lo ≤ δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (sub_le_sub_right hx.2 lo).trans hLength
      have hδp : δ ≤ radius p / 2 := Finset.inf'_le _ hpF
      apply mem_ball.mpr
      calc
        dist x p ≤ dist x lo + dist lo p := dist_triangle _ _ _
        _ < radius p / 2 + radius p / 2 :=
          add_lt_add_of_le_of_lt (hxDist.trans hδp) (mem_ball.mp hNear)
        _ = radius p := add_halves _

end QG.Scalar.Fields
