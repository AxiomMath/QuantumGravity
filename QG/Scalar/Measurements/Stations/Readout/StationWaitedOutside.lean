import QG.Scalar.Measurements.Stations.Pulses.StationPortAxes
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.BlackHoles.Records.Memory.Subadditive

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open scoped Classical Matrix

open scoped InnerProductSpace
open QG.Scalar.Records (split_commute split_outer_product swapLegs right_outer)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false


private theorem stationWaitedOutside_split {H₁ H₂ H K Y : Hilbert}
    (G : Split H₁ H₂ H) (J : Split H K Y) (O : Op Y)
    (hLeft : ∀ a, Commute O (J.left.pull (G.left.pull a)))
    (hRight : ∀ a, Commute O (J.left.pull (G.right.pull a))) (T : Op H) :
    Commute O (J.left.pull T) := by
  have hOuter (p q : H₁.E × H₂.E) :
      Commute O (J.left.pull (outer (G.pair p.1 p.2) (G.pair q.1 q.2))) := by
    rw [split_outer_product G, ← stationLeft_mul]
    exact (hLeft _).mul_right (hRight _)
  have hFiber (k : K.E) : ∃ z : K.E, ∀ u : H.E, O (J.pair u k) = J.pair u z := by
    by_cases h : ∃ q : H₁.E × H₂.E, G.pair q.1 q.2 ≠ 0
    · obtain ⟨q, hq⟩ := h
      let x := G.pair q.1 q.2
      let d := ⟪x,x⟫_ℂ
      have hd : d ≠ 0 := inner_self_ne_zero.mpr hq
      let v := (pairWith (swapLegs J) x).adjoint (O (J.pair x k))
      have hMap : O.comp (pairWith J k) = pairWith J (d⁻¹ • v) := by
        apply onTotal (pairTotal G)
        intro p
        let u := G.pair p.1 p.2
        have hRank := DFunLike.congr_fun (hOuter p q).eq (J.pair x k)
        have hAt : J.left.pull (outer u x) (J.pair x k) = d • J.pair u k := by
          rw [J.first, outer, InnerProductSpace.rankOne_apply]
          exact map_smul (pairWith J k) d u
        have hOut : J.left.pull (outer u x) (O (J.pair x k)) = J.pair u v :=
          DFunLike.congr_fun (right_outer (swapLegs J) u x) (O (J.pair x k))
        change O (J.left.pull (outer u x) (J.pair x k)) =
          J.left.pull (outer u x) (O (J.pair x k)) at hRank
        rw [hAt, hOut, map_smul] at hRank
        change O (J.pair u k) = J.pair u (d⁻¹ • v)
        calc
          _ = d⁻¹ • (d • O (J.pair u k)) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
          _ = _ := by rw [hRank]; exact (map_smul (pairWith (swapLegs J) u) _ _).symm
      exact ⟨_, fun u => DFunLike.congr_fun hMap u⟩
    · refine ⟨0, fun u => ?_⟩
      have hu : u = 0 := by
        apply eqByTotal (pairTotal G)
        intro p
        have hp : G.pair p.1 p.2 = 0 := by
          by_contra hp
          exact h ⟨p, hp⟩
        simp [hp]
      rw [hu]
      change O (pairWith J k 0) = pairWith J 0 0
      simp only [map_zero]
  show O * J.left.pull T = J.left.pull T * O
  apply onTotal (pairTotal J)
  rintro ⟨u,k⟩
  obtain ⟨z, hz⟩ := hFiber k
  simp only [mul_apply_eq_comp, J.first, hz]

/-- A writer fold preserves every reader operation and its initial port axes. -/
theorem stationWaitedOutside {c : Constants} {x : Realized c} {lab : Apparatus x}
    {K A B I V Y : Hilbert} {Row : Type}
    (X : Split lab.equipment A B) (U : Split B I V) (R : Split x.H V Y)
    (J : Split lab.H K Y)
    (hR : ∀ a, R.left.pull a = J.left.pull (lab.split.left.pull a))
    (hX : ∀ a, R.right.pull (U.left.pull (X.left.pull a)) = J.left.pull (lab.split.right.pull a))
    (l : List Row) (F : Row → Unitary Y Y)
    (hF : ∀ j ∈ l, ∃ T : Op lab.H, unitaryOp (F j) = J.left.pull T) :
    let W := l.foldl (fun v i => v.trans (F i)) (LinearIsometryEquiv.refl ℂ Y.E)
    (∀ a : Op A, Commute (unitaryOp W) (R.right.pull (U.left.pull (X.right.pull a)))) ∧
    ∀ {D : Hilbert} (P : Split A D Y),
      (∀ a, P.left.pull a = R.right.pull (U.left.pull (X.right.pull a))) →
      ∀ (E : Submodule ℂ Y.E),
      (∀ a : Op A, (∀ v ∈ E, P.left.pull a v = v) → ∀ v ∈ E, P.left.pull a (W v) = W v) ∧
      ∀ {α ι Key : Type} [Fintype α] (C : Columns A (StationNumberLabel ι Key))
        (p : Finset ι) (S : AxisIndex α → Module.End ℂ Y.E)
        (N : Matrix (AxisIndex α) (AxisIndex ↥p) ℝ),
        StationPortAxes C P p E S (LinearIsometryEquiv.refl ℂ _) N → StationPortAxes C P p E S W N := by
  intro W
  let outside (a : Op A) := R.right.pull (U.left.pull (X.right.pull a))
  have hLocal (a : Op A) (T : Op lab.H) : Commute (J.left.pull T) (outside a) := by
    apply Commute.symm
    apply stationWaitedOutside_split lab.split J
    · intro b
      rw [← hR]
      exact (split_commute R b _).symm
    · intro b
      rw [← hX]
      exact (stationPrefixIdle_commute (swapLegs R)
        (stationPrefixIdle_commute U (split_commute X b a))).symm
  have hComm (a : Op A) : Commute (unitaryOp W) (outside a) := by
    have hFold (rows : List Row) (hRows : ∀ j ∈ rows, ∃ T : Op lab.H,
        unitaryOp (F j) = J.left.pull T) (V : Unitary Y Y)
        (hV : Commute (unitaryOp V) (outside a)) :
        Commute (unitaryOp (rows.foldl (fun v j => v.trans (F j)) V)) (outside a) := by
      induction rows generalizing V with
      | nil => exact hV
      | cons j rows ih =>
        obtain ⟨T, hT⟩ := hRows j List.mem_cons_self
        have hNext : Commute (unitaryOp (V.trans (F j))) (outside a) := by
          change Commute (unitaryOp (F j) * unitaryOp V) (outside a)
          rw [hT]
          exact (hLocal a T).mul_left hV
        exact ih (fun i hi => hRows i (List.mem_cons_of_mem j hi)) _ hNext
    exact hFold l hF _ (Commute.one_left _)
  refine ⟨hComm, ?_⟩
  intro D P hP E
  have hPull (a : Op A) : Commute (unitaryOp W) (P.left.pull a) := by
    rw [hP]
    exact hComm a
  refine ⟨?_, ?_⟩
  · intro a ha v hv
    exact (DFunLike.congr_fun (hPull a).eq v).symm.trans (congrArg W (ha v hv))
  · intro α ι Key _ C p S N hAxes
    simpa only [LinearIsometryEquiv.refl_trans] using
      hAxes.move W (fun _ _ _ => hPull _) (fun _ _ _ => hPull _)

end QG.Scalar.Measurements.Stations
