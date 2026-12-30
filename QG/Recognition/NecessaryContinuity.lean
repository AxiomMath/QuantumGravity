import QG.Recognition.Uniform
import QG.ScalarModel.Recognition

/-! K1 from a limit with arbitrary isometries. The finite product hypothesis already
applies simultaneously to all dates, including repeated parameters. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology
namespace QG.Recognition
open ScalarModel

variable {H K : Hilbert} {hbar : ℝ} {d n : ℕ}

theorem adjointIso (J : Iso H K) (x : H.E) : J.toContinuousLinearMap.adjoint (J x) = x :=
  DFunLike.congr_fun J.adjoint_comp_self x

theorem includeApply (J : Iso H K) (B : Op H) (x : H.E) :
    includeOp J B (J x) = J (B x) := by
  change J (B (J.toContinuousLinearMap.adjoint (J x))) = _
  rw [adjointIso]

theorem includeBound (J : Iso H K) (B : Op H) : ‖includeOp J B‖ ≤ ‖B‖ := by
  have ha : ‖J.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact J.norm_toContinuousLinearMap_le
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖J (B (J.toContinuousLinearMap.adjoint x))‖ ≤ _
  rw [J.norm_map]
  refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [one_mul] using (ContinuousLinearMap.opNorm_le_iff zero_le_one).mp ha x

theorem waitContinuous (C : Continuum hbar) (x : C.H.E) :
    Continuous fun t => C.D.S.act (.wait t) x := by
  simp_rw [← C.time]
  exact (C.stronglyContinuous x).comp (show Continuous fun t : ℝ => (-t, (0 : Space3)) by fun_prop)

def toBounded (z : Fin d → Label) : Slot Label d n → BoundedLetter n
  | .fixed b => .fixed b
  | .disp j => .fixed (.disp (z j))
  | .wait j => .date j

theorem patternBound (D : Dynamics H hbar) (p : List (Slot Label d n)) (z : Fin d → Label)
    (t : Fin n → ℝ) : ‖boundedWord D (p.map (toBounded z)) t‖ ≤ 1 := by
  induction p with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons b p ih =>
    have hb : ‖(toBounded z b).eval D t‖ ≤ 1 := by
      cases b <;> exact LinearIsometry.norm_toContinuousLinearMap_le _
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ih)

theorem patternColumn (D : Dynamics H hbar) (p : List (Slot Label d n)) (z : Fin d → Label)
    (t : Fin n → ℝ) :
    boundedWord D (p.map (toBounded z)) t D.S.vacuum = D.S.column (fill p z t) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change (toBounded z b).eval D t (boundedWord D (p.map (toBounded z)) t D.S.vacuum) = _
    rw [ih]
    cases b <;> rfl

variable {A : Arrays hbar} {C : Continuum hbar} {J : Identifications A C}

theorem necessaryColumns (h : IsLimit A C J) (p : List (Slot Label d n)) (z : Fin d → Label)
    {T : Set (Fin n → ℝ)} (hT : IsCompact T) :
    TendstoUniformlyOn (fun i t => J i ((A.osc i).dyn.S.column (fill p z t)))
      (fun t => C.D.S.column (fill p z t)) A.grid.tail T := by
  let w := p.map (toBounded z)
  have he := (h.products n w T hT).1 C.D.S.vacuum
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp h.grounds (ε / 2) (by positivity)] with i hi hv t ht
  let B := boundedWord (A.osc i).dyn w t
  let M := includeOp (J i) B
  have hb : ‖M‖ ≤ 1 := (includeBound _ _).trans (patternBound _ p z t)
  have hw := hi t ht
  rw [dist_zero_left] at hw
  change ‖M C.D.S.vacuum - boundedWord C.D w t C.D.S.vacuum‖ < ε / 2 at hw
  rw [← patternColumn (A.osc i).dyn p z t, ← patternColumn C.D p z t, ← includeApply]
  refine lt_of_le_of_lt (dist_triangle _ (M C.D.S.vacuum) _) ?_
  have hm := (ContinuousLinearMap.opNorm_le_iff zero_le_one).mp hb
    (C.D.S.vacuum - J i (A.osc i).dyn.S.vacuum)
  rw [map_sub, one_mul] at hm
  rw [dist_comm, dist_eq_norm] at hv
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  exact lt_of_lt_of_le (add_lt_add hw (hm.trans_lt hv)) (by linarith)

theorem necessaryK1 (h : IsLimit A C J) : K1 A.net C.kernel := by
  have cont {d n : ℕ} (p : List (Slot Label d n)) (z : Fin d → Label) :
      Continuous fun t => C.D.S.column (fill p z t) :=
    (patternContinuous C.D.S C.strong (waitContinuous C) p).comp
      (show Continuous (fun t : Fin n → ℝ => (z, t)) by fun_prop)
  constructor
  · intro d n p q z T hT
    have hcol (r : List (Slot Label d n)) := necessaryColumns h r z hT
    apply compactUniform hT ((cont p z).inner (cont q z)).continuousOn
    intro t ht
    have hp := moving (hcol p) (cont p z).continuousOn ht
    have hq := moving (hcol q) (cont q z).continuousOn ht
    have hinner := hp.inner (𝕜 := ℂ) hq
    simp only [LinearIsometry.inner_map_map] at hinner
    exact hinner
  · intro d n p q
    exact (patternContinuous C.D.S C.strong (waitContinuous C) p).inner
      (patternContinuous C.D.S C.strong (waitContinuous C) q)

end QG.Recognition
