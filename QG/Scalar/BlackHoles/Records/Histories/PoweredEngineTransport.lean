import QG.Canonical.BlackHoles.EngineFrame
import QG.Scalar.Integration.Charts.End
import QG.Scalar.BlackHoles.Records.Histories.BareCarrier
import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork

/-! The installed end frame and signed bills of the loaded and armed-blank runs. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open Canonical.BH.Driven

open private liftLeft liftLeft_pair from QG.Scalar.BlackHoles.Records.Histories.BareCarrier

section Engine

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The end unitary acts through the installed equipment split and then the engine split. -/
def installedEngineFrame (Y : Engine E) (U : Unitary x.H x.H) : EngineFrame Y U where
  kit := liftLeft E.kit.split U
  engine := liftLeft Y.parts (liftLeft E.kit.split U)
  kitPair := liftLeft_pair E.kit.split U
  enginePair := liftLeft_pair Y.parts (liftLeft E.kit.split U)

private theorem variation_le_integral_abs_deriv {f : ℝ → ℝ} {T : ℝ}
    (hf : Differentiable ℝ f) (hd : Continuous (deriv f)) (hT : 0 ≤ T) :
    eVariationOn f (Icc 0 T) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..T, |deriv f t|) := by
  let G (t : ℝ) := ∫ q in (0 : ℝ)..t, |deriv f q|
  have hG (s t : ℝ) : G t - G s = ∫ q in s..t, |deriv f q| := by
    dsimp only [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hd.abs.intervalIntegrable 0 s) (hd.abs.intervalIntegrable s t), add_sub_cancel_left]
  have hmono : Monotone G := by
    intro s t hst
    apply sub_nonneg.mp
    rw [hG]
    exact intervalIntegral.integral_nonneg hst (fun t _ => abs_nonneg _)
  have hdist (s t : ℝ) (hst : s ≤ t) : edist (f t) (f s) ≤ edist (G t) (G s) := by
    simp only [edist_dist, Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono hst)), hG,
      ← intervalIntegral.integral_deriv_eq_sub (fun q _ => hf q)
        (hd.intervalIntegrable s t)]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs hst)
  calc
    eVariationOn f (Icc 0 T) ≤ eVariationOn G (Icc 0 T) := by
      unfold eVariationOn
      apply iSup_le
      rintro ⟨n, u, hu, hmem⟩
      exact (Finset.sum_le_sum fun i _ => hdist _ _ (hu (Nat.le_succ i))).trans
        (eVariationOn.sum_le (f := G) (n := n) hu hmem)
    _ = ENNReal.ofReal (∫ t in (0 : ℝ)..T, |deriv f t|) := by
      simpa only [inter_self, hG] using
        (hmono.monotoneOn (Icc 0 T)).eVariationOn_eq
          (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)

/-- The full variation of the dial reading is bounded by its absolute derivative integral. -/
theorem autonomous_eVariationOn_le (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (hw : Graph Y.total.operator (Y.atTime 0 v) w) (hstop : 0 ≤ Y.stop) :
    eVariationOn (Y.energyRead v) (Icc 0 Y.stop) ≤ ENNReal.ofReal (poweredVariation Y v) :=
  variation_le_integral_abs_deriv
    (fun t => (autonomous_clock_hasDerivAt Y v hw t).differentiableAt)
    (autonomous_clock_deriv_continuous Y v hw) hstop

/-- A total entrance graph supplies the signed bill and finite dial variation at every setting. -/
theorem autonomous_engineBill_of_graph (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (hw : Graph Y.total.operator (Y.atTime 0 v) w) (hstop : 0 ≤ Y.stop) :
    EngineBill Y v :=
  ⟨fun t _ => (poweredBalance Y v t hw).2,
    ((autonomous_eVariationOn_le Y v hw hstop).trans_lt ENNReal.ofReal_lt_top).ne⟩

private theorem total_graph_of_bare_entrance (Y : Engine E) (v : x.H.E) {w : Y.H.E}
    (hw : Graph Y.base.operator (Y.parts.pair (E.install v) Y.dial.state) w) :
    ∃ z, Graph Y.total.operator (Y.atTime 0 v) z := by
  rw [poweredStart, Y.independent]
  let z := Y.parts.pair (E.install v) Y.dial.state
  refine ⟨w + Y.parts.right.pull (tick Y.dial) z + Y.control z, (Y.aut _ _).mpr ?_⟩
  change Graph Y.base.operator z
    (w + Y.parts.right.pull (tick Y.dial) z + Y.control z -
      Y.parts.right.pull (tick Y.dial) z - Y.control z)
  convert hw using 1
  abel

end Engine

variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : Canonical.BH.System w f J F} {i : Bool} {R : ℝ}
variable {d : Mesh} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {O : Canonical.BH.Occupation B} {h : R ≥ O.first}
variable {ε C δ : ℝ} {Q : Plan M O i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r)

private theorem loaded_graph_of_basis
    (hbasis : ∀ j : Fin 3, ∃ y, Graph V.engine.total.operator (V.state (ket j) 0) y)
    (u : Letters.E) : ∃ y, Graph V.engine.total.operator (V.state u 0) y := by
  let I : Iso Letters V.engine.H := (V.engine.atTime 0).comp Q.incoming
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  have hd : I u ∈ V.engine.total.operator.domain := by
    rw [← b.sum_repr u, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact V.engine.total.operator.domain.smul_mem _ (hbasis j).choose_spec.choose
  exact ⟨V.engine.total.operator.toFun ⟨I u, hd⟩, hd, rfl⟩

/-- Entrance graphs on the loaded basis and the separate armed blank suffice
for the signed bills, the successful-run cap, and the installed end frame. -/
theorem engineTransport_of_graphs
    (hbasis : ∀ j : Fin 3, ∃ y, Graph V.engine.total.operator (V.state (ket j) 0) y)
    (hblank : ∃ y, Graph V.engine.total.operator (V.engine.atTime 0 x.o) y) :
    EngineTransport V := by
  obtain ⟨_, hb⟩ := hblank
  have hstop := engineStop_nonneg V
  refine ⟨⟨fun u _ => ?_, (poweredBalance V.engine x.o 0 hb).1⟩,
    fun u _ => ?_, autonomous_engineBill_of_graph V.engine x.o hb hstop, ?_, ?_⟩
  · obtain ⟨_, hu⟩ := loaded_graph_of_basis V hbasis u
    exact (poweredBalance V.engine (Q.incoming u) 0 hu).1
  · obtain ⟨_, hu⟩ := loaded_graph_of_basis V hbasis u
    exact autonomous_engineBill_of_graph V.engine (Q.incoming u) hu hstop
  · intro hc u hu
    obtain ⟨_, hg⟩ := loaded_graph_of_basis V hbasis u
    exact (autonomous_eVariationOn_le V.engine (Q.incoming u) hg hstop).trans
      (ENNReal.ofReal_le_ofReal (poweredLoadedWork V hc u hu).2.2)
  · intro a g
    dsimp only
    refine ⟨fun t v => ?_, QG.Scalar.Integration.endVacuum x a g, ⟨installedEngineFrame V.engine _⟩⟩
    rw [Realized.wait, ← x.C.time]
    exact QG.Scalar.Integration.endTranslation x a g (-t, 0) v

/-- The bare graphs must be those of the actual placed inputs with the
prepared dial, including the armed blank. No success premise is needed for
either signed bill. -/
theorem engineTransport_of_bare_entrances
    (hbasis : ∀ j : Fin 3, ∃ y, Graph V.engine.base.operator
      (V.engine.parts.pair (Q.base.install (Q.incoming (ket j))) V.engine.dial.state) y)
    (hblank : ∃ y, Graph V.engine.base.operator
      (V.engine.parts.pair (Q.base.install x.o) V.engine.dial.state) y) :
    EngineTransport V := by
  apply engineTransport_of_graphs V
  · intro j
    obtain ⟨_, hj⟩ := hbasis j
    exact total_graph_of_bare_entrance V.engine (Q.incoming (ket j)) hj
  · obtain ⟨_, hb⟩ := hblank
    exact total_graph_of_bare_entrance V.engine x.o hb

end QG.Scalar.Records
