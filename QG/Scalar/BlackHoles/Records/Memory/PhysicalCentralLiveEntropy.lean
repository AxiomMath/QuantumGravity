import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCoherentLimit
import QG.Scalar.BlackHoles.Records.Memory.SpectralPeakEntropy

/-! The physical live entropy comparison on one draw for a finite family. -/

noncomputable section
open Filter Set
open scoped Classical ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}

theorem probabilityOf_and_lower {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (P Q : Ω → Prop) {a b : ℝ}
    (hp : 1 - a ≤ probabilityOf P) (hq : 1 - b ≤ probabilityOf Q) :
    1 - (a + b) ≤ probabilityOf (fun z => P z ∧ Q z) := by
  let good (i : Bool) := if i then P else Q
  let fail (i : Bool) := if i then a else b
  have h := probabilityOf_forall_fintype_lower good fail (ε := a + b)
    (fun i => by
      rw [probabilityOf_compl]
      cases i <;> simp only [good, fail, ite_true, Bool.false_eq_true, ite_false] <;> linarith)
    (by simp [fail])
  exact h.trans (probabilityOf_mono fun z hz => ⟨hz true, hz false⟩)

set_option maxHeartbeats 1000000 in
/-- Retained Born mass and retained entropy concentrate jointly. The physical
density on a charged run then compares to the numerical score at every
eligible cut. The finite failure budget counts inputs and the two comparisons. -/
theorem eventually_centralLiveEntropy_event (U : Refinement) {M₀ B₀ tol fail : ℝ}
    (hM : d.θ ≤ M₀) (hB : 0 < B₀) (htol : 0 < tol) (hfail : 0 < fail) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (h : R ≥ A.first) (ε C δ : ℝ) (Q : Plan M A i h d ε C δ),
        Q.uniform U → ε ≤ 1 / 8 → massLevel d R Q.start / R ≤ M₀ →
        (Q.timing.rounds : ℝ) ≤ B₀ * R ^ 2 →
        ∀ {k : ℕ}, k ≤ Q.timing.slots * Q.timing.rounds →
          thermalPrefixDate Q.timing k ≤ Q.timing.endDate →
          ∀ {I : Type} [Fintype I] (v : I → Fin 3 → Letters.E)
            (hv : ∀ a, ‖centralIdleVector (v a)‖ = 1),
            let spectrum (a : I) :=
              (Matrix.posSemidef_conjTranspose_mul_self (centralInputMatrix Q (v a))).isHermitian.eigenvalues
            1 - (Fintype.card I : ℝ) * fail ≤
              probabilityOf (fun r : Q.Settings => ∀ a (ρ : State Letters),
                Reduced (idleSplit (Fin 3) (Fin 3)).left.pull
                  (Density.pure (centralIdleVector (v a)) (hv a)) ρ →
                ∀ (V : Run Q r), V.charge ε →
                  ∃ ν : State Q.tape.H, Reduced V.read.record.pull ρ ν ∧
                    ∀ y ∈ Icc 120 V.read.last, measuredPrefixLength Q.route y ≤ k →
                      ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
                        |H / R ^ 2 - thermalPeakNumericalEntropy Q.timing
                          (measuredPrefixLength Q.route y) (spectrum a) / R ^ 2| ≤ tol) := by
  have hθ := d.positive.2.2.2.1.1
  obtain ⟨K, hK, hscore⟩ := thermalPeakRetainedEntropy_eventually_allPrefixes_spectral (F := F)
    hM hB (half_pos hθ) (half_lt_self hθ)
  filter_upwards [hscore (fail / 2) (half_pos hfail),
    retainedMeasuredEntropy_loss_eventually (F := F) hM hB (half_pos hfail),
    eventually_run_centralCoherentCutEntropy_retained (M := M) (A := A) (i := i) U
      (hθ.le.trans hM) (show (0 : ℝ) < 1 by norm_num), eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop ((1 + K) / tol)] with R hscore hborn hmeasured hR hlarge
  intro h ε C δ Q hU hε hstart hround k hk hdate I _ v hv spectrum
  let _ := draw_nonempty Q.timing
  let τ : Path Q.timing := fun _ => 0
  let X (a : I) := centralInputMatrix Q (v a)
  let W (r : Q.Settings) (a : I) (m : ℕ) :=
    selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m (X a)
  let goodScore (a : I) (r : Q.Settings) :=
    ∀ m ≤ k, ∃ hp : 0 < ((W r a m)ᴴ * W r a m).trace.re,
      |thermalPeakRetainedEntropy Q.timing m τ r (X a) hp -
        thermalPeakNumericalEntropy Q.timing m (spectrum a)| ≤ K * (1 + Real.log R)
  let goodBorn (a : I) (r : Q.Settings) :=
    ∀ m ≤ k, 0 < ((W r a m)ᴴ * W r a m).trace.re ∧
      1 - ((W r a m)ᴴ * W r a m).trace.re ≤ R ^ (-3 / 2 : ℝ)
  have hgood (a : I) :
      1 - fail ≤ probabilityOf (fun r => goodScore a r ∧ goodBorn a r) := by
    rw [show fail = fail / 2 + fail / 2 by ring]
    exact probabilityOf_and_lower (goodScore a) (goodBorn a)
      (hscore Q.timing hstart hround hk hdate τ (X a) (centralInputMatrix_trace Q (v a) (hv a)))
      (hborn Q.timing hstart hround hk hdate τ (X a) (centralInputMatrix_trace Q (v a) (hv a)))
  refine (probabilityOf_forall_fintype_lower
    (fun a r => goodScore a r ∧ goodBorn a r) (fun _ => fail) (fun a => ?_) (by simp)).trans
    (probabilityOf_mono ?_)
  · rw [probabilityOf_compl]
    linarith only [hgood a]
  intro r hr a ρ hρ V hc
  let Y := {y ∈ Icc 120 V.read.last | measuredPrefixLength Q.route y ≤ k}
  have hY : ∀ y ∈ Y, 120 ≤ y ∧ y ≤ V.read.last ∧ measuredPrefixLength Q.route y ≤ k :=
    fun _ hy => ⟨hy.1.1, hy.1.2, hy.2⟩
  obtain ⟨ν, hν, hout⟩ := hmeasured h ε C δ Q hU hε hstart ρ (v a) (hv a) hρ r V hc Y k hY hk τ
    (fun m hm => ((hr a).2 m hm).2)
  refine ⟨ν, hν, fun y hy hm => ?_⟩
  let m := measuredPrefixLength Q.route y
  obtain ⟨hp, H, hH, hHp⟩ := hout y ⟨hy, hm⟩
  obtain ⟨_, hscore⟩ := (hr a).1 m hm
  have hsum : |H - thermalPeakNumericalEntropy Q.timing m (spectrum a)| ≤
      (1 + K) * R := by
    have hlog := Real.log_le_sub_one_of_pos hR
    have hscore' := hscore.trans (mul_le_mul_of_nonneg_left
      (show 1 + Real.log R ≤ R by linarith only [hlog]) hK)
    have heq : H - thermalPeakNumericalEntropy Q.timing m (spectrum a) =
        (H - thermalPeakRetainedEntropy Q.timing m τ r (X a) hp) +
          (thermalPeakRetainedEntropy Q.timing m τ r (X a) hp -
            thermalPeakNumericalEntropy Q.timing m (spectrum a)) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ 1 * R + K * R := add_le_add hHp hscore'
      _ = _ := by ring
  refine ⟨H, hH, ?_⟩
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hR)]
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  refine hsum.trans ?_
  have hl := (div_le_iff₀ htol).mp hlarge
  nlinarith only [mul_le_mul_of_nonneg_right hl hR.le]

end QG.Scalar.Records
