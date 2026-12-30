import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralAnchorBorn
import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralPostLive

/-! A compact live anchor controls the measured post-live entropy on one
installed draw for a finite family of input purifications. -/

noncomputable section
open Filter
open scoped Classical ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}

/-- On the finite uniform settings law, the tail bound holds simultaneously
for the supplied admitted purifications and all later physical cuts.
The anchor conditions are deterministic and there is no count of cuts
in the event's failure budget. -/
theorem eventually_centralPostLive_event (U : Refinement)
    {x₀ x₁ M₀ B₀ μ η margin q tol : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM : d.θ ≤ M₀) (hB : 0 < B₀)
    (hμ : 0 ≤ μ) (hη : 0 < η) (hmargin : η < margin) (hq : 0 < q) (htol : 0 < tol) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (h : R ≥ A.first) (ε C δ : ℝ) (Q : Plan M A i h d ε C δ),
        Q.uniform U → ε ≤ 1 / 8 → massLevel d R Q.start / R ≤ M₀ →
        (Q.timing.rounds : ℝ) ≤ B₀ * R ^ 2 →
        ∀ {k : ℕ}, k ≤ Q.timing.slots * Q.timing.rounds →
          thermalPrefixDate Q.timing k ≤ Q.timing.endDate →
          x₁ ≤ Q.timing.flow (thermalPrefixDate Q.timing k) →
          Q.timing.flow (thermalPrefixDate Q.timing k) ≤ μ - margin →
          ∀ {I : Type} [Fintype I] (v : I → Fin 3 → Letters.E)
            (hv : ∀ a, ‖centralIdleVector (v a)‖ = 1),
            1 - (Fintype.card I : ℝ) * (η / q) ≤
              probabilityOf (fun r : Q.Settings => ∀ a (ρ : State Letters),
                Reduced (idleSplit (Fin 3) (Fin 3)).left.pull
                  (Density.pure (centralIdleVector (v a)) (hv a)) ρ →
                ∀ (V : Run Q r), V.charge ε →
                  ∀ (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
                    ∀ y ∈ Set.Icc 120 V.read.last, k ≤ measuredPrefixLength Q.route y →
                      ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
                        H / R ^ 2 ≤ d.rate * μ ^ 2 + q * (d.rate * M₀ ^ 2) + tol) := by
  have hM₀ : 0 ≤ M₀ := d.positive.2.2.2.1.1.le.trans hM
  filter_upwards [eventually_centralPostLive_anchorBorn (F := F) hx₀ hx₁ hM hB hη,
    eventually_run_centralCoherentCutEntropy_postLive (M := M) (A := A) (i := i) U hM₀ hμ
      (q₀ := q) htol,
    eventually_ge_atTop (max 1 (d.δ / (margin - η)))] with R hanchor htail hR
  intro h ε C δ Q hU hε hstart hround k hk hdate hx hupper I _ v hv
  obtain ⟨cap, hcap, _, hborn⟩ := hanchor Q.timing hstart hround hk hdate hx
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₂ : 0 < R ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hR₁)
  have hdiff := sub_pos.mpr hmargin
  have hd : d.δ / R ^ 2 ≤ margin - η := by
    apply (div_le_iff₀ hR₂).mpr
    calc
      d.δ ≤ R * (margin - η) :=
        (div_le_iff₀ hdiff).mp ((le_max_right _ _).trans hR)
      _ ≤ (margin - η) * R ^ 2 := by
        rw [mul_comm R]
        apply mul_le_mul_of_nonneg_left _ hdiff.le
        simpa only [pow_two] using le_mul_of_one_le_right
          (zero_le_one.trans hR₁) hR₁
  have hcap' : massLevel d R cap / R ≤ μ := by
    linarith only [hcap, hupper, hd]
  let X (a : I) := centralInputMatrix Q (v a)
  have hPSD (a : I) : (X a * (X a)ᴴ).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose _
  have htrace (a : I) : (X a * (X a)ᴴ).trace = 1 :=
    (Matrix.trace_mul_comm _ _).trans (centralInputMatrix_trace Q (v a) (hv a))
  refine (hborn (fun a => X a * (X a)ᴴ) hPSD htrace hq).trans (probabilityOf_mono ?_)
  intro r hr a ρ hρ V hcharge ν hν y hy hky
  exact htail h ε C δ Q hU hε hstart ρ (v a) (hv a) hρ r V hcharge ν hν k cap
    hcap' (hr a) y hy hky

end QG.Scalar.Records
