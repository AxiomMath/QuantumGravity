import QG.Scalar.Laboratory.Resets.PathResetStockPowers

/-! Physical Theorem 7 from the common opening, terminal and centred field estimates. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Witness

variable {c : Constants} {x : Realized c} {f : Factors x}

section Residual
variable {w : Field x} {l : Layout} {r : ℝ} {R : Reset l r c}

/-- All four incoming residuals on the paid family satisfy each joint
moment test, for every admissible perturbation sequence. -/
theorem PathPaidReset.residualMoments
    (P : PathPaidReset w R) (hf : Assigned x f)
    (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    {sizes : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ}
    (herr : ErrorClass sizes h b) (m : ℕ) :
    ∀ α > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < sizes n) (i : Path),
      ScalarModel.moment (S.jointEnergy c.hbar 1)
        (inFrame ((load w l r (sizes n) (h n) i).trans
          (pathResetLoadChart S w l r (sizes n) i).symm) (P.stock (sizes n) p)) (2 * (m : ℝ)) ≤
          ENNReal.ofReal ((sizes n) ^ α) :=
  pathReset_residualMoments_of_blank w S A e hc l r herr (fun n p => P.stock (sizes n) p) m
    (fun β hβ => herr.1.eventually (P.blankMoments_of_assigned hf S A e hc hS m β hβ))

end Residual

variable (hf : Assigned x f) (w : Field x) (e : Canonical.Background x)
    (kicks : NewtonKicks w e)
    (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (inverse : PathInverse x)
    (graph : ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, PathOpeningGraph w S l r)

include hf kicks hc hs hC₀ form inverse graph

/-- The first centred generator estimate on the noiseless chart pays
all signed waits, perturbations, angles and outcomes of every reset. -/
theorem gateLimits_of_openingGraph :
    ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R := by
  intro l
  filter_upwards [graph l, eventually_pathReset_opening_small e l,
    path_delta_eventually_neg x l c.gravity (path_cross_pos l)
      (path_delta_quartic_expansion x l)] with r hg hsmall hneg R
  let P := pathPaidReset hf w R S A b hc hs hC₀ form
  have loaded := P.loadedRms_of_openingGraph S A b hc hg (P.blankMoments_of_assigned hf S A b hc hs)
  exact P.gateLimit hf e kicks S A b hc hs hC₀ form hneg.ne hsmall
    (P.waitPrice_of_loadedRms inverse loaded)

/-- The two Newton tests and the centred path graph on the identical
field suffice for entanglement at the measured value c.G. -/
theorem entanglement_of_openingGraph
    (rays : ∀ p q a E, calibrationData p q a E → NewtonCalibrationTerminalRMS w e p q a E) :
    Canonical.Entanglement w c.G :=
  entanglement_of_gateLimits (newton_calibration_of_kicks_and_terminal_rms w e kicks rays)
    (gateLimits_of_openingGraph hf w e kicks S A b hc hs hC₀ form inverse graph)

end QG.Scalar.Laboratory
