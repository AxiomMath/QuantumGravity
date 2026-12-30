import QG.Scalar.Dynamics.Einstein.Opening.OpeningGradient
import QG.Scalar.Dynamics.Einstein.Opening.OpeningJoint
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFit
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleBand

/-! `sp:II:relative`. A single fitted particle displacement and the regular image of the
sheared vacuum suffice for both opening intervals. The clock reading on the larger interval
is at unit scale. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} {f : Factors x}
    {win : Canonical.RadialDelay.Windows}

/-- The regular comparison is needed in norm only on the quadratic
image of the vacuum. The high gradient is sampled on the radial
segment ending at that same particle centre. -/
def RegularOpening (f : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (win : Canonical.RadialDelay.Windows) : Prop :=
  ∀ (m : ℕ) (z : Fin m → Label) (L b : ℕ → ℝ) (u : ℕ → Label),
    Tendsto L atTop atTop → ∀ hl : ∀ n, 0 < L n, Tendsto b atTop (𝓝 0) →
    (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧
      0 < b n ∧ smallData x.Q.cutoff.chart.radius (b n • u n)) →
    let y := fun n => energyData c (b n • u n)
    ∃ (p : ℕ → Amp) (a : ℕ → ℝ → ℝ) (g : ℕ → ℝ → Amp),
      OpeningRotation A hl b u p ∧ OpeningGradient b p a g ∧
      (∀ d > (0 : ℝ), ∃ v : ℕ → x.H.E, JointColumn (S.jointEnergy c.hbar 1) L v ∧
        ∀ᶠ n in atTop, ‖regularChange f A S (hl n) (y n) (p n)
          ((responseLargeKickQuadratic A (hl n) (toAmp c (y n))).action S B (-1/c.hbar) S.vac) -
            v n‖ ≤ L n ^ (-d)) ∧
      ∀ ρ > (0 : ℝ), ∃ k, ∀ᶠ n in atTop, openingRadius win ρ (L n) < b n →
        BroadTimeBand f S (L n) 1 (p n) (g n 1) (a n 1) k

theorem RegularOpening.fit (h : RegularOpening f A S B win)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular) :
    OpeningFit w e f S win := by
  intro m z L b u hL hl hb hu v
  have hU (n : ℕ) : u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n :=
    ⟨(hu n).1,(hu n).2.1,(hu n).2.2.1⟩
  have hPos (n : ℕ) := (hU n).2.2
  obtain ⟨p,a,g,hRot,hGrad,hVac,hTime⟩ := h m z L b u hL hl hb hu
  have hy := fittedCentre_opening c z hL hb (fun n => ⟨(hu n).1,(hu n).2.1⟩)
  have hClose := hRot.close z hb hU
  obtain ⟨hp,K,_,hAmp⟩ := hRot.fitted z hL hb hU
  have hColumn : JointColumn x.F.energy L
      (fun n => (fittedFrame f S (L n) 1 (p n)).symm (v n)) :=
    opening_unplaced_joint w hx hF hf hReg hL hl hy hp hVac
  constructor
  · refine ⟨p,1,fun _ => K,zero_lt_one,?_,hp.smooth,hClose,
      hAmp.mono (fun n hn _ => ⟨hp.valid n,hn⟩),hColumn.restrict_ite _⟩
    intro ε hε
    simpa only [zero_add,Function.comp_def] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |K|
  · intro ρ hρ
    obtain ⟨hX,hSize⟩ := hGrad.size hL hb hPos hp
    have hOrd := hColumn
    rw [hF] at hOrd
    obtain ⟨P,hP,hRaw⟩ := particle_column_of_broad_band f S (u := v)
      (R := fun n => openingRadius win ρ (L n) < b n)
      (a := fun n => a n 1) (grad := fun n => g n 1) hL hp (hX.mono fun _ hn _ => hn)
      hSize hOrd (hTime ρ hρ)
    refine ⟨p,fun n => g n 1,fun n t => a n (t / b n),P,hP,?_,?_⟩
    · filter_upwards [hRaw] with n hn hLarge
      rw [div_self (hPos n).ne']
      exact hn hLarge
    · intro δ hδ
      filter_upwards [hGrad.fit e z hb hU hp.smooth (hClose 0) δ hδ] with n hn _
      exact ⟨(congrArg (a n) (zero_div _)).trans hn.1,hn.2⟩

end QG.Scalar.Dynamics.Einstein
