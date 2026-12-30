import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlatNear
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFlatLocal
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourComparison

/-! Motion by one local colour in the lower-clock regime. The
signed equation keeps the comparison contacts at the meeting ray. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Interval ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {j : ℕ → ℕ} {b : Bool} {t : ℝ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

local notation "CoreEnd" => Module.End ℂ EnergyCore

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {y g : ℕ → ℝ → Amp} {α θ : ℕ → ℝ → ℝ} {V : ℕ → ℝ → Auto}

/-- Both smallness conditions hold at arbitrary moving dates. -/
def BroadFlatArc (c : Constants) (W : Windows) (L : ℕ → ℝ)
    (t : ℝ) (y : ℕ → ℝ → Amp) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 t) →
    BroadFlat c W (L ∘ φ) (fun n => y (φ n) (s n))

theorem BroadFlatArc.comp (h : BroadFlatArc c W₀ L t y) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : BroadFlatArc c W₀ (L ∘ φ) t (y ∘ φ) :=
  fun ψ hψ => h (φ ∘ ψ) (hφ.comp hψ)

private theorem broad_flat_uniform {v : ℕ → EnergyCore}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hjL : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadColourLabels c W₀ L t y) (hV : BroadColourTransport c L t V)
    (hFlat : BroadFlatArc c W₀ L t y)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ p : ℝ × EnergyCore,
      (p.1 ∈ uIcc 0 t ∧ V n p.1 (v n).1 = p.2.1) →
      p.2.1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n p.1))) (b : Bool)
        (α : ℝ) (g : Amp) (Q : CoreEnd) (v' : completedHilbert.E),
        BroadQuadratic cube Z.window δ a (j n) b hl hf α g Q →
        BroadColourDerivative (F b) (L n) Q p.2 v' →
      ∀ G : BroadRawGroup Y false b 0,
        let f := broadLabel c (L n) (y n) p.1
        BroadColourResidual c G.generator (L n) f g (α - (pairAmp f g).im) p.2.1 v'
          (|(-1/c.hbar : ℝ)| * (2*(L n^(-93/100:ℝ)*R n^(3/2:ℝ)*(L n^ξ*D n)))) := by
  apply broad_uniform
  intro φ hφ p hp
  let s := fun n => (p n).1
  let u := fun n => (p n).2
  have hs (n : ℕ) : s n ∈ uIcc 0 t := (hp n).1
  obtain ⟨hy',hI,hw⟩ := hy φ hφ s hs
  have hIn := BroadInputs.transport (hL.comp hφ) (h.comp hφ) (hV φ hφ s hs) hξ
  have hv : (fun n => V (φ n) (s n) (v (φ n)).1) = (fun n => (u n).1) :=
    funext fun n => (hp n).2
  change BroadInputs (base c) (L ∘ φ) (R ∘ φ) (fun n => L (φ n)^ξ * D (φ n))
    (fun n => V (φ n) (s n) (v (φ n)).1) at hIn
  rw [hv] at hIn
  have hNear := BroadInputs.flatNearSum Y (v := u) (hL.comp hφ) (hj.comp hφ) hδ ha
    hy' hI (hFlat φ hφ s hs) hIn
  have hLocal := BroadInputs.flatLocal_of_near Y hF (v := u) (hL.comp hφ) hδ ha
    hy' hI hw hIn (hφ.eventually hjL) hNear
  filter_upwards [hLocal] with n localBound
  intro hN hl hf b α g Q v' hQ hd G f
  obtain ⟨_,P,hP,hLine⟩ := hQ
  obtain ⟨z,hz,hd⟩ := hd
  obtain ⟨x,w,hx,hw',hBound⟩ := localBound hN hl hf b P hP G
  rw [graphUnique hw' hz] at hBound
  let S := completedSectors.scaling (L (φ n))
  let U := (completedSectors.displacement f).trans S
  obtain ⟨A,w,hA,hw,hLine⟩ := hLine.2 (u n)
  have hE := movingCorePower_graph (completedSectors.fock c.hbar).energy 1 (u n)
  rw [Nat.cast_one] at hE
  refine ⟨A,_,w,U.symm x,hA,hE,hw,?_,broad_contact_drift S U hBound hd hLine rfl⟩
  change Graph G.generator.operator _ (U (U.symm x))
  rwa [U.apply_symm_apply]

/-- One phase and leading motion work for all input radii of the inner colour. -/
theorem broad_flat_leading (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hjL : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadColourLabels c W₀ L t y) (hV : BroadColourTransport c L t V)
    (hFlat : BroadFlatArc c W₀ L t y)
    (hSol : ∀ᶠ n in atTop,
      BroadColourCentre cube Z.window δ a (j n) b (L n) t (y n) (g n) (α n) ∧
      BroadLeadingColour cube Z.window δ a (j n) b (L n) t (F b) (y n) (g n) (α n) (V n))
    (G : BroadRawGroup Y false b 0) :
    BroadTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
      (fun n => broadLabel c (L n) (y n) t)
      (fun _ => G.flow ((-1/c.hbar)*t)) := by
  choose! θ hθ using fun n (h : BroadColourCentre cube Z.window δ a (j n) b (L n) t
    (y n) (g n) (α n)) => h.phase
  have hPhase := hSol.mono fun n h => hθ n h.1
  refine ⟨fun n => broadPhased (V n t) (θ n t),?_⟩
  apply broad_comparison_joint hL (hV.exit θ)
  intro φ hφ R D v hIn hCount _ ξ hξ
  have hScale := hL.comp hφ
  have hU := broad_flat_uniform Y (v := v) hF hScale (hj.comp hφ)
    (hφ.eventually hjL) hδ ha (hy.comp hφ) (hV.comp hφ) (hFlat.comp hφ) hIn (half_pos hξ)
  filter_upwards [hφ.eventually hSol,hφ.eventually hPhase,hU,hIn.1,
    hScale.eventually (broad_drift_price t (-1/c.hbar) hξ)]
    with n hSol hPhase uniform hR hPrice
  obtain ⟨hCentre,hLead⟩ := hSol
  refine le_trans ?_ (hPrice (zero_le_one.trans hR.1) ((norm_nonneg _).trans hR.2.2))
  apply hLead.bound hCentre hPhase G.stone (hCount n)
  intro s hs u hInput hN hl hf Q v' hQ hd
  exact uniform (s,u) ⟨hs,hInput⟩ hN hl hf b (α (φ n) s) (g (φ n) s) Q v' hQ hd G

end QG.Scalar.Dynamics.Radiation
