import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullHighIntegral
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullLowLeakage

/-! The exact complement of the doubly capped lower radial input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private closing_full_radial_integral closing_radial_source_continuous from
  QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullHighIntegral
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c} {factors : Factors x}

/-- Subtract exactly the low incident, low output column used by the lower primitive. -/
def closingRadialComplement (V : Unitary x.H x.H) (d b₀ : ℝ) : Op x.H :=
  let E := x.F.energy
  unitaryOp V - (E.P (Iic b₀)).comp ((unitaryOp V).comp (E.P (Iic d)))

/-- The complement contains the entire high incident column and the
strict output leakage from the low incident column. -/
theorem rareReturn_closing_radial_complement_eq (V : Unitary x.H x.H) (d b₀ : ℝ) (u : x.H.E) :
    let E := x.F.energy
    closingRadialComplement V d b₀ u =
      V (E.P (Ioi d) u) + E.P (Ioi b₀) (V (E.P (Iic d) u)) := by
  intro E
  have hd : E.P (Iic d) u + E.P (Ioi d) u = u := by
    simpa only [compl_Iic] using response_projection_complement (x := x) (Iic d) measurableSet_Iic u
  have hb : E.P (Iic b₀) (V (E.P (Iic d) u)) + E.P (Ioi b₀) (V (E.P (Iic d) u)) =
      V (E.P (Iic d) u) := by
    simpa only [compl_Iic] using
      response_projection_complement (x := x) (Iic b₀) measurableSet_Iic (V (E.P (Iic d) u))
  have h := congrArg V hd
  rw [map_add] at h
  change V u - E.P (Iic b₀) (V (E.P (Iic d) u)) = _
  rw [← h]
  calc
    _ = (E.P (Iic b₀) (V (E.P (Iic d) u)) + E.P (Ioi b₀) (V (E.P (Iic d) u))) +
          V (E.P (Ioi d) u) - E.P (Iic b₀) (V (E.P (Iic d) u)) := by
      conv_rhs => arg 1; arg 1; rw [hb]
    _ = _ := by abel

set_option maxHeartbeats 1600000 in
/-- All radial input omitted by the checked lower primitive gives a rapid
signed primitive in every fixed carried energy graph. -/
theorem rareReturn_closing_full_radial_complement_integral {n : ℕ}
    (C : WickVertexCubeFamily n) (ramp : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows n c) (hw : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (hfactors : Assigned x factors) (w : Field x) (shear : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar)
    (Z P O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hO : GraphControl x.F.energy O)
    (hV : GraphControl x.F.energy ((P.trans Z).trans O))
    (hR : GraphControl x.F.energy factors.radial)
    {δ M N b₀ dMax : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb₀ : 0 < b₀) (hMax : 0 < dMax)
    (hPrefix : ∀ v, boundedEnergy x dMax v → P v = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧ ∀ m j : ℕ,
      ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
        ∀ (B : WhiteBasis), x.θ.boundary = shear.boundary S B →
        ∀ {f : Amp}, Amplitude f →
        (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => shear.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ b T : ℝ, L*b^2 ≤ min 1 (d/(2*(1+c.hbar*M*N^2))) →
            let E := x.F.energy
            let R := factors.radial
            let Hₚ : Spectrum x.H := (Witness.carriedPVM R.symm E).spectral
            let t := L*T
            let u := shear.W S B ((b : ℂ) • g) S.vac
            let v (s : ℝ) := closingRadialComplement ((P.trans Z).trans O) d b₀ (x.F.free s u)
            let D := (x.F.scaling L).symm
            let U := x.J.trans x.energyMap
            let q := freeFlight t g
            let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
            ∃ y k : ℝ → x.H.E, Continuous k ∧
              let source (s : ℝ) := D (x.F.free (t-s) (R (k s)))
              Continuous source ∧
              (∀ s, Graph E.operator (v s) (y s) ∧
                Graph Hₚ.operator (v s) (y s+k s) ∧
                E.graphBound m (Q (source s)) (G L/L^(j+1)*|b|)) ∧
              E.graphBound m (Q (∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • source s)))
                ((|T|/c.hbar)*(G L/L^j*|b|)) := by
  obtain ⟨d,hd,hdb,hdMax,hLeak⟩ := rareReturn_closing_full_low_leakage
    C ramp hρ hρ₀ hρ₁ windows hw hcap S hF Z P O hZ hO shear hδ hM hN hb₀ hMax hPrefix hOuter
  refine ⟨d,hd,hdb,hdMax,fun m j => ?_⟩
  let V := (P.trans Z).trans O
  let E := x.F.energy
  apply closing_full_radial_integral hfactors shear S hF (closingRadialComplement V d b₀)
    hR m j hδ hM hN
  intro p hp n
  obtain ⟨k,K,hK,hMap⟩ := rareReturn_closing_radial_projected_input V hV MeasurableSet.univ hp
  obtain ⟨G,hG,hTail⟩ := rareReturn_closing_full_high_tail hfactors w shear S hF k n hδ hM hN hd
  obtain ⟨F,hFsub,_,hLeak⟩ := hLeak hp n
  refine ⟨fun L => K*G L+F L,freePrice_add
    (radialSubpower_mul (radialSubpower_const _) hG) hFsub,?_⟩
  filter_upwards [hTail,hLeak] with L hTail hLeak
  intro B hx f hf hBand hfN g opening hOpen b hb u s
  obtain ⟨z,hz,hzN⟩ := hTail B hx hf hBand hfN hOpen hb s
  obtain ⟨y,hy,hyN⟩ := hMap hz
  obtain ⟨a,ha,haN⟩ := hLeak B hf hBand hfN hOpen b s
  rw [rareReturn_closing_radial_complement_eq]
  have hy' : Graph (E.power p) (V (E.P (Ioi d) (x.F.free s u))) y := by
    have hInd : ind (univ : Set ℝ) = (1 : ℝ → ℂ) := by ext a; simp [ind]
    rw [← boundedInd _ MeasurableSet.univ,hInd,boundedOne] at hy
    exact hy
  refine ⟨y+a,graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp hy') (graphMem.mp ha)),?_⟩
  exact (norm_add_le _ _).trans ((add_le_add
    (hyN.trans (mul_le_mul_of_nonneg_left hzN hK.le)) haN).trans_eq (by ring))

variable {pack : Packets x} {A : CollisionData}

/-- Add the checked lower and complementary radial generator columns.
Their signed primitives add in the same carried graph. -/
theorem rareReturn_closing_full_radial_join
    (R : RadialProduct.Data pack A factors) (Z P O : Unitary x.H x.H) (d b₀ L t p : ℝ)
    (hB : 0 < c.mass*R.M.B) (hEdge : b₀ < c.mass*R.M.B)
    (u : x.H.E) (Q : Op x.H) (y₁ k₁ : ℝ → x.H.E) {K₀ K₁ : ℝ}
    (hk₁ : Continuous k₁) :
    let E := x.F.energy
    let Hₚ : Spectrum x.H := (Witness.carriedPVM factors.radial.symm E).spectral
    let V := (P.trans Z).trans O
    let v (s : ℝ) := V (x.F.free s u)
    let v₀ (s : ℝ) := E.P (Iic b₀) (V (E.P (Iic d) (x.F.free s u)))
    let v₁ (s : ℝ) := closingRadialComplement V d b₀ (x.F.free s u)
    let y₀ (s : ℝ) := coarseFreeEnergy x (c.mass*R.M.B/32) (v₀ s)
    let k₀ := closingLowerRadialDefect R Z P O d b₀ u
    let source₀ := closingLowerRadialSource R Z P O d b₀ L t u
    let source₁ (s : ℝ) := (x.F.scaling L).symm (x.F.free (t-s) (factors.radial (k₁ s)))
    let source (s : ℝ) := (x.F.scaling L).symm
      (x.F.free (t-s) (factors.radial (k₀ s+k₁ s)))
    let primitive (f : ℝ → x.H.E) := ∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • f s)
    (∀ s, Graph E.operator (v₁ s) (y₁ s) ∧ Graph Hₚ.operator (v₁ s) (y₁ s+k₁ s)) →
    E.graphBound p (Q (primitive source₀)) K₀ →
    E.graphBound p (Q (primitive source₁)) K₁ →
    Continuous source ∧
      (∀ s, Graph E.operator (v s) (y₀ s+y₁ s) ∧
        Graph Hₚ.operator (v s) ((y₀ s+y₁ s)+(k₀ s+k₁ s))) ∧
      primitive source = primitive source₀ + primitive source₁ ∧
      E.graphBound p (Q (primitive source)) (K₀+K₁) := by
  intro E Hₚ V v v₀ v₁ y₀ k₀ source₀ source₁ source primitive h₁ hPrim₀ hPrim₁
  have h₀ (s : ℝ) : Graph E.operator (v₀ s) (y₀ s) ∧ Graph Hₚ.operator (v₀ s) (y₀ s+k₀ s) := by
    have hCap : E.P (Iio (c.mass*R.M.B)) (v₀ s) = v₀ s := by
      change ((E.P (Iio (c.mass*R.M.B))) * (E.P (Iic b₀))) _ = _
      have hSub : Iic b₀ ⊆ Iio (c.mass*R.M.B) := fun _ ha => (mem_Iic.mp ha).trans_lt hEdge
      rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic,inter_eq_right.mpr hSub]
    obtain ⟨hy,hk,_⟩ := rareReturn_closing_radial_lower_column R hB hCap
    exact ⟨hy,hk⟩
  have hSum (s : ℝ) : v₀ s+v₁ s = v s := by
    change v₀ s + (v s - v₀ s) = v s
    abel
  have hSources (s : ℝ) : source s = source₀ s+source₁ s := by
    simp only [source,source₀,source₁,k₀,closingLowerRadialSource,map_add]
  have hCont₀ := rareReturn_closing_lower_source_continuous R Z P O d b₀ L t u
  have hCont₁ := closing_radial_source_continuous factors.radial L t hk₁
  have hPrim : primitive source = primitive source₀ + primitive source₁ := by
    dsimp only [primitive]
    simp_rw [hSources,smul_add]
    exact intervalIntegral.integral_add
      (((hCont₀.const_smul Complex.I).const_smul (-1/c.hbar)).intervalIntegrable 0 t)
      (((hCont₁.const_smul Complex.I).const_smul (-1/c.hbar)).intervalIntegrable 0 t)
  refine ⟨?_,fun s => ?_,hPrim,?_⟩
  · rw [show source = (fun s => source₀ s+source₁ s) from funext hSources]
    exact hCont₀.add hCont₁
  · obtain ⟨hy₀,hk₀⟩ := h₀ s
    obtain ⟨hy₁,hk₁⟩ := h₁ s
    have hy := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hy₀) (graphMem.mp hy₁))
    have hk := graphMem.mpr (Hₚ.operator.graph.add_mem (graphMem.mp hk₀) (graphMem.mp hk₁))
    rw [hSum] at hy hk
    exact ⟨hy,by simpa only [add_add_add_comm (y₀ s) (k₀ s) (y₁ s) (k₁ s)] using hk⟩
  · obtain ⟨z₀,hz₀,hz₀N⟩ := hPrim₀
    obtain ⟨z₁,hz₁,hz₁N⟩ := hPrim₁
    refine ⟨z₀+z₁,?_,(norm_add_le _ _).trans (add_le_add hz₀N hz₁N)⟩
    rw [hPrim,map_add]
    exact graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp hz₀) (graphMem.mp hz₁))

end QG.Scalar.Fields
