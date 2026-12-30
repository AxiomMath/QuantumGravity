import QG.Scalar.Fields.Operators.MarkedComovingStone
import QG.Scalar.Fields.Operators.MarkedPrefixPower
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Field fluctuation estimates at the physical fitted centre. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Integration (RegisteredCutOrders)

variable {c : Constants} {x : Realized c}

/-- All canonical probes, including those reaching zero frequency, have a
centred macroscopic graph bound on the actual physical displaced column.
The centred norm costs (L^{-1/2}) per first laboratory energy moment and
is independent of the amplitude and phase of the displacement. The input
graph is measured in the laboratory before the fitted displacement. -/
theorem marked_fitted_laboratory_probe_bound (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {f : Amp} (hf : Probe c f) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph ((S.fock c.hbar).energy.power 1) v z →
      ∀ {y : Amp}, Amplitude (toAmp c y) → ∀ {q : ℂ}, ‖q‖ = 1 →
        let U := x.J.trans (w.W (L • dilate L (toAmp c y)))
        ∃ g, Graph (shifted (w.Φ (dilate L f)) (L * ell c f y)) (q • U v) g ∧
          ‖g‖ / L ≤ K / Real.sqrt L * ‖z‖ := by
  obtain ⟨C,hC,D,hD,hPrice⟩ := probeRemoval_physical_stone_graph_price w A S B hx 0
  let K := C * normAmp (weightAmp (probeRemovalWeight 1) f) +
    D * normAmp (weightAmp removalWeight f)
  have hN₁ : 0 ≤ normAmp (weightAmp (probeRemovalWeight 1) f) := Real.sqrt_nonneg _
  have hN₀ : 0 ≤ normAmp (weightAmp removalWeight f) := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro L hL v z hz y hy q hq U
  have hL₀ := zero_lt_one.trans_le hL
  have hWeight : probeRemovalWeight 0 = removalWeight := by
    funext k
    simp [probeRemovalWeight]
  obtain ⟨hf₁,hn₁⟩ := probeRemoval_dilated_bound hL 1 hf.1 (probeRemoval_of_probe 1 hf)
  obtain ⟨hf₀,hn₀⟩ := probeRemoval_dilated_bound hL 0 hf.1 (probeRemoval_of_probe 0 hf)
  rw [hWeight] at hf₀ hn₀
  obtain ⟨a,ha,b,hb,hbN⟩ := hPrice (dilate_valid hL₀ hf.1) hf₁ hf₀
    (by simpa only [Nat.zero_add,Nat.cast_one] using hz)
  have hA : ‖a‖ ≤ Real.sqrt L * K * ‖z‖ := by
    rw [Nat.cast_zero, powerZero] at hb
    rw [← x.J.symm.norm_map a,hb]
    refine hbN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
    simpa only [K, Nat.zero_add, mul_add, mul_left_comm] using
      add_le_add (mul_le_mul_of_nonneg_left hn₁ hC.le) (mul_le_mul_of_nonneg_left hn₀ hD.le)
  have hCentred := marked_physical_displaced_graph w A S B hx hL₀ hf.1 hy ha
  let g := q • w.W (L • dilate L (toAmp c y)) a
  have hg : Graph (shifted (w.Φ (dilate L f)) (L * ell c f y)) (q • U v) g :=
    graphMem.mpr ((shifted (w.Φ (dilate L f)) (L * ell c f y)).graph.smul_mem
      q (graphMem.mp hCentred))
  refine ⟨g,hg,?_⟩
  rw [show ‖g‖ = ‖a‖ by simp only [g,norm_smul,hq,one_mul,LinearIsometryEquiv.norm_map]]
  have hRoot : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL₀
  refine (div_le_div_of_nonneg_right hA hL₀.le).trans_eq ?_
  rw [← Real.sq_sqrt hL₀.le]
  rw [Real.sqrt_sq hRoot.le]
  field_simp


/-- The comoving graph suffices for the laboratory probe bound because
dilation with scale at least one does not increase the energy graph. -/
theorem marked_fitted_probe_bound (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {f : Amp} (hf : Probe c f) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph ((S.fock c.hbar).energy.power 1) v z →
      ∀ {y : Amp}, Amplitude (toAmp c y) → ∀ {q : ℂ}, ‖q‖ = 1 →
        let U := (S.scaling L).trans (x.J.trans (w.W (L • dilate L (toAmp c y))))
        ∃ g, Graph (shifted (w.Φ (dilate L f)) (L * ell c f y)) (q • U v) g ∧
          ‖g‖ / L ≤ K / Real.sqrt L * ‖z‖ := by
  obtain ⟨K, hK, hProbe⟩ := marked_fitted_laboratory_probe_bound w A S B hx hf
  refine ⟨K, hK, ?_⟩
  intro L hL v z hz y hy q hq U
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨z',hz',hz'N⟩ := sharpReturn_scaling_power c S hL₀ (p := 1) zero_le_one hz
  rw [max_eq_left ((inv_le_one₀ hL₀).mpr hL), Real.one_rpow, one_mul] at hz'N
  obtain ⟨g,hg,hgN⟩ := hProbe hL hz' hy hq
  exact ⟨g,hg,hgN.trans (mul_le_mul_of_nonneg_left hz'N (by positivity))⟩

/-- Apply the marked RMS transfer directly to a fitted moving comparison
when its first laboratory moment grows strictly slower than √L. The
fitted Stone price is discharged by the canonical probe estimate. -/
theorem marked_field_rms_of_physical_fitted_waits (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hCut : RegisteredCutOrders x) (hJ : x.J S.vac = S.vac)
    {f : Amp} (hf : Probe c f) {D : Set History} (hD : Canonical.GoodFamily e D)
    {n : ℕ} (hLen : ∀ d ∈ D, d.length ≤ n) {σ : ℝ} (hσ : σ < 1/2)
    (hFits : ∀ η > (0 : ℝ), ∃ (b : ℕ) (V K M : ℝ), 0 ≤ V ∧ 0 ≤ K ∧
      ∀ᶠ L in atTop, ∀ d ∈ D, ∀ i < d.length, ∀ t ∈ uIcc 0 (waitTime d i),
        ∃ (p p' k : ℝ → x.H.E) (v z : x.H.E) (y : Amp) (q : ℂ) (R : ℝ),
          let U := x.J.trans (w.W (L • dilate L (toAmp c y)))
          let δ := ‖run w L (atDate d i 0) x.o - p 0‖ + |t| * R
          (∀ s ∈ uIcc 0 t, HasDerivAt p (p' s) s ∧
            Graph x.D.energy.operator (p s) (k s) ∧
            ‖p' s + (Complex.I * (L / c.hbar : ℝ)) • k s‖ ≤ R) ∧
          p t = q • U v ∧ ‖q‖ = 1 ∧ Amplitude (toAmp c y) ∧
          Graph ((S.fock c.hbar).energy.power 1) v z ∧ ‖z‖ ≤ M * L^σ ∧
          (S.fock c.hbar).energy.graphBound 2 (x.J.symm (p t)) (V * L ^ b) ∧
          δ ≤ K / L ^ max (markedPrefixDegree n 2) b ∧
          |ell c f y| * δ < η ∧ |ell c f y - ell c f (Canonical.segment e d i t)| < η) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L ε d f := by
  obtain ⟨C,hC,hProbe⟩ := marked_fitted_laboratory_probe_bound w A S B hx hf
  apply marked_field_rms_of_polynomial_signed_waits w e A S B hx hF hCut hJ hf hD hLen
  intro η hη
  obtain ⟨b,V,K,M,hV,hK,hFits⟩ := hFits η hη
  refine ⟨b,V,K,hV,hK,?_⟩
  have hLimit : Tendsto (fun L : ℝ => (C*M)*L^(σ-1/2)) atTop (𝓝 0) := by
    have hPow := tendsto_rpow_neg_atTop (show 0 < 1/2-σ by linarith)
    have hConst : Tendsto (fun _ : ℝ => C*M) atTop (𝓝 (C*M)) := tendsto_const_nhds
    simpa only [mul_zero, neg_sub] using hConst.mul hPow
  filter_upwards [eventually_ge_atTop (1 : ℝ), hFits,
    hLimit.eventually (gt_mem_nhds hη)] with L hL hFits hSmall
  intro d hd i hi t ht
  obtain ⟨p,p',k,v,z,y,q,R,hRes,hp,hq,hy,hz,hM,hCut,hRate,hMean,hScalar⟩ :=
    hFits d hd i hi t ht
  obtain ⟨g,hg,hgN⟩ := hProbe hL hz hy hq
  rw [← hp] at hg
  have hL₀ := zero_lt_one.trans_le hL
  have hPrice : C / Real.sqrt L * ‖z‖ < η := calc
    _ ≤ C / Real.sqrt L * (M * L^σ) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (C*M)*L^(σ-1/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hL₀]
      ring
    _ < η := hSmall
  exact ⟨p,p',k,g,ell c f y,R,hRes,hCut,hg,hRate,hgN.trans_lt hPrice,hMean,hScalar⟩

end QG.Scalar.Fields
