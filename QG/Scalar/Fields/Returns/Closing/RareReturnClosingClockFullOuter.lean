import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullRadialJoin

/-! The outer generator term on the recombined first-kick orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private closing_clock_free_graph_orbit from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private closing_radial_source_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullHighIntegral
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c} {factors : Factors x}

/-- The outer contribution is the energy commutator at the actual
post-splitting input. The closed low cap contributes zero to that column. -/
theorem rareReturn_closing_outer_commutator_tail_eq (O : Unitary x.H x.H) {B : ℝ}
    (hFix : ∀ v, boundedEnergy x B v → O v = v)
    {v y yO : x.H.E}
    (hy : Graph x.F.energy.operator v y)
    (hyO : Graph x.F.energy.operator (O v) yO) :
    let E := x.F.energy
    let J := E.P (Iic B)
    let K := E.P (Ioi B)
    Graph E.operator (K v) (K y) ∧
      Graph E.operator (O (K v)) (yO-J y) ∧
      (yO-J y)-O (K y) = yO-O y := by
  intro E J K
  have hCap (z : x.H.E) : O (J z) = J z := by
    apply hFix
    change (E.P (Iic B) * E.P (Iic B)) z = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]
  have hSum (z : x.H.E) : J z+K z = z := by
    simpa only [J,K,compl_Iic] using
      response_projection_complement (x := x) (Iic B) measurableSet_Iic z
  have hEq : O v - J v = O (K v) := by
    calc
      _ = O (J v+K v)-J v := by rw [hSum]
      _ = _ := by rw [map_add,hCap]; abel
  refine ⟨projectionGraph measurableSet_Ioi freqMeas hy,?_,?_⟩
  · rw [← hEq]
    exact graphSub hyO (projectionGraph measurableSet_Iic freqMeas hy)
  · rw [← sub_add_eq_sub_sub,← hCap y,← map_add,hSum]

private theorem closing_outer_after_carry
    (hfactors : Assigned x factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (O : Unitary x.H x.H) (hO : GraphControl x.F.energy O)
    (hR : GraphControl x.F.energy factors.radial)
    {B : ℝ} (hFix : ∀ v, boundedEnergy x B v → O v = v)
    (m : ℕ) {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ k a : ℕ, ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {α : Amp}, Amplitude α →
      (∀ᵐ u ∂volume, ¬(δ ≤ ‖u‖ ∧ ‖u‖ ≤ M) → α u = 0) → normAmp α ≤ L*N →
      ∀ (s : ℝ) {v y yO z : x.H.E},
        let E := x.F.energy
        let D := (x.F.scaling L).symm
        let U := x.J.trans x.energyMap
        let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (dilate L α))).trans D)
        Graph E.operator v y → Graph E.operator (O v) yO →
        Graph (E.power k) (E.P (Ioi B) v) z →
        E.graphBound m (Q (D (x.F.free s (factors.radial (yO-O y)))))
          (C*L^(a+3*m)*‖z‖) := by
  obtain ⟨a,C,hC,hCarry⟩ := rareReturn_closing_clock_inverse_carry hfactors S hF m hδ hM hN
  obtain ⟨p,K,hp,hK,hMap⟩ := hR a (Nat.cast_nonneg _)
  obtain ⟨k,J,hJ,hComm⟩ := rareReturn_closing_prefix_commutator_on_tail O hO hFix hp
  refine ⟨k,a,C*K*J,by positivity,?_⟩
  intro L hL α hα hBand hNorm s v y yO z E D U Q hy hyO hz
  obtain ⟨e,he,heN⟩ := hComm hy hyO hz
  obtain ⟨w,hw,hwN⟩ := closing_apply_graphControl hMap he
  obtain ⟨hFree,hFreeN⟩ := response_free_energyGraph a s hw
  rw [hF] at hFree
  obtain ⟨v₀,hv₀,hv₀N⟩ :=
    sharpReturn_inverseScaling_power c S (zero_lt_one.trans_le hL) (Nat.cast_nonneg a) hFree
  rw [hF] at hFreeN
  rw [max_eq_right hL,Real.rpow_natCast,hFreeN] at hv₀N
  have hD : (S.scaling L).symm = D := by
    dsimp only [D]
    rw [hF]
    rfl
  rw [← hF,hD] at hv₀
  obtain ⟨v₁,hv₁,hv₁N⟩ := hCarry hL hα hBand hNorm hv₀
  refine ⟨v₁,hv₁,hv₁N.trans ?_⟩
  calc
    _ ≤ C*L^(3*m)*(L^a*(K*(J*‖z‖))) :=
      mul_le_mul_of_nonneg_left (hv₀N.trans (mul_le_mul_of_nonneg_left
        (hwN.trans (mul_le_mul_of_nonneg_left heN hK.le)) (by positivity))) (by positivity)
    _ = _ := by rw [pow_add]; ring

private theorem closing_splitting_graphs {n : ℕ} (C : WickVertexCubeFamily n) (ramp : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows n c) (hw : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) :
    GraphControl x.F.energy Z ∧ GraphControl x.F.energy Z.symm := by
  obtain ⟨V,hProd,hInv,hFlow⟩ :=
    rareReturn_splittingWindow_scaledFlows C ramp hρ hρ₀ hρ₁ windows hw hcap S Z hZ
  have hCtrl (i : Fin 2) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      GraphControl x.F.energy (V i s) := by
    intro q hq
    obtain ⟨D,hD,hAt⟩ := hFlow q hq
    have h := hAt (L := 1) le_rfl i
    rw [one_mul,← hF] at h
    exact ⟨q,D,hq,hD,fun v => h s hs ⟨v.prop,rfl⟩⟩
  rw [hProd,LinearIsometryEquiv.symm_trans,hInv 0,hInv 1]
  exact ⟨Canonical.graphControl_trans (hCtrl 0 1 ⟨by norm_num,le_rfl⟩)
      (hCtrl 1 1 ⟨by norm_num,le_rfl⟩),
    Canonical.graphControl_trans (hCtrl 1 (-1) ⟨le_rfl,by norm_num⟩)
      (hCtrl 0 (-1) ⟨le_rfl,by norm_num⟩)⟩

private theorem closing_identity_graph : GraphControl x.F.energy (LinearIsometryEquiv.refl ℂ x.H.E) := by
  intro p hp
  refine ⟨p,1,hp,zero_lt_one,fun v => ?_⟩
  exact ⟨x.F.energy.power p v,⟨v.prop,rfl⟩,by rw [one_mul]⟩

set_option maxHeartbeats 1800000 in
/-- The installed outer term on the full kicked orbit has a rapid carried
graph and a rapid signed primitive. The window and graph suppliers are
those of the actual prefix, splitting and registered outer factors. -/
theorem rareReturn_closing_full_outer_integral {n : ℕ}
    (C : WickVertexCubeFamily n) (ramp : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows n c) (hw : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (hfactors : Assigned x factors) (hFactors : FactorBounds factors)
    (w : Field x) (shear : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hRegular : factors.regular = Z.trans O)
    {δ M N b₀ dMax : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb₀ : 0 < b₀) (hMax : 0 < dMax)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v) :
    let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement)
    (∀ v, boundedEnergy x dMax v → P v = v) →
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
            let t := L*T
            let u := shear.W S B ((b : ℂ) • g) S.vac
            let v (s : ℝ) := Z (P (x.F.free s u))
            let D := (x.F.scaling L).symm
            let U := x.J.trans x.energyMap
            let q := freeFlight t g
            let Q := unitaryOp (((U.trans D).symm.trans (S.displacement (-((b : ℂ) • q)))).trans D)
            ∃ yZ yO : ℝ → x.H.E,
              let outer (s : ℝ) := yO s-O (yZ s)
              let source (s : ℝ) := D (x.F.free (t-s) (factors.radial (outer s)))
              Continuous outer ∧ Continuous source ∧
              (∀ s, Graph E.operator (v s) (yZ s) ∧ Graph E.operator (O (v s)) (yO s) ∧
                E.graphBound m (Q (source s)) (G L/L^(j+1)*|b|)) ∧
              E.graphBound m (Q (∫ s in (0 : ℝ)..t, (-1/c.hbar) • (Complex.I • source s)))
                ((|T|/c.hbar)*(G L/L^j*|b|)) := by
  intro P hPrefix
  let E := x.F.energy
  let V := P.trans Z
  have hP : GraphControl E P :=
    Canonical.graphControl_trans (Canonical.graphControl_trans (Canonical.graphControl_trans
      (Canonical.graphControl_trans (hFactors factors.emission (by simp)).1
        (hFactors factors.occupied (by simp)).1)
      (hFactors factors.clockRotation (by simp)).2) (hFactors factors.binding (by simp)).1)
      (hFactors factors.placement (by simp)).1
  obtain ⟨hZgraph,hZinv⟩ := closing_splitting_graphs C ramp hρ hρ₀ hρ₁ windows hw hcap S hF Z hZ
  have hOuterEq : O = Z.symm.trans factors.regular := by
    rw [hRegular]
    ext v
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  have hO : GraphControl E O := hOuterEq ▸
    Canonical.graphControl_trans hZinv (hFactors factors.regular (by simp)).1
  have hR : GraphControl E factors.radial := (hFactors factors.radial (by simp)).1
  have hV : GraphControl E V := Canonical.graphControl_trans hP hZgraph
  obtain ⟨d,hd,hdb,hdMax,hLeak⟩ := rareReturn_closing_full_low_leakage C ramp hρ hρ₀ hρ₁
    windows hw hcap S hF Z P (LinearIsometryEquiv.refl ℂ x.H.E) hZ closing_identity_graph
    shear hδ hM hN hb₀ hMax hPrefix (fun _ _ => rfl)
  refine ⟨d,hd,hdb,hdMax,fun m j => ?_⟩
  obtain ⟨k,a,K,hK,hCarry⟩ := closing_outer_after_carry hfactors S hF O hO hR hOuter m hδ hM hN
  let l := a+3*m+(j+1)
  obtain ⟨i,U₀,hU₀,hMap⟩ := rareReturn_closing_radial_projected_input V hV
    (measurableSet_Ioi (a := b₀)) (Nat.cast_nonneg k)
  obtain ⟨G,hG,hTail⟩ := rareReturn_closing_full_high_tail hfactors w shear S hF i l hδ hM hN hd
  obtain ⟨F,hFsub,hF₀,hLeak⟩ := hLeak (p := k) (Nat.cast_nonneg _) l
  obtain ⟨kZ,hOrbitZ⟩ := closing_clock_free_graph_orbit V hV
  obtain ⟨kO,hOrbitO⟩ := closing_clock_free_graph_orbit (V.trans O) (Canonical.graphControl_trans hV hO)
  obtain ⟨_,_,hKick⟩ := rareReturn_closing_incident_kick_power shear S hF (max kZ kO) hδ hM hN
  have hAbs : subpower atTop id (fun L => |G L|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hG ε hε
  let A (L : ℝ) := U₀*|G L|+F L
  let Price (L : ℝ) := K*A L
  have hA (L : ℝ) : 0 ≤ A L := by dsimp only [A]; positivity [hF₀ L]
  have hPrice (L : ℝ) : 0 ≤ Price L := mul_nonneg hK.le (hA L)
  have hSub : subpower atTop id A 0 :=
    freePrice_add (radialSubpower_mul (radialSubpower_const _) hAbs) hFsub
  refine ⟨Price,radialSubpower_mul (radialSubpower_const _) hSub,hPrice,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hTail,hLeak,hKick] with L hL hTail hLeak hKick
  intro B hx f hf hBand hfN g opening hOpen b T hb _ t u v D U q Q
  have hL₀ := zero_lt_one.trans_le hL
  have hb₁ : L*b^2 ≤ 1 := hb.trans (min_le_left _ _)
  obtain ⟨z,hz,_⟩ := hKick B hf hBand hfN b hb₁
  have hE := (freeOrbit x.F c.quantum).positive
  have hZle : (kZ : ℝ) ≤ (max kZ kO : ℕ) := by exact_mod_cast le_max_left kZ kO
  have hOle : (kO : ℝ) ≤ (max kZ kO : ℕ) := by exact_mod_cast le_max_right kZ kO
  obtain ⟨zZ,hzZ,_⟩ := powerMono hE hZle hz
  obtain ⟨zO,hzO,_⟩ := powerMono hE hOle hz
  obtain ⟨yZ,hyZcont,hyZ⟩ := hOrbitZ 1 hzZ
  obtain ⟨yO,hyOcont,hyO⟩ := hOrbitO 1 hzO
  have hZColumn (s : ℝ) : Graph E.operator (v s) (yZ s) := by
    simpa only [E,v,V,u,one_mul,LinearIsometryEquiv.trans_apply] using hyZ s
  have hOColumn (s : ℝ) : Graph E.operator (O (v s)) (yO s) := by
    simpa only [E,v,V,u,one_mul,LinearIsometryEquiv.trans_apply] using hyO s
  let outer (s : ℝ) := yO s-O (yZ s)
  let source (s : ℝ) := D (x.F.free (t-s) (factors.radial (outer s)))
  have hOuterCont : Continuous outer := hyOcont.sub (O.continuous.comp hyZcont)
  have hSource : Continuous source := closing_radial_source_continuous factors.radial L t hOuterCont
  have hTailPrice (s : ℝ) : E.graphBound k (E.P (Ioi b₀) (v s)) (A L/L^l*|b|) := by
    obtain ⟨z,hz,hzN⟩ := hTail B hx hf hBand hfN hOpen hb s
    obtain ⟨y,hy,hyN⟩ := hMap hz
    obtain ⟨y',hy',hy'N⟩ := hLeak B hf hBand hfN hOpen b s
    have hSplit := response_projection_complement (x := x) (Iic d) measurableSet_Iic (x.F.free s u)
    rw [compl_Iic] at hSplit
    have hEq : E.P (Ioi b₀) (v s) =
        E.P (Ioi b₀) (V (E.P (Iic d) (x.F.free s u))) +
          E.P (Ioi b₀) (V (E.P (Ioi d) (x.F.free s u))) := by
      rw [← map_add,← map_add,hSplit]
      rfl
    rw [hEq]
    refine ⟨y'+y,graphMem.mpr ((E.power k).graph.add_mem (graphMem.mp hy') (graphMem.mp hy)),?_⟩
    have hAbsN : G L/L^l*|b| ≤ |G L|/L^l*|b| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
        (abs_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hy'N
      (hyN.trans (mul_le_mul_of_nonneg_left (hzN.trans hAbsN) hU₀.le))).trans_eq (by dsimp only [A]; ring))
  let α := (-((L*b : ℝ) : ℂ)) • freeFlight T f
  obtain ⟨hα,hαBand,hαNorm,hαLabel⟩ := rareReturn_closing_inverse_label hf hL₀ hBand b T
  have hB : |b| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,one_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) hL).trans hb₁
  have hαN : normAmp α ≤ L*N := by
    rw [hαNorm,← ampLp_norm (amplitude_smul _ hf),ampLp_smul _ hf,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos hL₀,ampLp_norm hf,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hB).trans hfN) hL₀.le
  have hPoint (s : ℝ) : E.graphBound m (Q (source s)) (Price L/L^(j+1)*|b|) := by
    obtain ⟨z,hz,hzN⟩ := hTailPrice s
    obtain ⟨y,hy,hyN⟩ := hCarry hL hα hαBand hαN (t-s) (hZColumn s) (hOColumn s) hz
    rw [hαLabel] at hy
    refine ⟨y,hy,hyN.trans ?_⟩
    calc
      _ ≤ K*L^(a+3*m)*(A L/L^l*|b|) :=
        mul_le_mul_of_nonneg_left hzN (by positivity)
      _ = _ := by dsimp only [Price,l]; rw [pow_add L (a+3*m) (j+1)]; field_simp
  refine ⟨yZ,yO,hOuterCont,hSource,fun s => ⟨hZColumn s,hOColumn s,hPoint s⟩,?_⟩
  have hCost : 0 ≤ Price L/L^(j+1)*|b| := by positivity [hPrice L]
  obtain ⟨z,hz,hzN⟩ := rareReturn_closing_signed_source_graph E m t Q
    hSource hCost (fun σ _ => hPoint (t*σ))
  refine ⟨z,hz,hzN.trans_eq ?_⟩
  dsimp only [t]
  rw [abs_mul,abs_of_pos hL₀,pow_succ]
  field_simp


/-- Pull the exact outer term back to the installed generator along with
the fitted source. The remaining generator column has the radial,
fitted residual and prefix terms of the original telescoping. -/
theorem rareReturn_closing_clock_fitted_graph_with_outer
    (hfactors : Assigned x factors) (Z O : Unitary x.H x.H)
    (hRegular : factors.regular = Z.trans O) {u y yP yZ yO k ξ : x.H.E} :
    let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
      factors.binding).trans factors.placement)
    let E := x.F.energy.operator
    let R := factors.radial
    let fitted := x.energyMap.symm (R (O ξ))
    let outer := x.energyMap.symm (R (yO-O yZ))
    let residual := x.energyMap.symm (R (k + O (yZ-Z yP-ξ) + O (Z (yP-P y))))
    Graph E (R (O (Z (P u)))) (R (yO+k)) →
    Graph x.D.energy.operator (x.J u) (x.J y + fitted + outer + residual) := by
  intro P E R fitted outer residual h
  have hGraph := rareReturn_closing_clock_fitted_graph hfactors Z O hRegular
    (y := y) (yP := yP) (yZ := yZ) (ξ := ξ) h
  convert hGraph using 1
  dsimp only [fitted,outer,residual]
  simp only [map_add]
  abel

end QG.Scalar.Fields
