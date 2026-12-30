import QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
import QG.Scalar.Geometry.Spacetime.IsometryConnection

/-! Angular Einstein equation in an outgoing areal chart. -/

noncomputable section
open QG.ScalarModel QG.Scalar.Geometry QG.Scalar.Geometry.Gauge Set Filter Matrix
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private def base (p : Four) : ℝ × ℝ := (coordinate 0 p,coordinate 1 p)
private def radius (p : Four) : ℝ := coordinate 1 p
private def stereographicDenominator (p : Four) : ℝ := 1 + (coordinate 2 p)^2 + (coordinate 3 p)^2
private def sphereFactor (p : Four) : ℝ := 4 / (stereographicDenominator p)^2

private theorem den_pos (p : Four) : 0 < stereographicDenominator p := by
  unfold stereographicDenominator
  positivity

private theorem sphereFactor_pos (p : Four) : 0 < sphereFactor p :=
  div_pos (by norm_num) (sq_pos_of_pos (den_pos p))

/-- Stereographic representation of the positive mixed areal metric. -/
def facePastArealMetric (K E : (ℝ × ℝ) → ℝ) : Metric4 := fun p =>
  !![-E (base p), K (base p), 0, 0;
      K (base p), 0, 0, 0;
      0, 0, (radius p)^2*sphereFactor p, 0;
      0, 0, 0, (radius p)^2*sphereFactor p]

/-- The point having positive areal radius and zero angular coordinates. -/
def facePastArealPole (u r : ℝ) : Four := u • unit4 0 + r • unit4 1

private theorem coord_unit (i j : Index) : coordinate i (unit4 j) = if i = j then 1 else 0 := by
  simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, coordinate_apply]
    using congrFun (congrFun matrixOf_id i) j

@[simp] private theorem at4_unit (i j : Index) : at4 (unit4 j) i = if i = j then 1 else 0 :=
  by simpa only [coordinate_apply] using coord_unit i j

private theorem pole_coords (u r : ℝ) :
    base (facePastArealPole u r) = (u,r) ∧ radius (facePastArealPole u r) = r ∧
    coordinate 2 (facePastArealPole u r) = 0 ∧ coordinate 3 (facePastArealPole u r) = 0 := by
  simp only [facePastArealPole,base,radius,map_add,map_smul,coord_unit,smul_eq_mul]
  norm_num

private def arealInverse (k e h : ℝ) : Tensor :=
  !![0,k⁻¹,0,0;
    k⁻¹,e/k^2,0,0;
    0,0,h⁻¹,0;
    0,0,0,h⁻¹]

private theorem areal_mul_inverse {K E : (ℝ × ℝ) → ℝ} {p : Four}
    (hk : K (base p) ≠ 0) (hr : radius p ≠ 0) :
    facePastArealMetric K E p *
      arealInverse (K (base p)) (E (base p)) ((radius p)^2*sphereFactor p) = 1 := by
  have hf : sphereFactor p ≠ 0 := (sphereFactor_pos p).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [facePastArealMetric,arealInverse,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,hk,hr,hf] <;>
    field_simp <;> ring

private theorem areal_inverse {K E : (ℝ × ℝ) → ℝ} {p : Four}
    (hk : K (base p) ≠ 0) (hr : radius p ≠ 0) :
    (facePastArealMetric K E p)⁻¹ =
      arealInverse (K (base p)) (E (base p)) ((radius p)^2*sphereFactor p) :=
  inv_eq_right_inv (areal_mul_inverse (E := E) hk hr)

private theorem areal_det_unit {K E : (ℝ × ℝ) → ℝ} {p : Four}
    (hk : K (base p) ≠ 0) (hr : radius p ≠ 0) :
    IsUnit (facePastArealMetric K E p).det :=
  Matrix.isUnit_det_of_right_inverse (areal_mul_inverse (E := E) hk hr)

private theorem dcoord (i j : Index) (p : Four) :
    d4 (coordinate i) j p = if i = j then 1 else 0 := by
  rw [d4,(coordinate i).fderiv,coord_unit]

private theorem dconst (a : ℝ) (i : Index) (p : Four) :
    d4 (fun _ => a) i p = 0 := by simp [d4]

private def slopeU (f : (ℝ × ℝ) → ℝ) (p : Four) := fderiv ℝ f (base p) (1,0)
private def slopeR (f : (ℝ × ℝ) → ℝ) (p : Four) := fderiv ℝ f (base p) (0,1)

private theorem base_d4 {f : (ℝ × ℝ) → ℝ} {p : Four} (hf : DifferentiableAt ℝ f (base p))
    (i : Index) : d4 (fun q => f (base q)) i p =
      ![slopeU f p,slopeR f p,0,0] i := by
  let B := (coordinate 0).prod (coordinate 1)
  have hB : HasFDerivAt base B p := B.hasFDerivAt
  have hd := (hf.hasFDerivAt.comp p hB).fderiv
  change fderiv ℝ (f ∘ base) p (unit4 i) = _
  rw [hd]
  fin_cases i <;> simp [B,slopeU,slopeR, ← Prod.zero_eq_mk]

private theorem rad_diff (p : Four) : DifferentiableAt ℝ radius p :=
  (coordinate 1).differentiableAt

private theorem den_diff (p : Four) : DifferentiableAt ℝ stereographicDenominator p := by
  unfold stereographicDenominator
  fun_prop

private theorem sphere_diff (p : Four) : DifferentiableAt ℝ sphereFactor p := by
  have hc : DifferentiableAt ℝ (fun _ : Four => (4 : ℝ)) p := differentiableAt_const _
  have hd : DifferentiableAt ℝ (fun q => (stereographicDenominator q)^2) p := (den_diff p).pow 2
  unfold sphereFactor
  simp only [div_eq_mul_inv]
  exact hc.mul (hd.inv (pow_ne_zero 2 (den_pos p).ne'))

private theorem df4 {f : Function4} {p : Four} {i : Index} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ => f (p+t • unit4 i)) (d4 f i p) 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).smul_const (unit4 i)
  have hLine : HasDerivAt (fun t : ℝ => p+t • unit4 i) (unit4 i) 0 := by
    simpa only [one_smul] using h.const_add p
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)

private theorem dd4 {f : Function4} {p : Four} {i : Index} (hf : DifferentiableAt ℝ f p) {A : ℝ}
    (h : HasDerivAt (fun t : ℝ => f (p+t • unit4 i)) A 0) : d4 f i p = A :=
  (df4 hf).unique h

private theorem dpow2 {f : Function4} {p : Four} (hf : DifferentiableAt ℝ f p) (i : Index) :
    d4 (fun q => (f q)^2) i p = 2*f p*d4 f i p := by
  apply dd4 (hf.pow 2)
  convert (df4 (i := i) hf).pow 2 using 1
  simp only [zero_smul,add_zero,Nat.cast_ofNat]
  ring

private def sphereLogSlope (i : Index) (p : Four) := -2 * coordinate i p / stereographicDenominator p

private theorem dadd {f g : Function4} {p : Four} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (i : Index) :
    d4 (fun q => f q + g q) i p = d4 f i p + d4 g i p := by
  simp only [d4, fderiv_fun_add hf hg, _root_.add_apply]

private theorem den_d4 (p : Four) (i : Index) :
    d4 stereographicDenominator i p =
      2 * coordinate 2 p * (if (2 : Index) = i then 1 else 0) +
      2 * coordinate 3 p * (if (3 : Index) = i then 1 else 0) := by
  have hc : DifferentiableAt ℝ (fun _ : Four => (1 : ℝ)) p := differentiableAt_const _
  have h₂ := (coordinate 2).differentiableAt (x := p)
  have h₃ := (coordinate 3).differentiableAt (x := p)
  have hx : DifferentiableAt ℝ (fun q => ((coordinate 2) q)^2) p := h₂.pow 2
  have hy : DifferentiableAt ℝ (fun q => ((coordinate 3) q)^2) p := h₃.pow 2
  have hcx : DifferentiableAt ℝ (fun q => 1 + ((coordinate 2) q)^2) p := hc.add hx
  unfold stereographicDenominator
  rw [dadd hcx hy,dadd hc hx,dconst,zero_add,dpow2 h₂,dpow2 h₃,dcoord,dcoord]

private theorem sphere_d4 (p : Four) (i : Index) :
    d4 sphereFactor i p =
      ![0,0,2*sphereFactor p*sphereLogSlope 2 p,2*sphereFactor p*sphereLogSlope 3 p] i := by
  have h1 := (df4 (i := i) (den_diff p)).pow 2
  have h2 := (hasDerivAt_const (0 : ℝ) (4 : ℝ)).div h1
    (by simpa only [Pi.pow_apply,zero_smul,add_zero] using pow_ne_zero 2 (den_pos p).ne')
  have he := dd4 (sphere_diff p) h2
  rw [he,den_d4]
  fin_cases i <;> simp [sphereFactor,sphereLogSlope] <;>
    field_simp [(den_pos p).ne'] <;> ring

private theorem angular_metric_d4 (p : Four) (i : Index) :
    d4 (fun p => (radius p)^2*sphereFactor p) i p =
      ![0,2*radius p*sphereFactor p,
        2*((radius p)^2*sphereFactor p)*sphereLogSlope 2 p,
        2*((radius p)^2*sphereFactor p)*sphereLogSlope 3 p] i := by
  have h : DifferentiableAt ℝ (fun q => (radius q)^2) p := (rad_diff p).pow 2
  rw [d4_mul h (sphere_diff p),dpow2 (rad_diff p),sphere_d4]
  unfold radius
  rw [dcoord]
  fin_cases i <;> simp <;> ring

private theorem metric_d4 {K E : (ℝ × ℝ) → ℝ} {p : Four}
    (hk : DifferentiableAt ℝ K (base p)) (he : DifferentiableAt ℝ E (base p)) (i j l : Index) :
    d4 (fun q => facePastArealMetric K E q j l) i p =
      (!![-(![slopeU E p,slopeR E p,0,0] i), ![slopeU K p,slopeR K p,0,0] i, 0, 0;
          ![slopeU K p,slopeR K p,0,0] i, 0, 0, 0;
          0, 0, ![0,2*radius p*sphereFactor p,
            2*((radius p)^2*sphereFactor p)*sphereLogSlope 2 p,
            2*((radius p)^2*sphereFactor p)*sphereLogSlope 3 p] i, 0;
          0, 0, 0, ![0,2*radius p*sphereFactor p,
            2*((radius p)^2*sphereFactor p)*sphereLogSlope 2 p,
            2*((radius p)^2*sphereFactor p)*sphereLogSlope 3 p] i] : Tensor) j l := by
  have hn : d4 (fun q => -E (base q)) i p = -d4 (fun q => E (base q)) i p := by
    simp only [d4, fderiv_fun_neg, _root_.neg_apply]
  fin_cases j <;> fin_cases l <;>
    simp [facePastArealMetric,dconst,base_d4 hk,base_d4 he,angular_metric_d4,hn]

private def gammaTable (K E : (ℝ × ℝ) → ℝ) (i : Index) (p : Four) : Tensor :=
  let k := K (base p)
  let e := E (base p)
  let ku := slopeU K p
  let kr := slopeR K p
  let eu := slopeU E p
  let er := slopeR E p
  let r := radius p
  let f := sphereFactor p
  let a := sphereLogSlope 2 p
  let b := sphereLogSlope 3 p
  ![!![(2*ku+er)/(2*k),0,0,0;
        -eu/(2*k)+e*(2*ku+er)/(2*k^2),-er/(2*k),0,0;
        0,0,0,0;
        0,0,0,0],
    !![0,0,0,0;
        -er/(2*k),kr/k,0,0;
        0,0,r⁻¹,0;
        0,0,0,r⁻¹],
    !![0,0,-r*f/k,0;
        0,0,-r*f*e/k^2,0;
        0,r⁻¹,a,b;
        0,0,-b,a],
    !![0,0,0,-r*f/k;
        0,0,0,-r*f*e/k^2;
        0,0,b,-a;
        0,r⁻¹,a,b]] i

private theorem gamma_areal {K E : (ℝ × ℝ) → ℝ} {p : Four}
    (hK : DifferentiableAt ℝ K (base p)) (hE : DifferentiableAt ℝ E (base p))
    (hk : K (base p) ≠ 0) (hr : radius p ≠ 0) (i : Index) :
    gamma (facePastArealMetric K E) i p = gammaTable K E i p := by
  have hf : sphereFactor p ≠ 0 := (sphereFactor_pos p).ne'
  ext a j
  simp only [gamma_apply,connection,areal_inverse (E := E) hk hr,metric_d4 hK hE]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp [gammaTable, arealInverse, Fin.sum_univ_four]
  all_goals field_simp <;> ring

private theorem dneg (f : Function4) (i : Index) (p : Four) :
    d4 (fun q => -f q) i p = -d4 f i p := by
  simp only [d4, fderiv_fun_neg, _root_.neg_apply]

private theorem ddiv {f g : Function4} {p : Four} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (hn : g p ≠ 0) (i : Index) :
    d4 (fun q => f q / g q) i p = (d4 f i p * g p - f p * d4 g i p) / (g p)^2 := by
  have hd : DifferentiableAt ℝ (fun q => f q / g q) p := by
    simp only [div_eq_mul_inv]
    exact hf.mul (hg.inv hn)
  apply dd4 hd
  have hdLine := (df4 (i := i) hf).div (df4 (i := i) hg)
    (by simpa only [zero_smul,add_zero] using hn)
  simp only [zero_smul,add_zero] at hdLine
  exact hdLine

private theorem dsphereLogAtPole (u r : ℝ) (j : Index) (hj : j = 2 ∨ j = 3) (i : Index) :
    d4 (sphereLogSlope j) i (facePastArealPole u r) = if j = i then -2 else 0 := by
  let p := facePastArealPole u r
  obtain ⟨_,_,hx,hy⟩ := pole_coords u r
  have hz : coordinate j p = 0 := by rcases hj with rfl | rfl; exacts [hx,hy]
  have hd : stereographicDenominator p = 1 := by simp [stereographicDenominator,p,hx,hy]
  have hconst : DifferentiableAt ℝ (fun _ : Four => (-2 : ℝ)) p := differentiableAt_const _
  have hn : DifferentiableAt ℝ (fun q => -2 * coordinate j q) p := hconst.mul (coordinate j).differentiableAt
  change d4 (fun q => -2 * coordinate j q / stereographicDenominator q) i p = _
  rw [ddiv hn (den_diff p) (den_pos p).ne',d4_mul hconst (coordinate j).differentiableAt,dconst,dcoord]
  simp only [hz,hd,zero_mul,one_pow,div_one,mul_zero,sub_zero,mul_one,zero_add]
  split <;> simp_all

private theorem angularRadialDerivs {K E : (ℝ × ℝ) → ℝ} {p : Four}
    (hK : DifferentiableAt ℝ K (base p)) (hE : DifferentiableAt ℝ E (base p))
    (hk : K (base p) ≠ 0) :
    d4 (fun q => -radius q * sphereFactor q / K (base q)) 0 p =
      radius p * sphereFactor p * slopeU K p / (K (base p))^2 ∧
    d4 (fun q => -radius q * sphereFactor q * E (base q) / (K (base q))^2) 1 p =
      ((-sphereFactor p * E (base p) - radius p * sphereFactor p * slopeR E p) * (K (base p))^2
        + radius p * sphereFactor p * E (base p) * (2 * K (base p) * slopeR K p)) /
          ((K (base p))^2)^2 := by
  have hB : DifferentiableAt ℝ base p := (coordinate 0).differentiableAt.prodMk (coordinate 1).differentiableAt
  have hkB : DifferentiableAt ℝ (fun q => K (base q)) p := hK.comp p hB
  have heB : DifferentiableAt ℝ (fun q => E (base q)) p := hE.comp p hB
  have hk2 : DifferentiableAt ℝ (fun q => (K (base q))^2) p := hkB.pow 2
  have hnr : DifferentiableAt ℝ (fun q => -radius q) p := (rad_diff p).neg
  have hnum : DifferentiableAt ℝ (fun q => -radius q * sphereFactor q) p := hnr.mul (sphere_diff p)
  have h1 (i : Index) : d4 radius i p = if (1 : Index) = i then 1 else 0 := dcoord 1 i p
  constructor
  · rw [ddiv hnum hkB hk,d4_mul hnr (sphere_diff p),dneg,h1,sphere_d4,base_d4 hK]
    simp
  · have hnume : DifferentiableAt ℝ (fun q => -radius q * sphereFactor q * E (base q)) p := hnum.mul heB
    rw [ddiv hnume hk2 (pow_ne_zero 2 hk),d4_mul hnum heB,
      d4_mul hnr (sphere_diff p),dneg,h1,sphere_d4,dpow2 hkB,base_d4 hK,base_d4 hE]
    simp
    ring

private def radialSlope (K E : (ℝ × ℝ) → ℝ) (p : Four) : ℝ :=
  E (base p) / K (base p) + radius p *
    ((slopeR E p * K (base p) - E (base p) * slopeR K p) / (K (base p))^2)

private theorem ricci_table {K E : (ℝ × ℝ) → ℝ} {p : Four}
    (h : ∀ᶠ q in 𝓝 p, ∀ i, gamma (facePastArealMetric K E) i q = gammaTable K E i q)
    (i j : Index) :
    ricci (facePastArealMetric K E) p i j =
      ∑ a, (d4 (fun q => gammaTable K E j q a i) a p -
        d4 (fun q => gammaTable K E a q a i) j p +
        ∑ b, (gammaTable K E a p a b * gammaTable K E j p b i -
          gammaTable K E j p a b * gammaTable K E a p b i)) := by
  have hp := h.self_of_nhds
  have hd (i a b k : Index) :
      d4 (fun q => connection (facePastArealMetric K E) q a i b) k p =
        d4 (fun q => gammaTable K E i q a b) k p := by
    have he : (fun q => connection (facePastArealMetric K E) q a i b) =ᶠ[𝓝 p]
        (fun q => gammaTable K E i q a b) := h.mono fun _ hq =>
      congrArg (fun M : Tensor => M a b) (hq i)
    rw [d4,d4,he.fderiv_eq]
  simp only [ricci,Matrix.of_apply,riemann,← gamma_apply,hp]
  simp only [gamma_apply,hd]

/-- Angular Ricci coefficients at the pole of the outgoing stereographic chart. -/
theorem facePast_angularRicci {K E : (ℝ × ℝ) → ℝ} {u r : ℝ} (hr : r ≠ 0)
    (hK : ContDiffAt ℝ 1 K (u,r)) (hE : ContDiffAt ℝ 1 E (u,r)) (hk : K (u,r) ≠ 0) :
    let R := ricci (facePastArealMetric K E) (facePastArealPole u r)
    let A := 4 * (1 - deriv (fun s => s * (E (u,s) / K (u,s))) r / K (u,r))
    R 2 2 = A ∧ R 3 3 = A ∧ R 2 3 = 0 := by
  let p := facePastArealPole u r
  obtain ⟨hb,hrp,hx,hy⟩ := pole_coords u r
  change base p = (u,r) at hb
  change radius p = r at hrp
  have hB : ContinuousAt base p := (coordinate 0).continuous.continuousAt.prodMk
    (coordinate 1).continuous.continuousAt
  have hBt : Tendsto base (𝓝 p) (𝓝 (u,r)) := hb ▸ hB
  have hR : ∀ᶠ q in 𝓝 p, radius q ≠ 0 :=
    (coordinate 1).continuous.continuousAt.eventually_ne (show radius p ≠ 0 by rwa [hrp])
  have hKn := hBt.eventually (hK.continuousAt.eventually_ne hk)
  have hg : ∀ᶠ q in 𝓝 p, ∀ i, gamma (facePastArealMetric K E) i q = gammaTable K E i q := by
    filter_upwards [hBt.eventually (hK.eventually (by norm_num)), hBt.eventually (hE.eventually (by norm_num)),
      hKn,hR] with q hqK hqE hqk hqr
    exact gamma_areal (hqK.differentiableAt (by norm_num)) (hqE.differentiableAt (by norm_num)) hqk hqr
  have hdK := hK.differentiableAt (by norm_num)
  have hdE := hE.differentiableAt (by norm_num)
  have hdR := angularRadialDerivs (p := p) (hb.symm ▸ hdK) (hb.symm ▸ hdE) (hb.symm ▸ hk)
  have hf : sphereFactor p = 4 := by simp [sphereFactor,stereographicDenominator,p,hx,hy]
  have ha : sphereLogSlope 2 p = 0 := by simp [sphereLogSlope,p,hx]
  have hc : sphereLogSlope 3 p = 0 := by simp [sphereLogSlope,p,hy]
  have hAxis : HasDerivAt (fun s : ℝ => (u,s)) ((0,1) : ℝ × ℝ) r :=
    (hasDerivAt_const r u).prodMk (hasDerivAt_id' r)
  have hKr : HasDerivAt (fun s => K (u,s)) (slopeR K p) r := by
    rw [slopeR,hb]
    exact hdK.hasFDerivAt.comp_hasDerivAt r hAxis
  have hEr : HasDerivAt (fun s => E (u,s)) (slopeR E p) r := by
    rw [slopeR,hb]
    exact hdE.hasFDerivAt.comp_hasDerivAt r hAxis
  have hDeriv : HasDerivAt (fun s => s * (E (u,s) / K (u,s))) (radialSlope K E p) r := by
    have hD := (hasDerivAt_id' r).mul (hEr.div hKr hk)
    convert hD using 1
    simp only [radialSlope,hb,hrp,id_eq,one_mul,Pi.div_apply]
  change ricci (facePastArealMetric K E) p 2 2 = _ ∧
    ricci (facePastArealMetric K E) p 3 3 = _ ∧ ricci (facePastArealMetric K E) p 2 3 = _
  rw [hDeriv.deriv,ricci_table hg,ricci_table hg,ricci_table hg]
  have h22 : d4 (sphereLogSlope 2) 2 p = -2 := dsphereLogAtPole u r 2 (Or.inl rfl) 2
  have h33 : d4 (sphereLogSlope 3) 3 p = -2 := dsphereLogAtPole u r 3 (Or.inr rfl) 3
  have h23 : d4 (sphereLogSlope 2) 3 p = 0 := dsphereLogAtPole u r 2 (Or.inl rfl) 3
  have h32 : d4 (sphereLogSlope 3) 2 p = 0 := dsphereLogAtPole u r 3 (Or.inr rfl) 2
  refine ⟨?_,?_,?_⟩
  all_goals
    simp [Fin.sum_univ_four,gammaTable,dconst,dneg,hdR.1,hdR.2,
      h22,h33,h23,h32,
      ha,hc,hf,radialSlope,hb,hrp,-neg_mul]
    try simp only [hdR.1,hdR.2,hb,hrp,hf]
  all_goals field_simp <;> ring

/-- A real scalar dyad has zero determinant on the two angular directions. -/
theorem facePast_angularEinstein_of_ricci {K E : (ℝ × ℝ) → ℝ} {u r : ℝ}
    (hr : r ≠ 0) (hK : ContDiffAt ℝ 1 K (u,r)) (hE : ContDiffAt ℝ 1 E (u,r))
    (hk : K (u,r) ≠ 0) {γ : ℝ} {φ : Function4}
    (h : ricci (facePastArealMetric K E) (facePastArealPole u r) =
      γ • ADM.scalarDyad φ (facePastArealPole u r)) :
    HasDerivAt (fun s => s * (E (u,s) / K (u,s))) (K (u,r)) r := by
  let p := facePastArealPole u r
  let f (s : ℝ) := s * (E (u,s) / K (u,s))
  let A := 4 * (1 - deriv f r / K (u,r))
  obtain ⟨h22,h33,h23⟩ := facePast_angularRicci hr hK hE hk
  change ricci (facePastArealMetric K E) p 2 2 = A at h22
  change ricci (facePastArealMetric K E) p 3 3 = A at h33
  rw [h] at h22 h33 h23
  simp only [ADM.scalarDyad, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h22 h33 h23
  have hA : A = 0 := by
    have hSq : A^2 = 0 := calc
      A^2 = (γ * (d4 φ 2 p * d4 φ 2 p)) * (γ * (d4 φ 3 p * d4 φ 3 p)) := by
        rw [h22,h33,pow_two]
      _ = (γ * (d4 φ 2 p * d4 φ 3 p))^2 := by ring
      _ = 0 := by rw [show γ * (d4 φ 2 p * d4 φ 3 p) = 0 from h23]; simp
    by_contra hn
    exact (pow_ne_zero 2 hn) hSq
  have he : deriv f r = K (u,r) := by
    change 4 * (1 - deriv f r / K (u,r)) = 0 at hA
    have hd : deriv f r / K (u,r) = 1 := by linarith
    simpa using (div_eq_iff hk).mp hd
  have ha : DifferentiableAt ℝ (fun s : ℝ => (u,s)) r :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hDf : DifferentiableAt ℝ f r := by
    have hE' := (hE.differentiableAt (by norm_num)).comp r ha
    have hK' := (hK.differentiableAt (by norm_num)).comp r ha
    exact differentiableAt_id.mul (hE'.div hK' hk)
  exact he ▸ hDf.hasDerivAt

open private ricci_congr scalarDyad_pullback from QG.Scalar.Geometry.Spacetime.IsometryConnection

/-- The radial identity from an ambient metric germ and the original Einstein equation. -/
theorem facePast_angularEinstein_of_pullback {c : Constants} {g : Metric4} {φ : Function4}
    {χ : Four → Four} {V : Set Four} (hV : IsOpen V)
    {K E : (ℝ × ℝ) → ℝ} {u r : ℝ} (hr : r ≠ 0)
    (hK : ContDiffAt ℝ 1 K (u,r)) (hE : ContDiffAt ℝ 1 E (u,r)) (hk : K (u,r) ≠ 0)
    (hχ : ContDiffAt ℝ 3 χ (facePastArealPole u r))
    (hχV : χ (facePastArealPole u r) ∈ V) (hg : ContDiffOn ℝ 2 g V)
    (hs : ∀ z ∈ V, (g z)ᵀ = g z)
    (hφ : DifferentiableAt ℝ φ (χ (facePastArealPole u r)))
    (hpull : pullMetric χ g =ᶠ[𝓝 (facePastArealPole u r)] facePastArealMetric K E)
    (hField : fieldEq c g φ (χ (facePastArealPole u r)) = 0) :
    HasDerivAt (fun s => s * (E (u,s) / K (u,s))) (K (u,r)) r := by
  let p := facePastArealPole u r
  obtain ⟨hb,hrad,_,_⟩ := pole_coords u r
  have hA : IsUnit (facePastArealMetric K E p).det := areal_det_unit (hb.symm ▸ hk) (hrad.symm ▸ hr)
  have hDet : (jacobian χ p).det * (g (χ p)).det * (jacobian χ p).det ≠ 0 := by
    have he : pullMetric χ g p = facePastArealMetric K E p := hpull.eq_of_nhds
    have hn : (pullMetric χ g p).det ≠ 0 := by rw [he]; exact hA.ne_zero
    simpa only [pullMetric,Matrix.det_mul,Matrix.det_transpose] using hn
  have hJac : IsUnit (jacobian χ p).det := isUnit_iff_ne_zero.mpr fun hh => by
    simp [hh] at hDet
  have hG : IsUnit (g (χ p)).det := isUnit_iff_ne_zero.mpr fun hh => by
    simp [hh] at hDet
  obtain ⟨W,hW,hχW⟩ := hχ.contDiffOn (m := 3) le_rfl (by norm_num)
  obtain ⟨U,hUW,hU,hp⟩ := mem_nhds_iff.mp hW
  have hχU := hχW.mono hUW
  have hRic := (ricci_eq_scalarDyad_of_fieldEq hG (hs _ hχV) hField).1
  apply facePast_angularEinstein_of_ricci hr hK hE hk (γ := c.gamma / 2) (φ := φ ∘ χ)
  rw [← ricci_congr hpull,ricci_pullback_on hU hV hp hχV hχU hg hs hJac hG,hRic,
    scalarDyad_pullback (hχ.differentiableAt (by norm_num)) hφ,Matrix.mul_smul,Matrix.smul_mul]

private def stereoNum (a : Axis) (p : Four) : ℝ :=
  ![1-coordinate 2 p ^ 2-coordinate 3 p ^ 2,2*coordinate 2 p,2*coordinate 3 p] a

private def stereo (p : Four) : Space3 :=
  ∑ a : Axis, (stereoNum a p / stereographicDenominator p) • axis a

private theorem stereo_apply (p : Four) (a : Axis) :
    stereo p a = stereoNum a p / stereographicDenominator p := by
  fin_cases a <;> simp [stereo,axis,Fin.sum_univ_three,EuclideanSpace.single,PiLp.single_apply,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

private theorem stereoNum_smooth (a : Axis) : ContDiff ℝ 3 (stereoNum a) := by
  unfold stereoNum
  fin_cases a <;> simp [-coordinate_apply] <;> fun_prop

private theorem stereo_smooth : ContDiff ℝ 3 stereo := by
  have hd : ContDiff ℝ 3 stereographicDenominator := by
    unfold stereographicDenominator
    fun_prop
  exact ContDiff.sum fun a _ =>
    ((stereoNum_smooth a).div hd (fun q => (den_pos q).ne')).smul contDiff_const

private theorem stereo_inner (p : Four) : ⟪stereo p,stereo p⟫_ℝ = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_three,stereo_apply,stereoNum]
  field_simp [(den_pos p).ne']
  unfold stereographicDenominator
  simp only [coordinate_apply]
  ring

private theorem stereo_norm (p : Four) : ‖stereo p‖ = 1 := by
  have h := stereo_inner p
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (stereo p)]

private def stereoNumD (a i : Index) (p : Four) : ℝ :=
  let x := if (2 : Index) = i then (1 : ℝ) else 0
  let y := if (3 : Index) = i then (1 : ℝ) else 0
  ![-(2*coordinate 2 p*x + 2*coordinate 3 p*y),2*x,2*y,0] a

private theorem stereoNum_d4 (a : Axis) (i : Index) (p : Four) :
    d4 (stereoNum a) i p = stereoNumD a.castSucc i p := by
  have h₂ := (coordinate 2).differentiableAt (x := p)
  have h₃ := (coordinate 3).differentiableAt (x := p)
  have h₂s : DifferentiableAt ℝ (fun q => (coordinate 2 q)^2) p := h₂.pow 2
  have h₃s : DifferentiableAt ℝ (fun q => (coordinate 3 q)^2) p := h₃.pow 2
  have h1 : DifferentiableAt ℝ (fun _ : Four => (1 : ℝ)) p := differentiableAt_const _
  have h2 : DifferentiableAt ℝ (fun _ : Four => (2 : ℝ)) p := differentiableAt_const _
  have h₁₂ : DifferentiableAt ℝ (fun q => 1-(coordinate 2 q)^2) p := h1.sub h₂s
  have dsub {f g : Function4} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
      d4 (fun q => f q - g q) i p = d4 f i p - d4 g i p := by
    simp only [d4,fderiv_fun_sub hf hg,_root_.sub_apply]
  fin_cases a
  · change d4 (fun q => 1-(coordinate 2 q)^2-(coordinate 3 q)^2) i p = _
    rw [dsub h₁₂ h₃s,dsub h1 h₂s,dconst,dpow2 h₂,dpow2 h₃,dcoord,dcoord]
    simp [stereoNumD]
    ring
  · change d4 (fun q => 2*coordinate 2 q) i p = _
    rw [d4_mul h2 h₂,dconst,dcoord]
    simp [stereoNumD]
  · change d4 (fun q => 2*coordinate 3 q) i p = _
    rw [d4_mul h2 h₃,dconst,dcoord]
    simp [stereoNumD]

private def stereoTangent (i : Index) (p : Four) : Space3 :=
  fderiv ℝ stereo p (unit4 i)

private theorem stereoTangent_apply (p : Four) (a : Axis) (i : Index) :
    stereoTangent i p a =
      (stereoNumD a.castSucc i p * stereographicDenominator p -
        stereoNum a p * (2 * coordinate 2 p * (if (2 : Index) = i then 1 else 0) +
          2 * coordinate 3 p * (if (3 : Index) = i then 1 else 0))) /
        (stereographicDenominator p)^2 := by
  let P : Space3 →L[ℝ] ℝ := EuclideanSpace.proj a
  have hn := (stereo_smooth.differentiable (by norm_num) p).hasFDerivAt
  have hD := (P.hasFDerivAt.comp p hn).fderiv
  have he : P ∘ stereo = fun q => stereoNum a q / stereographicDenominator q := funext fun q =>
    stereo_apply q a
  rw [he] at hD
  have hl : stereoTangent i p a = d4 (fun q => stereoNum a q / stereographicDenominator q) i p := by
    rw [d4,hD]
    rfl
  rw [hl,ddiv ((stereoNum_smooth a).differentiable (by norm_num) p)
    (den_diff p) (den_pos p).ne',stereoNum_d4,den_d4]

private theorem stereoTangent_orth (p : Four) (i : Index) :
    ⟪stereo p, stereoTangent i p⟫_ℝ = 0 := by
  fin_cases i <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,stereo_apply,
      stereoTangent_apply,stereoNum,stereoNumD] <;>
    field_simp [(den_pos p).ne'] <;> unfold stereographicDenominator <;> simp only [coordinate_apply] <;> ring

private def angularPair (p : Four) (i j : Index) : ℝ :=
  if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then sphereFactor p else 0

private theorem stereoTangent_inner (p : Four) (i j : Index) :
    ⟪stereoTangent i p, stereoTangent j p⟫_ℝ = angularPair p i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct,Fin.sum_univ_three,
      stereoTangent_apply,stereoNum,stereoNumD,angularPair,sphereFactor] <;>
    field_simp [(den_pos p).ne'] <;> unfold stereographicDenominator <;> simp only [coordinate_apply] <;> ring

private def stereoChart (q : ℝ × ℝ → ℝ × ℝ) (p : Four) : Four :=
  QG.ScalarModel.Null.radialMap q (base p) (stereo p)

private theorem baseCLM_apply (i : Index) :
    ((coordinate 0).prod (coordinate 1)) (unit4 i) =
      ![((1,0) : ℝ × ℝ),(0,1),0,0] i := by
  fin_cases i <;> simp [← Prod.zero_eq_mk]

private theorem stereoChart_smooth {q : ℝ × ℝ → ℝ × ℝ} {p : Four}
    (hq : ContDiffAt ℝ 3 q (base p)) : ContDiffAt ℝ 3 (stereoChart q) p := by
  have hB : ContDiffAt ℝ 3 base p := ((coordinate 0).prod (coordinate 1)).contDiff.contDiffAt
  have hqB := hq.comp p hB
  exact hqB.fst.prodMk (hqB.snd.smul stereo_smooth.contDiffAt)

private theorem stereoChart_deriv {q : ℝ × ℝ → ℝ × ℝ} {p : Four}
    (hq : DifferentiableAt ℝ q (base p)) (i : Index) :
    fderiv ℝ (stereoChart q) p (unit4 i) =
      QG.ScalarModel.Null.polarFrame q (base p) (stereo p)
        (![((1,0) : ℝ × ℝ),(0,1),0,0] i) (stereoTangent i p) := by
  let B := (coordinate 0).prod (coordinate 1)
  have hB : HasFDerivAt base B p := B.hasFDerivAt
  have hqB := hq.hasFDerivAt.comp p hB
  have hN := (stereo_smooth.differentiable (by norm_num) p).hasFDerivAt
  have hχ := hqB.fst.prodMk (hqB.snd.smul hN)
  have hχ' : HasFDerivAt (stereoChart q) _ p := hχ
  have hFixed := hq.hasFDerivAt.fst.prodMk (hq.hasFDerivAt.snd.smul_const (stereo p))
  have hFixed' : HasFDerivAt (fun s => QG.ScalarModel.Null.radialMap q s (stereo p)) _ (base p) := hFixed
  rw [hχ'.fderiv,QG.ScalarModel.Null.polarFrame,hFixed'.fderiv,stereoTangent_orth,zero_smul,sub_zero]
  let Dq := fderiv ℝ q (base p)
  let v := ![((1,0) : ℝ × ℝ),(0,1),0,0] i
  change ((Dq (B (unit4 i))).1,
      (q (base p)).2 • stereoTangent i p + (Dq (B (unit4 i))).2 • stereo p) =
    ((Dq v).1,(Dq v).2 • stereo p) + ((0 : ℝ),(q (base p)).2 • stereoTangent i p)
  rw [show B (unit4 i) = v from baseCLM_apply i]
  simp only [Prod.mk_add_mk,add_zero]
  congr 1
  exact add_comm _ _

private theorem stereoChart_pullback {q : ℝ × ℝ → ℝ × ℝ} {p : Four}
    (hq : DifferentiableAt ℝ q (base p)) {K E : (ℝ × ℝ) → ℝ} {g : Metric4}
    (hpull : ∀ v w Y Z,
      let n := stereo p
      let X := QG.ScalarModel.Null.polarFrame q (base p) n
      metricPair (g (stereoChart q p)) (X v Y) (X w Z) =
        -E (base p)*v.1*w.1 + K (base p)*(v.1*w.2+v.2*w.1) +
          (base p).2^2*(⟪Y, Z⟫_ℝ - ⟪n, Y⟫_ℝ * ⟪n, Z⟫_ℝ)) :
    pullMetric (stereoChart q) g p = facePastArealMetric K E p := by
  ext i j
  simp only [pullMetric_eq,Matrix.of_apply,stereoChart_deriv hq,hpull,stereoTangent_orth,
    mul_zero,sub_zero,stereoTangent_inner]
  fin_cases i <;> fin_cases j <;> simp [facePastArealMetric,angularPair,base,radius]

open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}

private theorem original_symm (p : Four) (hp : p.1 ∈ D.slab) : (D.g p)ᵀ = D.g p := by
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date hp
  have hEnergy := (((e.evolution _ d hy hsize hd).1.2 p.1 (abs_le.mp ht))).2.1
  let Y := QG.Canonical.segment e [(z,0)] 0 p.1
  let A := e.lift Y
  change SmoothEnergy Y at hEnergy
  have hSpatial : (spatialMetric c Y A p.2).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [spatialMetric,Matrix.of_apply]
    rw [(QG.Canonical.Energy.tensor_fields_symm hEnergy i j).1,
      show kr i j = kr j i by simp [kr,eq_comm]]
  exact (ADM.assemble_symm _ _ _ hSpatial).eq

/-- The actual outgoing chart satisfies the angular Einstein equation on each
interior radius of its marked cut. -/
theorem FacePastArealADMChart.angularEinstein (G : FacePastArealADMChart D)
    {r : ℝ} (hr : r ∈ Ioo 0 G.rim) :
    HasDerivAt (fun s => s * (G.negTimeTime s / G.k s)) (G.k r) r := by
  obtain ⟨K,E,hKline,hEline,hAll⟩ := G.ambient
  obtain ⟨ht,hK,hE,hPolar⟩ := hAll r hr
  let p := facePastArealPole 0 r
  let χ := stereoChart G.q
  have hb : base p = (0,r) := (pole_coords 0 r).1
  have hBase : ContinuousAt base p := ((coordinate 0).prod (coordinate 1)).continuous.continuousAt
  have hBt : Tendsto base (𝓝 p) (𝓝 (0,r)) := hb ▸ hBase
  have hq := G.q_smooth r (G.radial_subset ⟨hr.1.le,hr.2.le⟩)
  have hq₃ := hq.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)
  have hχ : ContDiffAt ℝ 3 χ p := stereoChart_smooth (hb.symm ▸ hq₃)
  have hqNear := hBt.eventually (hq.eventually (by norm_num : (4 : ℕ∞ω) ≠ ∞))
  have hPull : pullMetric χ D.g =ᶠ[𝓝 p] facePastArealMetric K E := by
    filter_upwards [hBt.eventually hPolar,hqNear] with w hw hqw
    exact stereoChart_pullback (hqw.differentiableAt (by norm_num))
      (hw (stereo w) (stereo_norm w))
  have hDate : (χ p).1 ∈ D.slab := by
    change (G.q (base p)).1 ∈ D.slab
    rwa [hb]
  obtain ⟨d,hd,hy,hsize,hWait⟩ := diamond_regular_date hDate
  obtain ⟨J,hJ,hDates,hSmooth⟩ := (e.regularSlices _ d hy hsize hd).smooth
  let V : Set Four := (J ∩ D.slab) ×ˢ (univ : Set Space3)
  have hV : IsOpen V := (hJ.inter D.regular.1).prod isOpen_univ
  have hpV : χ p ∈ V := ⟨⟨hDates (abs_le.mp hWait),hDate⟩,mem_univ _⟩
  have hg : ContDiffOn ℝ 2 D.g V := by
    intro q hq
    have hqJ : q ∈ J ×ˢ (univ : Set Space3) := ⟨hq.1.1,mem_univ _⟩
    apply ContDiffAt.contDiffWithinAt
    apply ADM.contDiffAt_metric_iff.mpr
    intro i j
    exact ((hSmooth.metric c i j).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      ((hJ.prod isOpen_univ).mem_nhds hqJ)
  have hφ : DifferentiableAt ℝ D.field (χ p) :=
    (hSmooth.scalar.contDiffAt ((hJ.prod isOpen_univ).mem_nhds
      (show χ p ∈ J ×ˢ (univ : Set Space3) from ⟨hpV.1.1,mem_univ _⟩))).differentiableAt (by norm_num)
  have hk : K (0,r) ≠ 0 := by
    have h := G.k_pos r (G.radial_subset ⟨hr.1.le,hr.2.le⟩)
    rw [hKline] at h
    exact h.ne'
  rw [hEline,hKline]
  exact facePast_angularEinstein_of_pullback hV hr.1.ne' (hK.of_le (by norm_num))
    (hE.of_le (by norm_num)) hk hχ hpV hg (fun q hq => original_symm q hq.1.2) hφ hPull
    (facePast_originalFieldEq hDate)

/-- From the physical ADM reference to the canonical outgoing chart on the
literal marked cut. -/
theorem facePast_canonicalArealChart_exists (F : FacePastADMReference D) :
    ∃ G : FaceCanonicalPastArealChart D, G.rim = D.rim := by
  obtain ⟨G⟩ := facePast_arealADMChart_exists F
  exact ⟨G.toCanonical (fun _ hr => G.angularEinstein hr),G.rim_eq⟩

end QG.Scalar.Laboratory
