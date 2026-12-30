import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyMountedMoment
import QG.Scalar.Fields.Operators.SpectralUnion

/-! The original outgoing column has bounded travelling support.
The entrance row bounds the low frequency sum, and body replacement
and the old free phase preserve the travelling event. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition Witness QG.Canonical.BH.Driven
open private wave_commute from QG.Scalar.Fields.Operators.SpectralUnion
open private sum_without_markers from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTablePrice
open private loadBasis from QG.Scalar.BlackHoles.Records.Histories.LoadCoeff

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private def travellingBand (R : ℝ) : Set ℝ := Icc 0 (2 * R ^ (3 / 2 : ℝ))

private theorem entranceWave_travelling {a edge : ℝ} (ha : 0 < a) (hR : 0 < R)
    {n : ℕ} {g : Space3 → Sector n} {cell : Set ℝ} {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (hmarker : ∀ h, Body.marker a true h ≠ 0 → ¬ outerBand R h)
    (hnz : Body.sectionWave p x a true true univ
      (fun q k s => if Body.charge p true (a * Body.bandSum c k (Body.filling a)) ∈ cell ∧
        (∀ l, frequency c (k l) ∈ Body.low a ↔ outerBand R (frequency c (k l)))
        then g q k s else 0) w σ ≠ 0) :
    sectorCharge c R edge false (n + 3) w σ ∈ travellingBand R := by
  unfold Body.sectionWave at hnz
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  let y (l : Fin 3) := τ (Fin.natAdd n l)
  let z (l : Fin n) := τ (Fin.castAdd 3 l)
  let k := w ∘ z
  simp only at hτ
  split_ifs at hτ with hall hmask <;> try simp only [mul_zero, ne_eq, not_true_eq_false] at hτ
  have hout (l : Fin 3) : ¬ outerBand R (frequency c (w (y l))) :=
    hmarker _ (Finset.prod_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hτ))
      l (Finset.mem_univ l))
  have hcharge : sectorCharge c R edge false (n + 3) w σ = Body.bandSum c k (Body.low a) := by
    change (∑ l, if outerBand R (frequency c (w l)) then frequency c (w l) else 0) = _
    rw [sum_without_markers τ _ (fun l => ite_eq_right (hout l))]
    unfold Body.bandSum
    exact Finset.sum_congr rfl (fun l _ => if_congr ((hmask.2 l).symm) rfl rfl)
  rw [hcharge]
  refine ⟨Finset.sum_nonneg (fun l _ => ?_), ?_⟩
  · split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    · exact le_rfl
  by_cases hleg : ∃ l, frequency c (k l) ∈ Body.low a
  · obtain ⟨l, hl⟩ := hleg
    have ho := (hmask.2 l).mp hl
    have hscale : a ≤ R ^ (3 / 2 : ℝ) := by
      apply (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hR _) ha
        (by norm_num : (-3 / 4 : ℝ) < 0)).mp
      rw [← Real.rpow_mul hR.le, show (3 / 2 : ℝ) * (-3 / 4) = -9 / 8 by norm_num]
      exact ho.1.trans hl.2
    have hu : Body.bandSum c k (Body.low a) ≤ 2 * a := by
      simpa only [Bool.true_eq, ite_true] using hall.2.1.2.2.2.2.2.2.2.1
    exact hu.trans (mul_le_mul_of_nonneg_left hscale (by norm_num))
  · have hz : Body.bandSum c k (Body.low a) = 0 := by
      exact Finset.sum_eq_zero (fun l _ => ite_eq_right (fun hl => hleg ⟨l, hl⟩))
    rw [hz]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hR.le _)

private theorem entranceSection_travelling (hR : 0 < R)
    {cell : Set ℝ} {v : x.H.E}
    (hv : v ∈ QG.Canonical.BodyLaunch.spectralSection p x R M.first cell) :
    (B.prices.travelling R).P (travellingBand R)ᶜ v = 0 := by
  let S := QG.Scalar.Binding.RowTableSpectrum.sectors x
  let P := (B.prices.travelling R).P (travellingBand R)ᶜ
  have hU : MeasurableSet (travellingBand R)ᶜ := measurableSet_Icc.compl
  apply P.isClosed_ker.closure_subset_iff.mpr _ hv
  apply Submodule.span_le.mpr
  rintro u ⟨m, hm, n, g, hmarker, hzero, hwave⟩
  have hmpos : 0 < m := (Nat.zero_lt_of_lt M.large).trans_le hm
  change P u = 0
  apply S.ext
  intro l
  have hz : S.wave l 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul] using S.wave_smul l 0 u
  by_cases hl : l = n + 3
  · subst l
    filter_upwards [B.prices.O R hR _ hU (n + 3) u, hwave, hz] with w he hw hz
    funext σ
    change x.F.wave (n + 3) (P u) w σ = S.wave (n + 3) 0 w σ
    rw [he σ, hw, hz]
    simp only [Pi.zero_apply]
    split_ifs with he'
    · by_contra hnz
      exact he' (entranceWave_travelling (pow_pos (Nat.cast_pos.mpr hmpos) 4) hR hmarker hnz)
    · rfl
  · filter_upwards [B.prices.O R hR _ hU l u, hzero l hl, hz] with w he hw hz
    funext σ
    change x.F.wave l (P u) w σ = S.wave l 0 w σ
    rw [he σ, hw, hz]
    simp only [Pi.zero_apply, ite_self]

private theorem entranceLoad_travelling (Q : Plan M A i h d ε C δ) (hR : 0 < R)
    (u : Q.load.H.E) :
    (B.prices.travelling R).P (travellingBand R)ᶜ (x.J.symm (Q.load.place u)) = 0 := by
  let basis := loadBasis Q.load
  let L := x.J.symm.toLinearIsometry.comp Q.load.place
  have hb (s : Fin Q.load.old × Fin Q.load.rem) :
      (B.prices.travelling R).P (travellingBand R)ᶜ (L (basis s)) = 0 := by
    change (B.prices.travelling R).P (travellingBand R)ᶜ (x.J.symm (Q.load.place (basis s))) = 0
    rw [show basis s = Q.load.split.pair (ket s.1) (ket s.2) from productBasis_apply _ _ _ _,
      Q.load.physical, x.J.symm_apply_apply]
    exact entranceSection_travelling (B := B) (M := M) hR ((Q.cell.1 s.2).2 (ket s.1)).2
  change (B.prices.travelling R).P (travellingBand R)ᶜ (L u) = 0
  conv_lhs => rw [← basis.sum_repr u]
  simp only [map_sum, map_smul, hb, smul_zero, Finset.sum_const_zero]

private theorem rightPull_commutes_travelling (V : Run Q r) (T : Op Q.load.frame.Z)
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    Commute (Q.load.frame.divide.right.pull T) ((B.prices.travelling R).bounded g) := by
  apply wave_commute _ _ _ hg
  intro t
  rw [waveForward one_pos]
  apply onTotal (pairTotal Q.load.frame.divide)
  rintro ⟨u,v⟩
  simp only [mul_apply_eq_comp, V.commands.row.oldFree, Q.load.frame.divide.second]

/-- The full installed old-plus-filling column has travelling support in
`[0, 2 R^(3/2)]`, for every elapsed date, offset and coherent load. -/
theorem installedBody_travelling_support (V : Run Q r) (q ρ : ℝ) (u : Q.load.H.E) :
    (B.prices.travelling R).P (Icc 0 (2 * R ^ (3 / 2 : ℝ)))ᶜ
      (x.J.symm (V.commands.row.leaving q ρ u)) = 0 := by
  let S := B.prices.travelling R
  let U := (travellingBand R)ᶜ
  have hU : MeasurableSet U := measurableSet_Icc.compl
  let T : Op Q.load.frame.Z :=
    ((V.commands.row.binding.bounded (forward 1 (q - loadTime R))).comp
      (V.commands.row.body.toContinuousLinearMap.comp (Q.load.phaseAt ρ))).comp
      Q.load.P.toContinuousLinearMap.adjoint
  let K := Q.load.frame.divide.right.pull T
  let L := x.J.symm.toLinearIsometry.comp Q.load.place
  let N := installedBodyBodyOnly V q ρ
  have hT (w : (Dits Q.load.rem).E) : T (Q.load.P w) = V.commands.row.bodyAt q ρ w := by
    change V.commands.row.binding.bounded (forward 1 (q - loadTime R))
      (V.commands.row.body (Q.load.phaseAt ρ (Q.load.P.toContinuousLinearMap.adjoint (Q.load.P w)))) = _
    rw [adjointIso, V.commands.row.phase]
  have hKN : K.comp L.toContinuousLinearMap = N.toContinuousLinearMap := by
    apply onTotal (pairTotal Q.load.split)
    rintro ⟨s,t⟩
    change K (x.J.symm (Q.load.place (Q.load.split.pair s t))) =
      installedBodyBodyOnly V q ρ (Q.load.split.pair s t)
    rw [Q.load.physical, x.J.symm_apply_apply, installedBodyBodyOnly_pair,
      Q.load.frame.divide.second, hT]
  have hKNu : K (L u) = N u := DFunLike.congr_fun hKN u
  have hKP := (rightPull_commutes_travelling V T (indBB hU)).symm
  rw [boundedInd S hU] at hKP
  have hz : S.P U (N u) = 0 := by
    rw [← hKNu]
    change (S.P U * K) (L u) = 0
    rw [hKP.eq]
    change K (S.P U (L u)) = 0
    have hLu : S.P U (L u) = 0 :=
      entranceLoad_travelling Q (zero_lt_one.trans (A.floor.trans_le h)) u
    rw [hLu, map_zero]
  let W := QG.Oscillator.waitUnitary 1 S (q - ρ - loadTime R)
  have hW : W (N u) = x.J.symm (V.commands.row.leaving q ρ u) :=
    W.apply_symm_apply _
  have hWP := (QG.Scalar.Fields.bounded_commutes_of_events S (S.P U)
    (fun E hE => (S.inter U E hU hE).symm.trans ((congrArg S.P (inter_comm U E)).trans
      (S.inter E U hE hU))) (forwardBB 1 (q - ρ - loadTime R))).eq
  change S.P U (x.J.symm (V.commands.row.leaving q ρ u)) = 0
  rw [← hW]
  change (S.P U * S.bounded (forward 1 (q - ρ - loadTime R))) (N u) = 0
  rw [hWP]
  change W (S.P U (N u)) = 0
  rw [hz, map_zero]

/-- The travelling power on the original mounted column has an operator
bound with no dependence on the coherent load dimension. -/
theorem installedBody_travelling_power (V : Run Q r) (q ρ a : ℝ) (ha : 0 ≤ a)
    (u : Q.load.H.E) :
    ∃ z, Graph ((B.prices.travelling R).power a) (x.J.symm (V.commands.row.leaving q ρ u)) z ∧
      ‖z‖ ≤ (1 + 2 * R ^ (3 / 2 : ℝ)) ^ a * ‖u‖ := by
  let S := B.prices.travelling R
  let v := x.J.symm (V.commands.row.leaving q ρ u)
  have hU : MeasurableSet (travellingBand R)ᶜ := measurableSet_Icc.compl
  have hh : ∀ᵐ e ∂S.law v, e ∈ travellingBand R := by
    rw [ae_iff]
    exact (lawZero S hU v).mpr (installedBody_travelling_support V q ρ u)
  have hC : 0 ≤ 1 + 2 * R ^ (3 / 2 : ℝ) := by
    have hR : 0 < R := zero_lt_one.trans (A.floor.trans_le h)
    positivity
  obtain ⟨z, hz, hn⟩ := graphOfDomination (S := S) (powerMeas a) measurable_const
    (graphConst S v 1) (Real.rpow_nonneg hC a) (by
      filter_upwards [hh] with e he
      have he₀ : 0 ≤ 1 + e := by linarith [he.1]
      simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he₀ a),
        norm_one, mul_one]
      exact Real.rpow_le_rpow he₀ (add_le_add_right he.2 1) ha)
  simpa only [one_smul, v, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map] using
    (show ∃ z', Graph (S.power a) v z' ∧ ‖z'‖ ≤ (1 + 2 * R ^ (3 / 2 : ℝ)) ^ a * ‖(1 : ℂ) • v‖ from
      ⟨z, hz, hn⟩)

/-- A nontravelling frequency budget on the original mounted column
supplies the ordinary power there. The travelling part already has the
admission bound, uniformly over coherent loads, elapsed dates and offsets. -/
theorem installedBody_ordinary_power_of_bodyBudget
    (V : Run Q r) (q ρ a : ℝ) (u : Q.load.H.E) {cap : ℝ} (ha : 0 ≤ a) (hcap : 0 ≤ cap)
    (hbody : ∀ n, ∀ᵐ k : Shell n ∂volume,
      x.F.wave n (x.J.symm (V.commands.row.leaving q ρ u)) k ≠ 0 →
        (∑ l, if outerBand R (frequency c (k l)) then 0 else frequency c (k l)) ≤ cap) :
    ∃ y, Graph (x.F.energy.power a) (x.J.symm (V.commands.row.leaving q ρ u)) y ∧
      ‖y‖ ≤ ((1 + c.mass * cap + c.mass) ^ a * (1 + 2 * R ^ (3 / 2 : ℝ)) ^ a) * ‖u‖ := by
  have hR : 0 < R := zero_lt_one.trans (A.floor.trans_le h)
  obtain ⟨z, hz, hZ⟩ := installedBody_travelling_power V q ρ a ha u
  obtain ⟨y, hy, hY⟩ := installedBody_ordinary_power_of_travelling_and_bodyBudget
    V hR q ρ a u ha hcap hz hbody
  have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hbase : 0 ≤ 1 + c.mass * cap + c.mass := by positivity
  refine ⟨y, hy, hY.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hbase a)

end QG.Scalar.Records
