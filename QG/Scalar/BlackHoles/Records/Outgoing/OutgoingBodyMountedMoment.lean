import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyGlobalTableMoment

/-! Remove the literal travelling phase before estimating ordinary energy
moments on the installed old-plus-filling column. -/

noncomputable section

open MeasureTheory Set QG.Spectral
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition Witness QG.Canonical.BH.Driven Boson

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem ordinary_commutes_diagonal {S : Spectrum x.H}
    {e : ∀ n, Shell n → Spins n → ℝ} (hs : diagonal x S e)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Commute (S.P U) (x.F.energy.P V) := by
  classical
  let T := S.P U
  let E := x.F.energy.P V
  let X := QG.Scalar.Binding.RowTableSpectrum.sectors x
  apply ContinuousLinearMap.ext
  intro v
  change T (E v) = E (T v)
  apply X.ext
  intro n
  have hE (u : x.H.E) : ∀ᵐ k ∂volume, x.F.wave n (E u) k =
      if (freeTotal c.hbar k).1 ∈ V then x.F.wave n u k else 0 := by
    dsimp only [E]
    rw [x.F.totalEnergy V hV]
    exact x.F.particles (Prod.fst ⁻¹' V) (measurable_fst hV) n u
  filter_upwards [hs U hU n (E v), hs U hU n v, hE v, hE (T v)] with k ht ht' he he'
  funext σ
  change x.F.wave n (T (E v)) k σ = x.F.wave n (E (T v)) k σ
  have heσ : x.F.wave n (E v) k σ =
      if (freeTotal c.hbar k).1 ∈ V then x.F.wave n v k σ else 0 := by
    rw [he]
    split_ifs <;> rfl
  have heσ' : x.F.wave n (E (T v)) k σ =
      if (freeTotal c.hbar k).1 ∈ V then x.F.wave n (T v) k σ else 0 := by
    rw [he']
    split_ifs <;> rfl
  rw [ht σ, heσ, heσ', ht' σ]
  by_cases hu : e n k σ ∈ U <;> by_cases hv : (freeTotal c.hbar k).1 ∈ V <;> simp [hu, hv]

private theorem forward_commutes_ordinary_event {S : Spectrum x.H}
    {e : ∀ n, Shell n → Spins n → ℝ} (hs : diagonal x S e)
    {U : Set ℝ} (hU : MeasurableSet U) (s : ℝ) :
    Commute (x.F.energy.P U) (S.bounded (forward 1 s)) :=
  QG.Scalar.Fields.bounded_commutes_of_events S (x.F.energy.P U)
    (fun _ hv => (ordinary_commutes_diagonal hs hv hU).symm) (forwardBB 1 s)

/-- In the original momentum representation, the installed travelling
phase preserves every ordinary energy graph and its image norm. -/
theorem travellingPhase_preserves_ordinary_power (hR : 0 < R) (s a : ℝ)
    {v z : x.H.E} (hz : Graph (x.F.energy.power a) v z) :
    let W := QG.Oscillator.waitUnitary 1 (B.prices.travelling R) s
    Graph (x.F.energy.power a) (W v) (W z) ∧ ‖W z‖ = ‖z‖ := by
  let W := QG.Oscillator.waitUnitary 1 (B.prices.travelling R) s
  have hc (T : Set ℝ) (hT : MeasurableSet T) :=
    (forward_commutes_ordinary_event (B.prices.O R hR) hT s).symm
  refine ⟨(graphBandIff x.F.energy (powerMeas a)).mpr ?_, W.norm_map z⟩
  intro n
  have h₀ := DFunLike.congr_fun (QG.Scalar.Fields.bounded_commutes_of_events x.F.energy
    ((B.prices.travelling R).bounded (forward 1 s)) hc (cutBB (powerMeas a) n)).eq.symm v
  have h₁ := DFunLike.congr_fun (hc _ (bandMeas (powerMeas a) n)).eq z
  change x.F.energy.bounded (cut (powerSymbol a) n) (W v) =
    W (x.F.energy.bounded (cut (powerSymbol a) n) v) at h₀
  change W (x.F.energy.P (band (powerSymbol a) n) z) =
    x.F.energy.P (band (powerSymbol a) n) (W z) at h₁
  rw [(graphBandIff x.F.energy (powerMeas a)).mp hz n] at h₀
  exact h₀.trans h₁

/-- The body-only comparison removes the exact ordinary travelling unitary
from the actual installed isometry. It retains the binding phase and the
load offset on the complete coherent input. -/
def installedBodyBodyOnly (V : Run Q r) (q ρ : ℝ) : Iso Q.load.H x.H :=
  (QG.Oscillator.waitUnitary 1 (B.prices.travelling R) (q - ρ - loadTime R)).symm.toLinearIsometry.comp
    (x.J.symm.toLinearIsometry.comp (V.commands.row.leaving q ρ))

theorem installedBodyBodyOnly_pair (V : Run Q r) (q ρ : ℝ)
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    installedBodyBodyOnly V q ρ (Q.load.split.pair u v) =
      Q.load.frame.divide.pair (Q.load.O u) (V.commands.row.bodyAt q ρ v) := by
  let W := QG.Oscillator.waitUnitary 1 (B.prices.travelling R) (q - ρ - loadTime R)
  apply W.injective
  change W (W.symm (x.J.symm (V.commands.row.leaving q ρ (Q.load.split.pair u v)))) = _
  rw [W.apply_symm_apply, V.commands.row.leavingAction, x.J.symm_apply_apply]
  exact (V.commands.row.oldFree _ _ _).symm

/-- A quantitative ordinary power on the full mounted body-only comparison
is sufficient for the installed outgoing field column at every clock offset,
with exactly the same upper bound and no sum over load labels. -/
theorem installedBody_ordinary_power_of_bodyOnly (V : Run Q r) (hR : 0 < R) (q ρ a : ℝ)
    (u : Q.load.H.E) {z : x.H.E}
    (hz : Graph (x.F.energy.power a) (installedBodyBodyOnly V q ρ u) z) :
    ∃ y, Graph (x.F.energy.power a) (x.J.symm (V.commands.row.leaving q ρ u)) y ∧ ‖y‖ = ‖z‖ := by
  let W := QG.Oscillator.waitUnitary 1 (B.prices.travelling R) (q - ρ - loadTime R)
  have hg := travellingPhase_preserves_ordinary_power (B := B) hR (q - ρ - loadTime R) a hz
  refine ⟨W z, ?_, hg.2⟩
  have he := hg.1
  change Graph (x.F.energy.power a) (W (W.symm (x.J.symm (V.commands.row.leaving q ρ u)))) (W z) at he
  rwa [W.apply_symm_apply] at he

private def mountedOldObservable (c : Constants) (R : ℝ) : ShellObservable ℝ where
  value _ k := ∑ i, if outerBand R (frequency c (k i)) then frequency c (k i) else 0
  measurable n := Finset.univ.measurable_sum fun i _ => by
    have h := QG.Scalar.Binding.RowTablePrice.measurable_frequency_at c i
    exact h.ite (h measurableSet_Icc) measurable_const
  perm n σ k := Equiv.sum_comp σ fun i =>
    if outerBand R (frequency c (k i)) then frequency c (k i) else 0

private def mountedOrdinaryObservable (c : Constants) (R : ℝ) : ShellObservable (ℝ × ℝ) where
  value n k := ((mountedOldObservable c R).value n k, (freeTotal c.hbar k).1)
  measurable n := ((mountedOldObservable c R).measurable n).prodMk
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable n))
  perm n σ k := Prod.ext ((mountedOldObservable c R).perm n σ k)
    (congrArg Prod.fst ((ShellObservable.charge c.hbar).perm n σ k))

/-- A polynomial bound on the energy of the nontravelling legs converts a
travelling-charge moment on the same pre-receipt column to its ordinary
energy moment. The support test is on every nonzero shell coefficient;
the travelling vector need not be in any fixed-number subspace. -/
theorem mounted_ordinary_power_of_travelling_and_bodyCap (hR : 0 < R) {a cap : ℝ}
    (ha : 0 ≤ a) (hcap : 0 ≤ cap) {v z : x.H.E}
    (hz : Graph ((B.prices.travelling R).power a) v z)
    (hbody : ∀ n, ∀ᵐ k : Shell n ∂volume, x.F.wave n v k ≠ 0 →
      (freeTotal c.hbar k).1 ≤ cap + c.mass * sectorCharge c R B.prices.edge false n k (fun _ => sc)) :
    ∃ y, Graph (x.F.energy.power a) v y ∧ ‖y‖ ≤ (1 + cap + c.mass) ^ a * ‖z‖ := by
  classical
  let O := mountedOldObservable c R
  let A := mountedOrdinaryObservable c R
  let S := QG.Scalar.Binding.RowTableSpectrum.sectors x
  let T := A.spectral S
  have htr : Transported (B.prices.travelling R) (O.spectral S) (LinearIsometryEquiv.refl ℂ x.H.E) := by
    intro U hU w
    change (B.prices.travelling R).P U w = (O.spectral S).P U w
    apply S.ext
    intro n
    filter_upwards [B.prices.O R hR U hU n w, O.spectral_event S U hU n w] with k h₀ h₁
    funext σ
    change x.F.wave n ((B.prices.travelling R).P U w) k σ =
      S.wave n ((O.spectral S).P U w) k σ
    rw [h₀ σ, h₁]
    change (if O.value n k ∈ U then x.F.wave n w k σ else 0) = _
    by_cases hh : O.value n k ∈ U <;> simp [hh, S, QG.Scalar.Binding.RowTableSpectrum.sectors]
  have hz' := (transportPower htr a v z).mp hz
  have hg := powerMeas a
  have hZ : Graph (T.mult (powerSymbol a ∘ Prod.fst)) v z :=
    (A.spectral_graph S (hg.comp measurable_fst) v z).mpr
      ((O.spectral_graph S hg v z).mp hz')
  let U := {e : ℝ × ℝ | 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ e.2 ≤ cap + c.mass * e.1}
  have hU : MeasurableSet U := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.add (measurable_const.mul measurable_fst))))
  have hsupport : ∀ᵐ e ∂T.law v, e ∈ U := by
    rw [ae_iff]
    apply (lawZero T hU.compl v).mpr
    apply S.ext
    intro n
    have hzero : S.wave n 0 =ᵐ[volume] 0 := by simpa only [zero_smul] using S.wave_smul n 0 v
    filter_upwards [A.spectral_event S Uᶜ hU.compl n v, hbody n, hzero] with k h₀ h₁ hzero
    change S.wave n 0 k = (0 : Spins n → ℂ) at hzero
    rw [h₀, hzero]
    by_cases hw : S.wave n v k = 0
    · rw [hw, ite_self]
    have hpos₀ : 0 ≤ (O.value n k) := by
      change 0 ≤ ∑ i, if outerBand R (frequency c (k i)) then frequency c (k i) else 0
      exact Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        · exact le_rfl
    have hpos₁ : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg _)
    exact ite_eq_right (not_not_intro (show A.value n k ∈ U from ⟨hpos₀, hpos₁, h₁ hw⟩))
  have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hC : 0 ≤ 1 + cap + c.mass := by positivity
  have hDom : ∀ᵐ e ∂T.law v, ‖powerSymbol a e.2‖ ≤ (1 + cap + c.mass) ^ a * ‖powerSymbol a e.1‖ := by
    filter_upwards [hsupport] with e he
    have h₁ : 0 ≤ 1 + e.1 := by linarith [he.1]
    have h₂ : 0 ≤ 1 + e.2 := by linarith [he.2.1]
    have he₂ : 1 + e.2 ≤ (1 + cap + c.mass) * (1 + e.1) := by
      nlinarith only [he.2.2, hm, mul_nonneg hcap he.1, he.1]
    simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h₂ a),
      Real.norm_of_nonneg (Real.rpow_nonneg h₁ a)]
    rw [← Real.mul_rpow hC h₁]
    exact Real.rpow_le_rpow h₂ he₂ ha
  obtain ⟨y, hy, hY⟩ := graphOfDomination (hg.comp measurable_snd) (hg.comp measurable_fst) hZ
    (Real.rpow_nonneg hC a) hDom
  exact ⟨y, (QG.Scalar.Scattering.fock_energy_graph_wave x.F hg v y).mpr
    ((A.spectral_graph S (hg.comp measurable_snd) v y).mp hy), hY⟩

open private freeEnergy_over_mass from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp

/-- On the actual outgoing load, a travelling moment and a coefficient
budget on all remaining momenta supply the ordinary power directly. The
remaining momenta include the filled body, hard shell and marker. -/
theorem installedBody_ordinary_power_of_travelling_and_bodyBudget
    (V : Run Q r) (hR : 0 < R) (q ρ a : ℝ) (u : Q.load.H.E) {cap : ℝ}
    (ha : 0 ≤ a) (hcap : 0 ≤ cap) {z : x.H.E}
    (hz : Graph ((B.prices.travelling R).power a) (x.J.symm (V.commands.row.leaving q ρ u)) z)
    (hbody : ∀ n, ∀ᵐ k : Shell n ∂volume,
      x.F.wave n (x.J.symm (V.commands.row.leaving q ρ u)) k ≠ 0 →
        (∑ i, if outerBand R (frequency c (k i)) then 0 else frequency c (k i)) ≤ cap) :
    ∃ y, Graph (x.F.energy.power a) (x.J.symm (V.commands.row.leaving q ρ u)) y ∧
      ‖y‖ ≤ (1 + c.mass * cap + c.mass) ^ a * ‖z‖ := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  apply mounted_ordinary_power_of_travelling_and_bodyCap (B := B) hR ha (mul_nonneg hm.le hcap) hz
  intro n
  filter_upwards [hbody n] with k hk hnonzero
  have hsplit : Body.energy c k = (mountedOldObservable c R).value n k +
      ∑ i, if outerBand R (frequency c (k i)) then 0 else frequency c (k i) := by
    change (∑ i, frequency c (k i)) =
      (∑ i, if outerBand R (frequency c (k i)) then frequency c (k i) else 0) +
      ∑ i, if outerBand R (frequency c (k i)) then 0 else frequency c (k i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have he := (div_eq_iff hm.ne').mp (freeEnergy_over_mass c k)
  rw [hsplit] at he
  change (freeTotal c.hbar k).1 ≤ c.mass * cap + c.mass * (mountedOldObservable c R).value n k
  rw [he, add_mul, mul_comm _ c.mass, add_comm, mul_comm _ c.mass]
  gcongr
  exact hk hnonzero

end QG.Scalar.Records
