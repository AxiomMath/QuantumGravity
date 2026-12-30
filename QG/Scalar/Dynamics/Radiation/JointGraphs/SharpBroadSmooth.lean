import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalCharge
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalSmooth
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadColumns

/-! Smooth charge multipliers on band-count columns with a uniform free-energy cutoff. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private radialCharge chargePerturbation chargePerturbation_bounds
  perturbedChargeLeg_measurable perturbedChargeLeg_ae_ne perturbedCharge perturbedCharge_append
  charge_threshold_step from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalCharge
open private signedEnergy_value from QG.Scalar.Laboratory.Newton.Probes.NewtonHitBands
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private affineFactor_eq affineTransition_smooth from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
open private boundedSmul from QG.Spectral.Continuous
open private spectralBounded_sum from QG.Scalar.Fields.Occupation.LocalizerSum

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private theorem broad_charge_shell_bounds (c : Constants) (B t D : ℝ) {e : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1) {m : ℕ} (p : Shell m) (hp : (freeTotal c.hbar p).1 ≤ D) :
    (newtonColourCharge c B t).value m p ∈ Icc 0 (|t| * (D / c.mass) + D / c.hbar) ∧
    (perturbedCharge c B t e).value m p ∈ Icc 0 (|t| * (D / c.mass) + D / c.hbar) ∧
    dist ((newtonColourCharge c B t).value m p) ((perturbedCharge c B t e).value m p)
      ≤ e * (D / c.hbar) := by
  let q := (newtonColourCharge c B t).value m p
  let d := ∑ i : Fin m, chargePerturbation e ‖p i‖
  have hPert : (perturbedCharge c B t e).value m p = q + d := by
    change ∑ i : Fin m, (radialCharge c B t ‖p i‖ + chargePerturbation e ‖p i‖) =
      (∑ i : Fin m, radialCharge c B t ‖p i‖) + d
    exact Finset.sum_add_distrib
  have hAbs : (newtonColourCharge c B |t|).value m p = q := by
    simp only [q, newtonColourCharge, sq_abs]
  obtain ⟨hq₀,hq⟩ := newtonColourCharge_bound c B (abs_nonneg t) m p
  rw [hAbs] at hq₀ hq
  have hqD : q ≤ |t| * (D / c.mass) :=
    hq.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (mass_pos c).le) (abs_nonneg t))
  have hpD : ∑ i : Fin m, ‖p i‖ ≤ D / c.hbar := by
    apply (le_div_iff₀ c.quantum).mpr
    rwa [freeTotal_time, ← Finset.mul_sum, mul_comm c.hbar] at hp
  have hd₀ : 0 ≤ d := Finset.sum_nonneg fun i _ =>
    (chargePerturbation_bounds he _ (norm_nonneg (p i))).1
  have hd : d ≤ e * (D / c.hbar) := calc
    d ≤ ∑ i : Fin m, e * ‖p i‖ := by
      apply Finset.sum_le_sum
      intro i _
      unfold chargePerturbation
      exact mul_le_mul_of_nonneg_left
        (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg (p i)))) he
    _ = e * ∑ i : Fin m, ‖p i‖ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpD he
  have hDE : 0 ≤ D / c.hbar := (Finset.sum_nonneg fun i _ => norm_nonneg (p i)).trans hpD
  have hdD : d ≤ D / c.hbar := hd.trans (mul_le_of_le_one_left hDE he₁)
  change q ∈ Icc 0 _ ∧ _ ∈ Icc 0 _ ∧ dist q _ ≤ _
  rw [hPert, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg hd₀]
  exact ⟨⟨hq₀,hqD.trans (le_add_of_nonneg_right hDE)⟩,
    ⟨add_nonneg hq₀ hd₀, add_le_add hqD hdD⟩, hd⟩

private theorem broad_charge_energy_diff (c : Constants) (A B : ShellObservable ℝ) {f g : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (D : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ m (p : Shell m), (freeTotal c.hbar p).1 ≤ D → ‖f (A.value m p) - g (B.value m p)‖ ≤ η) :
    ‖((A.spectral completedSectors).bounded f - (B.spectral completedSectors).bounded g) *
      Spectral.P (H := completedHilbert) (base c).F.energy (Iic D)‖ ≤ η := by
  have hEnergy : Spectral.P (H := completedHilbert) (base c).F.energy (Iic D) =
      ((newtonHitSignedEnergy c 1).spectral completedSectors).P (Iic D) :=
    newton_hit_energy_lower_ray c D
  rw [hEnergy]
  let S := completedSectors
  let E := newtonHitSignedEnergy c 1
  let J : ShellObservable (ℝ × ℝ × ℝ) :=
    { value := fun m p => (E.value m p, A.value m p, B.value m p)
      measurable := fun m => (E.measurable m).prodMk ((A.measurable m).prodMk (B.measurable m))
      perm := fun m σ p => by rw [E.perm m σ p, A.perm m σ p, B.perm m σ p] }
  let j (p : ℝ × ℝ × ℝ) : ℂ := f p.2.1 - g p.2.2
  let u (p : ℝ × ℝ × ℝ) : ℂ := if p.1 ≤ D ∧ ‖j p‖ ≤ η then j p else 0
  have hj : Measurable j :=
    (hf.1.comp measurable_snd.fst).sub (hg.1.comp measurable_snd.snd)
  have hu (p : ℝ × ℝ × ℝ) : ‖u p‖ ≤ η := by
    unfold u
    split_ifs with hp
    · exact hp.2
    · simpa only [norm_zero] using hη
  have hub : IsBoundedBorel u :=
    ⟨hj.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le hj.norm measurable_const)) measurable_const, η, hu⟩
  have hEq : ((J.spectral S).bounded u) =
      ((A.spectral S).bounded f - (B.spectral S).bounded g) * (E.spectral S).P (Iic D) := by
    apply ContinuousLinearMap.ext
    intro v
    apply S.ext
    intro m
    let w := (E.spectral S).P (Iic D) v
    let a := (A.spectral S).bounded f w
    let b := (B.spectral S).bounded g w
    have hs : S.wave m (a - b) =ᵐ[volume] S.wave m a - S.wave m b := by
      have hneg : S.wave m (-b) =ᵐ[volume] -S.wave m b := by
        simpa only [neg_one_smul] using S.wave_smul m (-1 : ℂ) b
      simpa only [sub_eq_add_neg] using
        (S.wave_add m a (-b)).trans (EventuallyEq.rfl.add hneg)
    change S.wave m ((J.spectral S).bounded u v) =ᵐ[volume] S.wave m (a - b)
    have hQ := E.spectral_event S (Iic D) measurableSet_Iic m v
    change ∀ᵐ p ∂volume, S.wave m w p = if E.value m p ≤ D then S.wave m v p else 0 at hQ
    filter_upwards [J.spectral_bounded S hub m v, hs, A.spectral_bounded S hf m w,
      B.spectral_bounded S hg m w, hQ] with p hJ hsub ha hb hw
    change S.wave m a p = f (A.value m p) • S.wave m w p at ha
    change S.wave m b p = g (B.value m p) • S.wave m w p at hb
    rw [hJ, hsub, Pi.sub_apply, ha, hb, hw]
    by_cases hp : E.value m p ≤ D
    · have he : (freeTotal c.hbar p).1 ≤ D := by
        simpa only [E, signedEnergy_value, one_mul] using hp
      simp only [u, J, j, hp, h m p he, and_self, ite_true, sub_smul]
    · simp only [u, J, hp, false_and, ite_false, zero_smul, smul_zero, sub_zero]
  rw [← hEq]
  exact boundedNorm _ hub hη hu

/-- Any bounded Borel multiplier of the colour charge commutes with every physical energy event. -/
theorem broad_colour_charge_commute_energy (c : Constants) (B t : ℝ)
    {Y : Set ℝ} (hY : MeasurableSet Y) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (Spectral.P (H := completedHilbert) (base c).F.energy Y) (((newtonColourCharge c B t).spectral completedSectors).bounded f) :=
  bounded_commutes_of_events _ _ (fun _ hE =>
    shell_commute completedSectors (ShellObservable.charge c.hbar) (newtonColourCharge c B t)
      (measurable_fst hY) hE) hf

private theorem colour_symbol_borel {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hb : ∃ M : ℝ, ∀ q, |χ q| ≤ M) : IsBoundedBorel (fun q => (χ q : ℂ)) := by
  obtain ⟨M,hM⟩ := hb
  exact ⟨(Complex.continuous_ofReal.comp hχ).measurable, M, fun q => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM q⟩

variable {ι : Type} {U V : Set Space3} {hV : MeasurableSet V}
    {n k : ℕ} {X : ι → Op completedHilbert}

/-- On a common finite energy window, a bounded continuous charge profile
preserves both the band-count cutoff and uniform selected occupation. -/
theorem BroadColumns.charge (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (c : Constants) (B t D : ℝ) (hD : 0 < D)
    (hE : ∀ i, Spectral.P (H := completedHilbert) (base c).F.energy (Iic D) * X i = X i)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hb : ∃ M : ℝ, ∀ q, |χ q| ≤ M) :
    BroadColumns U hV n k (fun i =>
      ((newtonColourCharge c B t).spectral completedSectors).bounded (fun q => (χ q : ℂ)) * X i) := by
  let A := newtonColourCharge c B t
  let S := completedSectors
  let f (q : ℝ) : ℂ := (χ q : ℂ)
  let T := (A.spectral S).bounded f
  have hfcont : Continuous f := Complex.continuous_ofReal.comp hχ
  have hf : IsBoundedBorel f := colour_symbol_borel hχ hb
  have hQ : Commute (broadBandQ hV n) T :=
    bounded_commutes_of_events (A.spectral S) _ (fun _ hE =>
      broad_band_shell_commute hV n A hE) hf
  obtain ⟨C, hC, hBound⟩ := hX.bounded
  change BroadColumns U hV n k (fun i => T * X i)
  refine ⟨⟨(‖T‖ + 1) * C, by positivity, fun i => (norm_mul_le _ _).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hBound i) (norm_nonneg _) (by positivity))⟩,
    fun i => by rw [← mul_assoc, hQ.eq, mul_assoc, hX.count], ?_⟩
  apply NewtonHitUniform.approx
  intro ε hε
  let η := ε / C
  have hη : 0 < η := div_pos hε hC
  let K := D / c.hbar
  have hK : 0 ≤ K := div_nonneg hD.le c.quantum.le
  let N := |t| * (D / c.mass) + K
  obtain ⟨ρ, hρ, hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 N) hfcont.continuousOn)
    (η / 2) (half_pos hη)
  let e := min 1 (ρ / (K + 1) / 2)
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have he₁ : e ≤ 1 := min_le_left _ _
  have heρ : e * K < ρ := by
    calc
      e * K ≤ e * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le
      _ ≤ (ρ / (K + 1) / 2) * (K + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ρ / 2 := by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity : K + 1 ≠ 0)]
      _ < ρ := half_lt_self hρ
  let P := perturbedCharge c B t e
  obtain ⟨d, a, z, hStep⟩ := charge_threshold_step hχ N (half_pos hη)
  let g (j : Fin d) : ℝ → ℂ := z j • ind (Iic (a j))
  have hg (j : Fin d) : IsBoundedBorel (g j) := bbSmul (z j) (indBB measurableSet_Iic)
  obtain ⟨hSum, hCalc⟩ := spectralBounded_sum (P.spectral S) Finset.univ g hg
  let R (j : Fin d) : Op completedHilbert := (P.spectral S).P (Iic (a j))
  have hRay (j : Fin d) : (P.spectral S).bounded (g j) = z j • R j := by
    apply ContinuousLinearMap.ext
    intro v
    rw [boundedSmul (P.spectral S) (z j) (indBB measurableSet_Iic) v,
      boundedInd (P.spectral S) measurableSet_Iic]
    rfl
  have hApprox : ‖(T - ∑ j, z j • R j) * Spectral.P (H := completedHilbert) (base c).F.energy (Iic D)‖ ≤ η := by
    simp_rw [← hRay]
    rw [← hCalc]
    apply broad_charge_energy_diff c A P hf hSum D hη.le
    intro m p hp
    obtain ⟨hq, hP, hdifference⟩ := broad_charge_shell_bounds c B t D he.le he₁ p hp
    have hNear : ‖f (A.value m p) - f (P.value m p)‖ ≤ η / 2 := by
      rw [← dist_eq_norm]
      exact (hClose _ hq _ hP (hdifference.trans_lt heρ)).le
    have hStep' : ‖f (P.value m p) - (∑ j, g j) (P.value m p)‖ ≤ η / 2 := by
      simpa only [Finset.sum_apply, f, g, Pi.smul_apply, ind, indicator_apply, mem_Iic,
        Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hStep _ hP
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (P.value m p)) _).trans
      ((add_le_add hNear hStep').trans_eq (add_halves _))
  have hUniform (j : Fin d) : NewtonHitUniform U k (fun i => R j * X i) :=
    (hX.ray hU P _ (perturbedChargeLeg_measurable c B t e)
      (perturbedCharge_append c B t e)
      (Or.inr fun q => (perturbedChargeLeg_ae_ne c B t he q).mono fun _ hq _ => hq)
      (fun _ => a j)).uniform
  refine ⟨fun i => ∑ j, z j • (R j * X i),
    NewtonHitUniform.sum Finset.univ _ (fun j _ => (hUniform j).smul (z j)), fun i => ?_⟩
  calc
    _ = ‖((T - ∑ j, z j • R j) * Spectral.P (H := completedHilbert) (base c).F.energy (Iic D)) * X i‖ := by
      rw [mul_assoc, hE, sub_mul, Finset.sum_mul]
      simp only [smul_mul_assoc]
    _ ≤ η * C := (norm_mul_le _ _).trans (mul_le_mul hApprox (hBound i) (norm_nonneg _) hη.le)
    _ = ε := div_mul_cancel₀ _ hC.ne'

/-- The two smooth factors preserve the band-count columns on a common finite energy window. -/
theorem BroadColumns.smooth (hX : BroadColumns U hV n k X) (hU : U ⊆ V)
    (c : Constants) (D : ℝ) (hD : 0 < D)
    (hE : ∀ i, Spectral.P (H := completedHilbert) (base c).F.energy (Iic D) * X i = X i)
    {δ a l : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hl : 2 ≤ l) (B s : ℝ) :
    BroadColumns U hV n k (fun i => newtonGlobalSmooth c δ a B s l * X i) := by
  let ψ := newtonColourAffineFactor δ l
  have hψ : Continuous ψ := by
    change Continuous (newtonColourAffineFactor δ l)
    rw [affineFactor_eq]
    exact affineTransition_smooth.continuous.comp (continuous_const.mul continuous_id)
  have hbψ : ∃ M : ℝ, ∀ q, |ψ q| ≤ M := ⟨1, newtonColourAffineFactor_abs_le_one δ l⟩
  let F := ((newtonColourCharge c B (l^32/s)).spectral completedSectors).bounded
    (fun q => (ψ q : ℂ))
  have hAffine : BroadColumns U hV n k (fun i => F * X i) :=
    hX.charge hU c B (l^32/s) D hD hE hψ hbψ
  have hComm : Commute (Spectral.P (H := completedHilbert) (base c).F.energy (Iic D)) F :=
    broad_colour_charge_commute_energy c B (l^32/s) measurableSet_Iic (colour_symbol_borel hψ hbψ)
  have hF (i : ι) : Spectral.P (H := completedHilbert) (base c).F.energy (Iic D) * (F * X i) = F * X i := by
    rw [← mul_assoc, hComm.eq, mul_assoc, hE i]
  have hLog := hAffine.charge hU c B (1/s) D hD hF
    (newtonColourFactor_smooth hδ ha hl).1.continuous ⟨1, newtonColourLogFactor_abs_le_one δ a l⟩
  simpa only [newtonGlobalSmooth, mul_assoc, F, ψ] using hLog

end QG.Scalar.Dynamics.Radiation
