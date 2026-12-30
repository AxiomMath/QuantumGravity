import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawGroup
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadInnerZero

/-! Compare the unmasked zero-ray colour to the local generator using the
same ordered contacts on every retained near shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

open private broad_newton_split from QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadContactSum

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

theorem BroadInputs.flatLocal_of_near {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hNear : ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (I : Finset ℕ),
      (∀ i ∈ I, L n^(98/100:ℝ) ≤ r (Z.window.d+i) ∧ r (Z.window.d+i) ≤ L n^(102/100:ℝ) ∧
        r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i)) →
      ∀ T : ℕ → Module.End ℂ EnergyCore,
        (∀ i ∈ I, BroadTaylorRow cube Z.window i δ a (r (j n)) hl hf (T i)) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := broadNewtonSum Y (2*L n^(201/200:ℝ)) 0 false I
      ‖S (U (v n).1) - U (∑ i ∈ I, (T i (v n)).1)‖ ≤
        L n^(-9305/10000:ℝ)*R n^(3/2:ℝ)*D n) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool) (P : Module.End ℂ EnergyCore),
        BroadContactSum cube Z.window δ a (j n) b hl hf P →
      ∀ G : BroadRawGroup Y false b 0,
      let S := completedSectors.scaling (L n)
      let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
      ∃ x z : completedHilbert.E,
        Graph G.generator.operator (U (v n).1) x ∧
        Graph (F b).generator.operator (S (v n).1) z ∧
        ‖x - U (S.symm z) - U (P (v n)).1‖ ≤ 2*(L n^(-93/100:ℝ)*R n^(3/2:ℝ)*D n) := by
  obtain ⟨Q₀⟩ := broad_pure_extension cube Z.window
  filter_upwards [h.1, hL.eventually broad_mixed_absorb, hm, hNear,
    BroadInputs.incident Y hL h, BroadInputs.missed Y hL hy.centre h,
    BroadInputs.eitherFarSum Y false (v := v) hL hδ ha hy hI hw h,
    BroadInputs.eitherRemainders Y false Q₀ hL hδ ha hy h,
    BroadInputs.eitherRemoved Y false Q₀ (v := v) hL hy hw h]
    with n hR absorb hm near inc miss far remainder removed
  intro hN hl hf b P hp G S U
  obtain ⟨I, hKeep, z, w, hz, hw, hRest⟩ := remainder 0 b
  obtain ⟨u, d, hu, hd, hTail⟩ := removed hN 0 b
  let E := 2*L n^(201/200:ℝ)
  let A := broadNewtonSum Y E 0 false
  have hFinite : ‖(A I (U (v n).1) - U (S.symm (A I (S (v n).1)))) - U (P (v n)).1‖ ≤
      2*(L n^(-96/100:ℝ)*R n^(3/2:ℝ)*D n) +
        2*(L n^(-9305/10000:ℝ)*R n^(3/2:ℝ)*D n) := by
    obtain ⟨I',hI',T,Q,hT,hQ,rfl⟩ := hp
    let cut (k : ℕ) := r (Z.window.d+k)
    let K := I.filter fun k => cut k < L n^(102/100:ℝ)
    let J := K.filter fun k => cut k < L n^(98/100:ℝ)
    let M := K.filter fun k => L n^(98/100:ℝ) ≤ cut k
    let N' := I.filter fun k => L n^(102/100:ℝ) ≤ cut k
    let K' := I'.filter fun k => cut k < L n^(102/100:ℝ)
    let M' := K'.filter fun k => L n^(98/100:ℝ) ≤ cut k
    let N'' := I'.filter fun k => L n^(102/100:ℝ) ≤ cut k
    have hE : 0 ≤ E := by unfold E; positivity
    have hUpper : L n^(98/100:ℝ) ≤ L n^(102/100:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    have hMember (k : ℕ) (hk : L n^(98/100:ℝ) ≤ cut k) : k ∈ I ↔ k ∈ I' := by
      have hz : r 0 ^ (2/3 : ℝ) ≤ r (Z.window.d+k) := by
        rw [show r 0 = 1 from rfl, Real.one_rpow]
        exact one_le_pow₀ (by norm_num)
      have hj : r (j n) ^ (2/3 : ℝ) ≤ r (Z.window.d+k) := hm.trans hk
      rw [hKeep, hI']
      simp only [newtonRawKeep, hz, hj, and_true]
    have hM_eq : M = M' := by
      ext k
      simp only [M, M', K, K', Finset.mem_filter]
      by_cases hk : L n^(98/100:ℝ) ≤ cut k
      · rw [hMember k hk]
      · simp only [hk, and_false]
    have hN_eq : N' = N'' := by
      ext k
      simp only [N', N'', Finset.mem_filter]
      by_cases hk : L n^(102/100:ℝ) ≤ cut k
      · rw [hMember k (hUpper.trans hk)]
      · simp only [hk, and_false]
    change (∀ k ∈ M', BroadTaylorRow cube Z.window k δ a (r (j n)) hl hf (T k)) at hT
    change (∀ k ∈ N'', BroadLowRow cube Z.window k hl hf (Q k)) at hQ
    rw [← hM_eq] at hT
    rw [← hN_eq] at hQ
    have hK (k) (hk : k ∈ K) := (Finset.mem_filter.mp hk).2.le
    have hJ (k) (hk : k ∈ J) := (Finset.mem_filter.mp hk).2.le
    have hM (k) (hk : k ∈ M) :
        L n^(98/100:ℝ) ≤ cut k ∧ cut k ≤ L n^(102/100:ℝ) ∧
          r (j n)^(2/3:ℝ) ≤ cut k := by
      obtain ⟨hk, hs⟩ := Finset.mem_filter.mp hk
      exact ⟨hs, hK k hk, hm.trans hs⟩
    have hFar (k) (hk : k ∈ N') :
        L n^(102/100:ℝ) ≤ cut k ∧ cut k ≤ L n^32 :=
      ⟨(Finset.mem_filter.mp hk).2, ((hKeep k).mp (Finset.mem_filter.mp hk).1).2⟩
    have hNearPrice := near hl hf M hM T hT
    have hFarPrice := far hl hf 0 N' hFar Q hQ
    have hSplit : A I = A K + A N' ∧ A K = A J + A M :=
      broad_newton_split Y (L n) E 0 I false
    have hMoved : A I = A J + A M + A N' := by
      rw [hSplit.1,hSplit.2]
    change ‖(A I (U (v n).1) - U (S.symm (A I (S (v n).1)))) -
      U (((∑ k ∈ M', T k) + ∑ k ∈ N'', Q k) (v n)).1‖ ≤ _
    rw [← hM_eq, ← hN_eq]
    simp only [LinearMap.add_apply,LinearMap.sum_apply,Submodule.coe_add,Submodule.coe_sum]
    refine broad_three_part S U _ _ _ _ _ _ _ _ (miss hE 0 false J hJ)
      (inc hE 0 false K hK) hNearPrice hFarPrice ?_
    nth_rw 1 [hMoved]
    nth_rw 1 [hSplit.1]
    simp only [add_apply]
    rfl
  let T := broadRemainder Y Q₀ (L n^32) 0 b
  obtain ⟨x,z',hx,hz',hBound⟩ := broad_limit_pair S U
    (fun k => Y.A false b k 0 (U (v n).1)) (fun k => Y.A false b k 0 (S (v n).1))
    (fun k => T false k (U (v n).1)) (fun k => T false k (S (v n).1)) hz hw hu hd
    (A I (U (v n).1) - U (S.symm (A I (S (v n).1)))) (P (v n)).1 hRest hFinite hTail
  have hD : 0 ≤ D n := (norm_nonneg _).trans hR.2.2
  have hAbs := absorb hR.1 hD
  refine ⟨x,z',G.limit _ _ hx,broad_inner_zero Y hF b _ _ hz',hBound.trans (?_ : _ ≤ _)⟩
  calc
    _ ≤ L n^(-93/100:ℝ)*R n^(3/2:ℝ)*D n := by
      simpa only [add_assoc,mul_assoc] using hAbs
    _ ≤ _ := by
      rw [two_mul]
      exact le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hl) _)
          (Real.rpow_nonneg (zero_le_one.trans hR.1) _)) hD)

end QG.Scalar.Dynamics.Radiation
