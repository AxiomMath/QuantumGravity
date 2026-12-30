import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalSmooth
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRegion

/-! Position of the whole masked Newton row from the finite tests of
its smooth active shells. Both replacements retain the number cut. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

private theorem global_sum_near {L : ℝ} (hL : 32 ≤ L) (s : Finset ℕ)
    (hc : (s.card : ℝ) ≤ L) (R : Op completedHilbert) (hR : ∀ v, ‖R v‖ ≤ ‖v‖)
    (u : completedHilbert.E) (v : ℕ → completedHilbert.E)
    (hDiff : ‖u - ∑ i ∈ s, v i‖ ≤ 3 * (L^2)⁻¹)
    (hTerm : ∀ i ∈ s, ‖R (v i) - v i‖ ≤ (L^8)⁻¹ * L) :
    ‖R u - u‖ ≤ L⁻¹/4 := by
  have hOne : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 32).trans hL
  have hL₀ := zero_lt_one.trans_le hOne
  let w := ∑ i ∈ s, v i
  have hSum : ‖R w - w‖ ≤ (L^2)⁻¹ := by
    simp only [w,map_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ hTerm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ L * ((L^8)⁻¹ * L) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (L^6)⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ (pow_pos hL₀ _) (pow_le_pow_right₀ hOne (by decide : 2 ≤ 6))
  calc
    _ = ‖R (u-w) + (R w - w) - (u-w)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖R (u-w)‖ + ‖R w - w‖ + ‖u-w‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 3*(L^2)⁻¹ + (L^2)⁻¹ + 3*(L^2)⁻¹ :=
      add_le_add (add_le_add ((hR _).trans hDiff) hSum) hDiff
    _ = 7 * (L^2)⁻¹ := by ring
    _ ≤ L/4 * (L^2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

/-- For an incident column x, first take the interval-supported column y,
then the selected column v. The exact removal of the two discontinuous
masks is needed only on y. The spatial tests are needed only on v. -/
theorem newton_global_raw {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {ε Ec δ a : ℝ}
      {Z : Choice c cube 25 ε j₀ W} (Y : NewtonRows Z visible Ec δ a),
      ∀ {b : ℝ}, 0 < b → ∀ᶠ L : ℝ in atTop, ∀ d ≥ b*L,
      ∀ (z : Bool) (j' : ℕ) (near : Op completedHilbert), (∀ u, ‖near u‖ ≤ ‖u‖) →
      let w := Z.window
      let n := ⌈L^4⌉₊
      let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      let F := Y.A true z n j'
      let B := Y.mask j'
      let S i := newtonGlobalSmooth c δ a (r j') (r (w.d+i)) (w.J i)
      let T := w.datedShell completedSectors (Y.U (2*d))
      ∀ x y v : completedHilbert.E, finiteCount (base c) n x →
        finiteCount (base c) n y → finiteCount (base c) n v →
        (base c).F.energy.P (newtonColourBand d 3) x = x → ‖x‖ ≤ L →
        ‖x-y‖ ≤ 5*(L^8)⁻¹*L → ‖y-v‖ ≤ 5*(L^8)⁻¹*L →
        (∀ i, newtonRawKeep w.d z j' i → r (w.d+i) ≤ L^32 →
          r (w.d+i) < L*(w.J i)^32 → ‖B i x‖ ≤ 5*(L^8)⁻¹*L) →
        (∀ i, newtonProfileRegion w z L i →
          P (B i (T i (B i y))) = P (S i (T i (S i y)))) →
        (∀ i, newtonProfileRegion w z L i →
          let u := P (S i (T i (S i v)))
          ‖near u - u‖ ≤ (L^8)⁻¹ * L) →
        ‖near (F x) - F x‖ ≤ L⁻¹/4 := by
  obtain ⟨h₀,h₁⟩ := profile_edges c
  have hρ := (profile_spec c).1
  filter_upwards [newton_profile_right cube c (ramp c) hρ h₀ h₁] with j₀ right
  intro W visible ε Ec δ a Z Y b hb
  obtain ⟨d₀,energy⟩ := eventually_atTop.mp (newton_global_energy Z.window)
  filter_upwards [right Z.scheduled Z.start Y.windows,
    newton_profile_tail_sum cube c (ramp c) hρ h₀ h₁, newton_profile_cardinality zero_lt_one,
    eventually_ge_atTop (d₀/b), eventually_ge_atTop (32:ℝ)]
    with L pay tail card hLarge hL d hd z j' near hNear w n P F B S T x y v hx hy hv
      hBand hNorm hxy hyv hInactive hEq hTest
  have hOne : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 32).trans hL
  have hL₀ := zero_lt_one.trans_le hOne
  have hd₀ := (mul_pos hb hL₀).trans_le hd
  have hD : 0 ≤ 2*d := by positivity
  let Q : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
  let D : Op completedHilbert := (base c).F.energy.P (Iic (2*d))
  have hFix := energy d (((div_le_iff₀ hb).mp hLarge).trans ((mul_comm L b).trans_le hd))
    (Y.masks j') (Y.masked z j') n x hx hBand
  have hP : P (F x) = F x := hFix.2.1
  have hDx : (D * F * D) x = F x := hFix.2.2
  obtain ⟨I,hI,hTail⟩ := tail w Y.windows (Y.masks j') (newtonRawKeep w.d z j')
  let s := I.filter fun i => L*(w.J i)^32 ≤ r (w.d+i)
  have hActive (i : ℕ) (hi : i ∈ s) : newtonProfileRegion w z L i := by
    obtain ⟨hi,hlo⟩ := Finset.mem_filter.mp hi
    obtain ⟨keep,hhi⟩ := (hI i).mp hi
    exact ⟨keep.1,hlo,hhi⟩
  have hS (i : ℕ) : NewtonColourMask c (S i) := newton_global_smooth_mask _ _ _ _ _ _
  let A := ∑ i ∈ I, B i * T i * B i * Q
  let V (i : ℕ) := if L*(w.J i)^32 ≤ r (w.d+i) then B i y else 0
  have hV (i : ℕ) (hi : i ∈ I) : ‖B i x - V i‖ ≤ 5*(L^8)⁻¹*L := by
    unfold V
    split
    · rw [← map_sub]
      exact ((Y.masks j' i).contract _).trans hxy
    · rename_i h
      rw [sub_zero]
      exact hInactive i ((hI i).mp hi).1 ((hI i).mp hi).2 (lt_of_not_ge h)
  have hShort : (L^3)⁻¹*L = (L^2)⁻¹ := by field_simp
  have hFirst : ‖F x - A x‖ ≤ (L^2)⁻¹ := by
    have h : ‖D * F * D - A‖ ≤ (L^8)⁻¹ := hTail hD ((Y.masked z j').window (2*d) hD n)
    rw [← hDx, ← sub_apply]
    exact ((D * F * D - A).le_of_opNorm_le h x).trans ((mul_le_mul
      (inv_anti₀ (pow_pos hL₀ _) (pow_le_pow_right₀ hOne (by decide : 3 ≤ 8)))
      hNorm (norm_nonneg _) (by positivity)).trans_eq hShort)
  let rB := ∑ i ∈ s, B i (T i (B i y))
  have hSecond : ‖A x - rB‖ ≤ (L^2)⁻¹ := by
    have hSum : (∑ i ∈ I, B i (T i (Q (V i)))) = rB := by
      rw [show rB = ∑ i ∈ I, if L*(w.J i)^32 ≤ r (w.d+i) then B i (T i (B i y)) else 0
        from Finset.sum_filter _ _]
      apply Finset.sum_congr rfl
      intro i _
      unfold V
      by_cases hi : L*(w.J i)^32 ≤ r (w.d+i)
      · simp only [ite_eq_left hi,show Q (B i y) = B i y from (Y.masks j' i).count hy]
      · simp only [ite_eq_right hi,map_zero]
    rw [← hSum]
    exact (pay _ hD B (Y.masks j') I (fun i hi => ((hI i).mp hi).2) x V L hL₀.le hV).trans_eq hShort
  let rS (u : completedHilbert.E) := ∑ i ∈ s, S i (T i (S i u))
  have hThird : ‖rS y - rS v‖ ≤ (L^2)⁻¹ := by
    have h := pay _ hD S hS s (fun i hi => (hActive i hi).2.2) y (fun i => S i v) L hL₀.le
      (fun i _ => by rw [← map_sub]; exact ((hS i).contract _).trans hyv)
    have hQ (i : ℕ) : Q (S i v) = S i v := (hS i).count hv
    change ‖(∑ i ∈ s, S i * T i * S i * Q) y - ∑ i ∈ s, S i (T i (Q (S i v)))‖ ≤
      (L^3)⁻¹ * L at h
    simp only [_root_.sum_apply,mul_apply_eq_comp,show Q y = y from hy,hQ,hShort] at h
    exact h
  have hBoth : P rB = P (rS y) := by
    simp only [rB,rS,map_sum]
    exact Finset.sum_congr rfl fun i hi => hEq i (hActive i hi)
  have hProject (u v : completedHilbert.E) : ‖P u - P v‖ ≤ ‖u-v‖ := by
    rw [← map_sub]
    exact (fromSpectral (base c).F.energy).contract measurableSet_Icc _
  have hc : (s.card:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using card w.d s (fun i hi => (hActive i hi).2.2)
  refine global_sum_near hL s hc near hNear (F x) (fun i => P (S i (T i (S i v)))) ?_
    (fun i hi => hTest i (hActive i hi))
  rw [← map_sum]
  change ‖F x - P (rS v)‖ ≤ _
  calc
    _ ≤ ‖F x - P rB‖ + ‖P rB - P (rS v)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((L^2)⁻¹ + (L^2)⁻¹) + (L^2)⁻¹ := by
      refine add_le_add ?_ ?_
      · rw [← hP]
        exact (hProject _ _).trans ((norm_sub_le_norm_sub_add_norm_sub _ (A x) _).trans
          (add_le_add hFirst hSecond))
      · rw [hBoth]
        exact (hProject _ _).trans hThird
    _ = _ := by ring

end QG.Scalar.Fields
