import QG.Scalar.Scattering.LateTime.Groups.LateNonlinear
import QG.Scalar.Scattering.LateTime.Waves.LateEstimates
import QG.Scalar.Scattering.LateTime.Waves.LateTaylorPair
import QG.Scalar.Scattering.LateTime.Waves.LateLinearEntry
import QG.Scalar.Scattering.LateStationary

/-! The measured identity comparison. In every channel with one occupation
two the estimate follows directly from the exact count transport. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem late_pair_error (X Y Z W U V : ℂ) {a C D E F : ℝ} {q b k : ℕ}
    (ha : 0 < a) (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ E) (hf : 0 ≤ F)
    (hX : ‖X-Y‖ ≤ C * a^k) (hY : ‖Y-U-V‖ ≤ D * a^k * (1+|Real.log a|)^q)
    (hV : ‖V-W‖ ≤ E * a^k) (hZ : ‖Z-U-W‖ ≤ F * a^k * (1+|Real.log a|)^b) :
    ‖X-Z‖ ≤ (C+D+E+F) * a^k * (1+|Real.log a|)^(max q b) := by
  have hbase : 1 ≤ (1+|Real.log a|)^(max q b) :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  rw [show X-Z = (X-Y) + (Y-U-V) + (V-W) - (Z-U-W) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  have h₁ := hX.trans (le_mul_of_one_le_right (mul_nonneg hc (pow_nonneg ha.le _)) hbase)
  have h₂ := hY.trans (late_log_widen ha hd (le_max_left q b))
  have h₃ := hV.trans (le_mul_of_one_le_right (mul_nonneg he (pow_nonneg ha.le _)) hbase)
  have h₄ := hZ.trans (late_log_widen ha hf (le_max_right q b))
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by ring)

namespace RadialRegistration.Calibrated

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {w : Field x} {z : Residues p f w}
    {W : RadialDelay.Windows} {start : ℝ} {r s : ℕ}

set_option maxHeartbeats 700000 in
/-- All four errors are on the same generator graph, measured ends and
shrinking angular gate. Only the products shorter than both occupations
need a further late-time estimate. -/
theorem late_identity (h : Calibrated p A f W start) (M : Ends z)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) {b : ℕ} {H : ℝ}
    (hshort : LateShortProducts p A R.ϑ R.bands r s b H) :
    ∃ q : ℕ, LateIdentity M r s q (max H (3*(((r+s:ℕ):ℝ)+113)+1)) := by
  obtain ⟨j,hj⟩ := hshort.nonlinear h.core hp.rows hr
  obtain ⟨l,hl⟩ := late_stationary h.core h.generator hp.ordinary hr hs
  refine ⟨max j l,fun {P} {Q} hard {F} {G} hF hG => ?_⟩
  obtain ⟨ρ₁,_,C,hC,hpoly⟩ := h.late_taylor_pair M R hp hmap hgain hprice hr hs hard hF hG (r+s)
  obtain ⟨ρ₂,_,E,hE,hlin⟩ := late_linear_pair R.low hp h.core h.generator hr hs hard hF hG (r+s)
  obtain ⟨ρ₃,_,hnl⟩ := hj hard hF hG
  let ρ := max (max ρ₁ ρ₂) ρ₃
  obtain ⟨D,hD,hbound⟩ := hnl ρ (le_max_right _ _)
  obtain ⟨K,hK,hstat⟩ := hl hard hF hG
  let H' := max H (3*(((r+s:ℕ):ℝ)+113)+1)
  have hw : 3*(((r+s:ℕ):ℝ)+113)+1 ≤ H' := le_max_right _ _
  have hw' : 3*(((r+s:ℕ):ℝ)+8)+1 ≤ H' := le_trans (by linarith) hw
  refine ⟨C+D+E+K,by positivity,?_⟩
  filter_upwards [hpoly ρ ((le_max_left _ _).trans (le_max_left _ _)),
    hlin ρ ((le_max_right _ _).trans (le_max_left _ _)),hbound,hstat,Ioo_mem_nhdsGT one_pos]
    with a ht he hd hk ha
  intro t hlen u hu v hv
  obtain ⟨X⟩ := ht.1
  obtain ⟨y,hy,hl₁⟩ := he X u hu v hv
  have hlength : a^(-H) ≤ t.length :=
    (Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2.le
      (neg_le_neg (show H ≤ H' from le_max_left _ _))).trans hlen
  exact late_pair_error _ _ _ _ _ _ ha.1 hC hD hE hK
    (ht.2 X H' hw t hlen u hu v hv) (hd X u hu v hv t hlength)
    (hl₁ H' hw' t hlen) (hk u hu v hv y hy)

/-- The full identity-to-stationary comparison when r or s equals two,
including the complete degree-four and degree-five identity readings. -/
theorem late_identity_two (h : Calibrated p A f W start) (M : Ends z)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (h₂ : r = 2 ∨ s = 2) :
    ∃ q : ℕ, LateIdentity M r s q (3*(((r+s:ℕ):ℝ)+113)+1) := by
  have hshort : LateShortProducts p A R.ϑ R.bands r s 0 0 := by
    intro P Q hard F G hF hG
    refine ⟨1,one_pos,fun _ _ => ⟨0,le_rfl,Eventually.of_forall ?_⟩⟩
    intro a T u hu v hv t ht i j h₁ h₃
    omega
  rw [← max_eq_right (by positivity : (0:ℝ) ≤ 3*(((r+s:ℕ):ℝ)+113)+1)]
  exact h.late_identity M R hp hmap hgain hprice hr hs hshort

end RadialRegistration.Calibrated
end QG.Scalar.Scattering
