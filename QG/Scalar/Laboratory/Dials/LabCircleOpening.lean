import QG.Scalar.Laboratory.Dials.LabCirclePotentialRows

/-! Transfer a bounded opening through the addressed clock lift. Compare
before and after compression using the same ordinary clock columns. -/

noncomputable section

open AddCircle MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step Frequency)

open private clockFrequencyIndex from QG.Scalar.Laboratory.Dials.LabCircleWeight
open private labCircleLiftColumn_fourierLp from QG.Scalar.Laboratory.Dials.LabCirclePotentialRows
open private labCircleFrequency_sum from QG.Scalar.Laboratory.Dials.LabCirclePotentialRows

local instance labOpeningFourierPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {r : ℕ}

private abbrev LabHaar := Lp x.H.E 2 (@haarAddCircle 16 _)

private theorem labFourier_compLp (R : Op x.H) (f : LabHaar (x := x)) (n : ℤ) :
    fourierCoeff (R.compLp f) n = R (fourierCoeff f n) := by
  have hi : Integrable (fun z : AddCircle (16 : ℝ) => f z) haarAddCircle :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  rw [fourierCoeff, fourierCoeff, ← R.integral_comp_comm (hi.fourier_smul (-n))]
  apply integral_congr_ae
  filter_upwards [R.coeFn_compLp f] with z hz
  change R.compLp f z = R (f z) at hz
  rw [hz, map_smul]

private theorem labDial_fourier_sum_sq_le (f : LabHaar (x := x)) :
    ∑ k : Frequency r, ‖fourierCoeff f (clockFrequencyIndex k)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let q := labVectorFourierModes_complete.linearIsometryEquiv f
  have hnorm := lp.hasSum_norm (p := 2) (by norm_num) q
  have hs : HasSum (fun n => ‖fourierCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, q, labVectorFourierMode_coeff,
      LinearIsometryEquiv.norm_map] using hnorm
  rw [labCircleFrequency_sum (r := r) (fun n => ‖fourierCoeff f n‖ ^ 2), ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

def labUncompressedColumn {K : Hilbert} (E : Iso K x.H)
    (V : Frequency r → Iso K x.H) (k : Frequency r) : Op x.H :=
  (V k).toContinuousLinearMap.comp E.toContinuousLinearMap.adjoint

private theorem labUncompressedFourier_norm_le {K : Hilbert} (E : Iso K x.H)
    (V : Frequency r → Iso K x.H) (hV : OrthogonalFamily ℂ (fun _ => K.E) V)
    (f : LabHaar (x := x)) :
    ‖∑ k, labUncompressedColumn E V k (fourierCoeff f (clockFrequencyIndex k))‖ ≤ ‖f‖ := by
  let J := E.toContinuousLinearMap.adjoint
  have hJ : ‖J‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact E.norm_toContinuousLinearMap_le
  change ‖∑ k, V k (J (fourierCoeff f (clockFrequencyIndex k)))‖ ≤ ‖f‖
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hV.norm_sum]
  calc
    _ ≤ ∑ k : Frequency r, ‖fourierCoeff f (clockFrequencyIndex k)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact ((opNorm_le_iff zero_le_one).mp hJ _).trans_eq (one_mul _)
    _ ≤ _ := labDial_fourier_sum_sq_le f

/-- Commuting a bounded opening with the full clock columns leaves just
the two actual finite-stock projection errors. The same clock frequencies
and the same stock projection occur before and after the opening. -/
theorem labDial_compressed_fourier_opening_bound {K : Hilbert}
    (E : Iso K x.H) (V : Frequency r → Iso K x.H)
    (hV : OrthogonalFamily ℂ (fun _ => K.E) V)
    (R Q : Op x.H) (hR : ∀ k, Commute R (labUncompressedColumn E V k))
    (f : LabHaar (x := x)) :
    let z (g : LabHaar (x := x)) :=
      ∑ k, labUncompressedColumn E V k (Q (fourierCoeff g (clockFrequencyIndex k)))
    ‖R (z f) - z (R.compLp f)‖ ≤
      ‖R‖ * ‖f - Q.compLp f‖ + ‖R.compLp f - Q.compLp (R.compLp f)‖ := by
  let F (g : LabHaar (x := x)) :=
    ∑ k, labUncompressedColumn E V k (fourierCoeff g (clockFrequencyIndex k))
  have hRF : R (F f) = F (R.compLp f) := by
    simp only [F, map_sum, labFourier_compLp]
    exact Finset.sum_congr rfl fun k _ => DFunLike.congr_fun (hR k).eq _
  have hSub (g h : LabHaar (x := x)) : F (g - h) = F g - F h := by
    simp only [F, ← labVectorFourierMode_coeff, map_sub, lp.coeFn_sub,
      Pi.sub_apply, Finset.sum_sub_distrib]
  have hNorm (g : LabHaar (x := x)) : ‖F g‖ ≤ ‖g‖ :=
    labUncompressedFourier_norm_le E V hV g
  dsimp only
  simp_rw [← labFourier_compLp Q]
  change ‖R (F (Q.compLp f)) - F (Q.compLp (R.compLp f))‖ ≤ _
  rw [show (R (F (Q.compLp f)) - F (Q.compLp (R.compLp f))) =
      -(R (F (f - Q.compLp f))) + F (R.compLp f - Q.compLp (R.compLp f)) by
    rw [hSub, hSub, map_sub, hRF]
    abel]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_neg _).le.trans ((R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hNorm _) (norm_nonneg _)))) (hNorm _))

variable {w : Field x} {ι : Type} [Fintype ι] {A : OscFrame w ι}
  {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

private theorem labCircleProfileLp_of_opening {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (a : Icc (-S) (4*S))
    {v v' : ℝ → x.H.E} (hv : Continuous v) (hv' : Continuous v')
    (R : Op x.H) (h : ∀ θ, P.U θ a (v' θ) = R (P.U θ a (v θ))) :
    labCircleProfileLp P hS hv' a = R.compLp (labCircleProfileLp P hS hv a) := by
  let f := labCircleProfileMap P hS hv a
  let f' := labCircleProfileMap P hS hv' a
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle f',
    R.coeFn_compLp (labCircleProfileLp P hS hv a)] with z hz hz' hR
  change (labCircleProfileLp P hS hv a) z = f z at hz
  change (labCircleProfileLp P hS hv' a) z = f' z at hz'
  change (R.compLp (labCircleProfileLp P hS hv a)) z =
    R ((labCircleProfileLp P hS hv a) z) at hR
  rw [hz', hR, hz]
  change labCircleProfile P v' a _ = R (labCircleProfile P v a _)
  rw [labCircleProfile, labCircleProfile, h, map_smul]

/-- The bound at the date of the original physical opening compares the
incoming clock lift acted on by its opening row to the reached clock lift.
It uses the same finite (B.Q) on the two dated Haar profiles. -/
theorem labCircleLiftPacket_opening_le {C : Circle D S ε y g t}
    (P : Trajectory C) (hS : 0 < S) (a : Icc (-S) (4*S))
    {v v' : ℝ → x.H.E} (hv : Continuous v) (hv' : Continuous v')
    (R : Op x.H) (hOpen : ∀ θ, P.U θ a (v' θ) = R (P.U θ a (v θ)))
    (B : DialBank x r) (s : Preset) (hw : 0 < C.weight r)
    {K : Hilbert} (E : Iso K x.H) (V : Frequency r → Iso K x.H)
    (hV : OrthogonalFamily ℂ (fun _ => K.E) V)
    (hR : ∀ k, Commute R (labUncompressedColumn E V k))
    (hB : ∀ k v, B.V s k v = labUncompressedColumn E V k (B.Q v)) :
    let f := labCircleProfileLp P hS hv a
    let f' := labCircleProfileLp P hS hv' a
    ‖R (liftPacket B C s a (fun θ => P.U θ a (v θ))) -
      liftPacket B C s a (fun θ => P.U θ a (v' θ))‖ ≤
      (4 / C.weight r) * (‖R‖ * ‖f - B.Q.compLp f‖ + ‖f' - B.Q.compLp f'‖) := by
  let f := labCircleProfileLp P hS hv a
  let f' := labCircleProfileLp P hS hv' a
  let z (f : LabHaar (x := x)) :=
    ∑ k, labUncompressedColumn E V k (B.Q (fourierCoeff f (clockFrequencyIndex k)))
  have hEq : f' = R.compLp f := labCircleProfileLp_of_opening P hS a hv hv' R hOpen
  have lift_eq {u : ℝ → x.H.E} (hu : Continuous u) :
      liftPacket B C s a (fun θ => P.U θ a (u θ)) =
        (4 / C.weight r) • z (labCircleProfileLp P hS hu a) := by
    change (∑ k, B.V s k (labCircleLiftColumn C k a (fun θ => P.U θ a (u θ)))) = _
    simp only [z, labCircleLiftColumn_fourierLp P hS hu a, ← Complex.coe_smul,
      map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => congrArg ((4 / C.weight r : ℝ) • ·) (hB k _)
  dsimp only
  rw [lift_eq hv, lift_eq hv', map_smul_of_tower, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), show labCircleProfileLp P hS hv a = f from rfl,
    show labCircleProfileLp P hS hv' a = f' from rfl, hEq]
  exact mul_le_mul_of_nonneg_left (labDial_compressed_fourier_opening_bound E V hV R B.Q hR f)
    (by positivity)

end QG.Scalar.Laboratory
