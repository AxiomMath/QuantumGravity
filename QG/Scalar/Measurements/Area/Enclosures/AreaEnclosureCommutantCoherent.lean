import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

/-! Exact ordinary Weyl vacuum pairs and their physical occupation columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

set_option maxHeartbeats 900000

open private screenAmp screenAmp_valid screenAmp_pair screenWeyl_neg screenWeyl_complement_mem
  screenWeyl_mem_generated standard_complexDomain_dense from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open QG.Scalar.Geometry.NativeCoherentAnalytic (fock_expVec_eq sectors)

variable {K : Hilbert} {hbar : ℝ}

/-- The ordinary coherent column on the actual screen and Fock carrier. -/
def screenExp (F : Fock K hbar) (a : dialScreen) : K.E := F.expVec (screenAmp a)

/-- The Weyl operator normalized to send the vacuum to the exponential column. -/
def screenCoherentWeyl (F : Fock K hbar) (a : dialScreen) : Op K :=
  (Real.exp (‖a‖ ^ 2 / 2) : ℂ) • unitaryOp (screenWeyl F a)

private theorem screenExp_congr (F : Fock K hbar) (a : dialScreen) {f : Amp}
    (hf : Amplitude f) (h : f =ᵐ[volume] screenAmp a) : F.expVec f = screenExp F a := by
  rw [screenExp, fock_expVec_eq F hf, fock_expVec_eq F (screenAmp_valid _)]
  exact (sectors F).expVec_congr hf (screenAmp_valid _) h

theorem screenExp_inner (F : Fock K hbar) (a b : dialScreen) :
    ⟪screenExp F a,screenExp F b⟫_ℂ = Complex.exp ⟪a,b⟫_ℂ := by
  rw [screenExp, screenExp, fock_expVec_eq F (screenAmp_valid a), fock_expVec_eq F (screenAmp_valid b),
    (sectors F).coherent_pair (screenAmp_valid a) (screenAmp_valid b), screenAmp_pair]

private theorem screenExp_zero (F : Fock K hbar) : screenExp F 0 = F.o := by
  rw [Fock.o]
  symm
  apply screenExp_congr F 0 zero_amplitude
  change (0 : Amp) =ᵐ[volume] frameRep (0 : RealFrameAmbient)
  have he := frameRep_smul (0 : ℂ) (0 : RealFrameAmbient)
  simpa only [zero_smul] using he.symm

theorem screenCoherentWeyl_apply_exp (F : Fock K hbar) (a b : dialScreen) :
    screenCoherentWeyl F a (screenExp F b) =
      Complex.exp (-⟪a,b⟫_ℂ) • screenExp F (a + b) := by
  change (Real.exp (‖a‖ ^ 2 / 2) : ℂ) • F.D (screenAmp a) (F.expVec (screenAmp b)) = _
  have hSum : F.expVec (screenAmp a + screenAmp b) = screenExp F (a + b) :=
    screenExp_congr F _ (amplitude_add (screenAmp_valid a) (screenAmp_valid b))
      (frameRep_add (a : RealFrameAmbient) (b : RealFrameAmbient)).symm
  have hNorm : ((‖a‖ ^ 2 / 2 : ℝ) : ℂ) = ⟪a,a⟫_ℂ / 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    rfl
  rw [F.ordinary _ _ (screenAmp_valid a) (screenAmp_valid b), hSum, smul_smul, Complex.ofReal_exp,
    ← Complex.exp_add, screenAmp_pair, screenAmp_pair, hNorm]
  congr 2
  ring

theorem screenCoherentWeyl_vacuum (F : Fock K hbar) (a : dialScreen) :
    screenCoherentWeyl F a F.o = screenExp F a := by
  rw [← screenExp_zero F, screenCoherentWeyl_apply_exp, inner_zero_right,
    neg_zero, Complex.exp_zero, one_smul, add_zero]

theorem screenCoherentWeyl_adjoint (F : Fock K hbar) (a : dialScreen) :
    (screenCoherentWeyl F a).adjoint = screenCoherentWeyl F (-a) := by
  change star ((Real.exp (‖a‖ ^ 2 / 2) : ℂ) • unitaryOp (screenWeyl F a)) = _
  rw [star_smul]
  change conj (Real.exp (‖a‖ ^ 2 / 2) : ℂ) • _ = _
  rw [Complex.conj_ofReal]
  change (Real.exp (‖a‖ ^ 2 / 2) : ℂ) • (unitaryOp (screenWeyl F a)).adjoint = _
  rw [show (unitaryOp (screenWeyl F a)).adjoint = unitaryOp (screenWeyl F a).symm from
    (screenWeyl F a).adjoint_eq_symm, screenWeyl_neg, screenCoherentWeyl, norm_neg]

/-- The literal ordinary Weyl law for two vacuum-normalized columns. -/
theorem screenCoherentWeyl_adjoint_mul_vacuum (F : Fock K hbar) (a b : dialScreen) :
    (screenCoherentWeyl F a).adjoint (screenCoherentWeyl F b F.o) =
      Complex.exp ⟪a,b⟫_ℂ • screenExp F (-a + b) := by
  rw [screenCoherentWeyl_adjoint, screenCoherentWeyl_vacuum, screenCoherentWeyl_apply_exp,
    inner_neg_left, neg_neg]

/-- The original physical count projection of an ordinary coherent column. -/
def screenExpOccupation (F : Fock K hbar) (n : ℕ) (a : dialScreen) : K.E :=
  F.number.P ({(n : ℝ)} : Set ℝ) (screenExp F a)

theorem screenExpOccupation_wave (F : Fock K hbar) (n m : ℕ) (a : dialScreen) :
    F.wave m (screenExpOccupation F n a) =ᵐ[volume]
      if m = n then exponentialSector (screenAmp a) m else 0 := by
  filter_upwards [F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m (screenExp F a),
    F.exponential (screenAmp a) (screenAmp_valid a) m] with k hk he
  unfold screenExpOccupation
  rw [hk, mem_singleton_iff, Nat.cast_inj]
  change F.wave m (screenExp F a) k = _ at he
  split_ifs
  · exact he
  · rfl

/-- The coherent occupation Gram on the original physical sector, with
the full factorial normalization and all angular modes. -/
theorem screenExpOccupation_inner (F : Fock K hbar) (n : ℕ) (a b : dialScreen) :
    ⟪screenExpOccupation F n a,screenExpOccupation F n b⟫_ℂ = ⟪a,b⟫_ℂ ^ n / n.factorial := by
  rw [← (F.inner (screenExpOccupation F n a) (screenExpOccupation F n b)).tsum_eq]
  rw [tsum_eq_single n]
  · have ha := screenExpOccupation_wave F n n a
    have hb := screenExpOccupation_wave F n n b
    simp only [ite_true] at ha hb
    rw [sectorInner_congr ha hb, exponential_inner, screenAmp_pair]
  · intro m hm
    have ha := screenExpOccupation_wave F n m a
    have hb := screenExpOccupation_wave F n m b
    rw [ite_eq_right hm] at ha hb
    rw [sectorInner_congr ha hb]
    simp [sectorInner]

private theorem screenExpOccupation_scale (F : Fock K hbar) (n : ℕ) (a : dialScreen) (r : ℂ) :
    screenExpOccupation F n (r • a) = r ^ n • screenExpOccupation F n a := by
  have hRep : screenAmp (r • a) =ᵐ[volume] r • screenAmp a :=
    frameRep_smul r (a : RealFrameAmbient)
  have hExp : exponentialSector (screenAmp (r • a)) n =ᵐ[volume]
      exponentialSector (r • screenAmp a) n := by
    have hae : ∀ᵐ k : Shell n ∂volume, ∀ j, screenAmp (r • a) (k j) =
        (r • screenAmp a) (k j) :=
      ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin n => (volume : Measure Space3)) j).ae hRep
    filter_upwards [hae] with k hk
    funext i
    simp only [exponentialSector, hk]
  apply (sectors F).ext
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [screenExpOccupation_wave F n n (r • a), screenExpOccupation_wave F n n a,
      (sectors F).wave_smul n (r ^ n) (screenExpOccupation F n a), hExp] with k hl hr hs he
    change F.wave n (_ • screenExpOccupation F n a) k =
      r ^ n • F.wave n (screenExpOccupation F n a) k at hs
    change F.wave n (screenExpOccupation F n (r • a)) k = F.wave n (_ • _) k
    rw [hs, hl, hr]
    simp only [ite_true]
    rw [he, exponential_scale, Pi.smul_apply]
  · filter_upwards [screenExpOccupation_wave F n m (r • a), screenExpOccupation_wave F n m a,
      (sectors F).wave_smul m (r ^ n) (screenExpOccupation F n a)] with k hl hr hs
    change F.wave m (_ • screenExpOccupation F n a) k =
      r ^ n • F.wave m (screenExpOccupation F n a) k at hs
    change F.wave m (screenExpOccupation F n (r • a)) k = F.wave m (_ • _) k
    rw [hs, hl, hr]
    simp [hm]

/-- The ordinary Weyl adjoint changes the sign of every displacement leg. -/
theorem screenCoherentWeyl_adjoint_occupation (F : Fock K hbar) (n : ℕ) (a : dialScreen) :
    F.number.P ({(n : ℝ)} : Set ℝ) ((screenCoherentWeyl F a).adjoint F.o) =
      (-1 : ℂ) ^ n • screenExpOccupation F n a := by
  rw [screenCoherentWeyl_adjoint, screenCoherentWeyl_vacuum]
  change screenExpOccupation F n (-a) = _
  have he : (-1 : ℂ) • a = -a := neg_one_smul ℂ a
  rw [← he]
  exact screenExpOccupation_scale F n a (-1)

private theorem normalizedWeyl_mem_of_commutes (F : Fock K hbar) {M : Algebra K}
    {a : dialScreen} (ha : unitaryOp (screenWeyl F a) ∈ commutant M) :
    screenCoherentWeyl F a ∈ commutant M := by
  intro T hT
  change Commute ((Real.exp (‖a‖ ^ 2 / 2) : ℂ) • unitaryOp (screenWeyl F a)) T
  show ((Real.exp (‖a‖ ^ 2 / 2) : ℂ) • unitaryOp (screenWeyl F a)) * T =
    T * ((Real.exp (‖a‖ ^ 2 / 2) : ℂ) • unitaryOp (screenWeyl F a))
  rw [smul_mul_assoc, mul_smul_comm, (ha T hT).eq]

/-- The actual closed commutant vacuum-pair relation. -/
def commutantVacuumGraph (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen) : Set (K.E × K.E) :=
  closure ((fun T : Op K => (T F.o,T.adjoint F.o)) ''
    commutant (generated (screenWeylGenerators F S.toSubmodule)))

/-- A coherent complement label supplies its exact vacuum Tomita pair. -/
theorem commutantVacuumGraph_coherent (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen)
    (a : S.symplComp) :
    (screenExp F (a : dialScreen),screenExp F (-(a : dialScreen))) ∈ commutantVacuumGraph F S := by
  apply subset_closure
  refine ⟨screenCoherentWeyl F a, normalizedWeyl_mem_of_commutes F (screenWeyl_complement_mem F S), ?_⟩
  exact Prod.ext (screenCoherentWeyl_vacuum F a)
    ((congrArg (fun T : Op K => T F.o) (screenCoherentWeyl_adjoint F a)).trans
      (screenCoherentWeyl_vacuum F (-(a : dialScreen))))

private theorem commutantVacuum_pair (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen)
    {u v : K.E} (h : (u,v) ∈ commutantVacuumGraph F S) (a : S) :
    let V := unitaryOp (screenWeyl F a)
    ⟪V F.o,v⟫_ℂ = ⟪u,V.adjoint F.o⟫_ℂ := by
  intro V
  let C : Set (K.E × K.E) := {p | ⟪V F.o,p.2⟫_ℂ = ⟪p.1,V.adjoint F.o⟫_ℂ}
  have hClosed : IsClosed C := isClosed_eq
    (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)
  apply closure_minimal _ hClosed h
  rintro _ ⟨T,hT,rfl⟩
  have hComm := hT V (screenWeyl_mem_generated F S.toSubmodule a)
  change ⟪V F.o,T.adjoint F.o⟫_ℂ = ⟪T F.o,V.adjoint F.o⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    show T (V F.o) = V (T F.o) from DFunLike.congr_fun hComm.eq F.o]

/-- The closed commutant vacuum-pair graph is single-valued on a standard
screen space, by the total ordinary columns of the opposite algebra. -/
theorem commutantVacuumGraph_unique (F : Fock K hbar) (S : StandardSubspace dialScreen)
    {u v w : K.E} (hv : (u,v) ∈ commutantVacuumGraph F S.toClosedSubmodule)
    (hw : (u,w) ∈ commutantVacuumGraph F S.toClosedSubmodule) : v = w := by
  apply eqByTotal (screenWeyl_vacuum_total F S.toClosedSubmodule.toSubmodule (standard_complexDomain_dense S))
  intro a
  exact (commutantVacuum_pair F S.toClosedSubmodule hv a).trans
    (commutantVacuum_pair F S.toClosedSubmodule hw a).symm

/-- The finite linear combination and its adjoint take the two opposite
coherent combinations on the same actual vacuum. -/
theorem commutantCoherent_finite_tomita (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → S.symplComp) :
    (∑ i ∈ s, c i • screenExp F (a i : dialScreen),
      ∑ i ∈ s, conj (c i) • screenExp F (-(a i : dialScreen))) ∈ commutantVacuumGraph F S := by
  let B := ∑ i ∈ s, c i • screenCoherentWeyl F (a i)
  have hB : B ∈ commutant (generated (screenWeylGenerators F S.toSubmodule)) := by
    intro T hT
    show B * T = T * B
    dsimp only [B]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc, mul_smul_comm,
      ((normalizedWeyl_mem_of_commutes F (screenWeyl_complement_mem F S (b := a i))) T hT).eq]
  apply subset_closure
  refine ⟨B, hB, Prod.ext ?_ ?_⟩
  · simp [B, smul_apply, screenCoherentWeyl_vacuum]
  · change (star B) F.o = _
    simp only [B, star_sum, star_smul, sum_apply, smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    change conj (c i) • (screenCoherentWeyl F (a i)).adjoint F.o = _
    rw [screenCoherentWeyl_adjoint, screenCoherentWeyl_vacuum]

end QG.Scalar.Laboratory.Enlargement
