import SynchronousBinary.Six.Clocks.SixRotationSource
import SynchronousBinary.Matrix.Estimates.NormalizedTraceEstimates

/-! The matrix-side estimates, with constants independent of matrix dimension.
Norms controlling changes of the two PVMs are the dimension-normalized 2-norm,
not the operator norm. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Rotation
open MatrixAnalysis
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

private theorem trGram (x : CMatrix d) : mTrace d (star x*x) = hsNorm x^2 := by
  rw [mTrace_norm,normalizedTrace_gram,Complex.ofReal_re]
private theorem trStar (x : CMatrix d) : mTrace d (star x) = mTrace d x := by
  simp only [mTrace_norm,normalizedTrace_star,Complex.star_def,Complex.conj_re]
private theorem inner_sym (x y : CMatrix d) : mTrace d (star x*y) = mTrace d (star y*x) := by
  simpa only [star_mul,star_star] using trStar (star y*x)
private theorem cs (x y : CMatrix d) : |mTrace d (star x*y)| ≤ hsNorm x*hsNorm y := by
  simpa only [mTrace_apply,matrixTraceReal,rectHSNorm_eq_hsNorm] using normalized_real_trace_star_mul_le d x y

omit [DecidableEq I] in
private lemma test_norm (F E : Resolution I (CMatrix d)) (p : CMatrix d) (hp : IsStarProjection p) (i j) :
    matrixOpNorm (testBlock F E p i j) ≤ 1 := by
  change ‖F.proj i*p*E.proj j‖ ≤ 1
  have left : ‖F.proj i*p‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    simpa only [one_mul] using mul_le_mul (IsStarProjection.norm_le _ (F.isProj i))
      (IsStarProjection.norm_le _ hp) (norm_nonneg _) zero_le_one
  apply (norm_mul_le _ _).trans
  simpa only [one_mul] using mul_le_mul left (IsStarProjection.norm_le _ (E.isProj j)) (norm_nonneg _) zero_le_one

private def gram (hd : 0<d) (F E : Resolution I (CMatrix d)) (p : CMatrix d) (hp : IsStarProjection p) (s : ℝ) : Gram I where
  A i j := mTrace d (star (Tblock F E s i j)*Tblock F E s i j)
  L i j := mTrace d (star (testBlock F E p i j)*Tblock F E s i j)
  C i j := mTrace d (star (testBlock F E p i j)*testBlock F E p i j)
  aPos i j := by rw [trGram]; positivity
  aDiag i := by simp [Tblock]
  cPos i j := by rw [trGram]; positivity
  cLe i j := by
    let : NeZero d := ⟨hd.ne'⟩
    rw [trGram]; exact (sq_le_one_iff_abs_le_one _).mpr (by rw [abs_of_nonneg (hsNorm_nonneg _)]; exact (hsNorm_le_matrixOpNorm _).trans (test_norm F E p hp i j))
  square i j u := by
    let X := Tblock F E s i j
    let Y := testBlock F E p i j
    have pos := sq_nonneg (hsNorm (X-u • Y))
    rw [← trGram] at pos
    simp only [star_sub,star_smul,star_trivial,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,map_sub,map_smul,
      smul_eq_mul,inner_sym X Y] at pos
    change 0 ≤ mTrace d (star X*X)-2*u*mTrace d (star Y*X)+u^2*mTrace d (star Y*Y)
    linarith only [pos]

private theorem off_energy (hd : 0<d) (F E : Resolution I (CMatrix d)) (p : CMatrix d) (hp : IsStarProjection p)
    {s : ℝ} (hs : 0<s) (i : I) :
    hsNorm (F.proj i-E.proj i)^2 = s^2*(∑ j,((gram hd F E p hp s).A i j+(gram hd F E p hp s).A j i)) := by
  let X := F.proj i
  let Y := E.proj i
  have calcA (i j) : s^2*(gram hd F E p hp s).A i j = if i=j then 0 else mTrace d (F.proj i*E.proj j) := by
    by_cases e : i=j
    · simp [gram,Tblock,e]
    · simp only [gram,Tblock,if_neg e,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,map_smul,
        smul_eq_mul,pair_gram (mTrace d) (matrixTraceReal_mul_comm d) _ _ (F.isProj _) (E.isProj _)]
      field_simp
  have row (i) : (∑ j,mTrace d (F.proj i*E.proj j))=mTrace d (F.proj i) := by rw [← map_sum,← Finset.mul_sum,E.total,mul_one]
  have col (j) : (∑ i,mTrace d (F.proj i*E.proj j))=mTrace d (E.proj j) := by rw [← map_sum,← Finset.sum_mul,F.total,one_mul]
  have erase (v : I → ℝ) : (∑ j, if i=j then 0 else v j) = (∑ j,v j)-v i := by
    have ev (j) : (if i=j then 0 else v j) = v j-(if i=j then v j else 0) := by split_ifs <;> simp_all
    simp [ev, Finset.sum_sub_distrib]
  rw [← trGram,star_sub,(F.selfAdjoint _).star_eq,(E.selfAdjoint _).star_eq, sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,
    F.idem,E.idem, Finset.mul_sum]
  simp only [mul_add,calcA,Finset.sum_add_distrib,eq_comm (a := _) (b := i),erase,row,col]
  have tr : mTrace d (E.proj i*F.proj i) = mTrace d (F.proj i*E.proj i) := matrixTraceReal_mul_comm d _ _
  rw [tr]; ring

private theorem norm_diff (hd : 0<d) (F E : Resolution I (CMatrix d)) (p : CMatrix d) (hp : IsStarProjection p)
    {s : ℝ} (hs : 0<s) {L : ℝ} (hn : 0 ≤ L) (bnd : ∀ i j, (gram hd F E p hp s).A i j ≤ L) (i : I) :
    hsNorm (F.proj i-E.proj i) ≤ s*Real.sqrt (Fintype.card I*(L+L)) := by
  have sum : (∑ j,((gram hd F E p hp s).A i j+(gram hd F E p hp s).A j i)) ≤ Fintype.card I*(L+L) := by
    calc _ ≤ ∑ _ : I,(L+L) := Finset.sum_le_sum fun j _ => add_le_add (bnd i j) (bnd j i)
         _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg hs.le (Real.sqrt_nonneg _))).mp
  rw [off_energy hd F E p hp hs,mul_pow,Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left sum (sq_nonneg _)

private theorem antisymmetry_error (hd : 0<d) (F E : Resolution I (CMatrix d)) (p : CMatrix d) (hp : IsStarProjection p)
    {s : ℝ} (hs : 0<s) {L : ℝ} (hn : 0 ≤ L) (bnd : ∀ i j, (gram hd F E p hp s).A i j ≤ L) (i j : I) (ne : i≠j) :
    |(gram hd F E p hp s).L i j+(gram hd F E p hp s).L j i| ≤ s*(Fintype.card I*(L+L)) := by
  let Δ (i : I) := F.proj i-E.proj i
  let M := (Fintype.card I:ℝ)*(L+L)
  have T (i j : I) (ne : i≠j) : (gram hd F E p hp s).L i j = s⁻¹*mTrace d (p*F.proj i*E.proj j) := by
    simp only [gram,Tblock,if_neg ne,testBlock,mul_smul_comm,map_smul,smul_eq_mul,
      tester_pair (mTrace d) (matrixTraceReal_mul_comm d) _ _ _ (F.isProj _) (E.isProj _) hp.isSelfAdjoint]
  have rev : mTrace d (p*E.proj i*F.proj j) = mTrace d (p*F.proj j*E.proj i) := by
    rw [← trStar (p*E.proj i*F.proj j),star_mul,star_mul,(F.selfAdjoint _).star_eq,(E.selfAdjoint _).star_eq,
      hp.isSelfAdjoint.star_eq,← mul_assoc]; simpa only [mTrace_apply,mul_assoc] using matrixTraceReal_mul_comm d (F.proj j*E.proj i) p
  have zero : mTrace d (p*Δ i*Δ j) = -(mTrace d (p*F.proj i*E.proj j)+mTrace d (p*F.proj j*E.proj i)) := by
    have hF : p*F.proj i*F.proj j=0 := by rw [mul_assoc,F.orth i j ne,mul_zero]
    have hE : p*E.proj i*E.proj j=0 := by rw [mul_assoc,E.orth i j ne,mul_zero]
    simp only [Δ,mul_sub,sub_mul,map_sub,hF,hE,map_zero,rev]; ring
  have trd : |mTrace d (p*Δ i*Δ j)| ≤ hsNorm (Δ i)*hsNorm (Δ j) := by
    have v' := cs (star (p*Δ i)) (Δ j)
    rw [star_star,Matrix.star_eq_conjTranspose,hsNorm_conjTranspose] at v'
    apply v'.trans (mul_le_mul_of_nonneg_right _ (hsNorm_nonneg _))
    exact (hsNorm_mul_le_left p _).trans (by simpa only [matrixOpNorm,one_mul] using mul_le_mul_of_nonneg_right (IsStarProjection.norm_le _ hp) (hsNorm_nonneg (Δ i)))
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  have bb : hsNorm (Δ i)*hsNorm (Δ j) ≤ s^2*M := by
    have H := mul_le_mul (norm_diff hd F E p hp hs hn bnd i) (norm_diff hd F E p hp hs hn bnd j) (hsNorm_nonneg _) (by positivity)
    simpa only [← sq,mul_pow,Real.sq_sqrt M0,M] using H
  rw [T i j ne,T j i (Ne.symm ne),← mul_add,abs_mul,abs_of_pos (inv_pos.mpr hs)]
  have val := trd.trans bb
  rw [zero,abs_neg] at val
  apply (mul_le_mul_of_nonneg_left val (inv_nonneg.mpr hs.le)).trans_eq
  change s⁻¹*(s^2*M)=s*M
  field_simp

private theorem tester_block_error (hd : 0<d) (F E : Resolution I (CMatrix d)) (p : CMatrix d) (hp : IsStarProjection p)
    {s : ℝ} (hs : 0<s) {L : ℝ} (hn : 0 ≤ L) (bnd : ∀ i j, (gram hd F E p hp s).A i j ≤ L) (i j : I) :
    |(gram hd F E p hp s).C i j - mTrace d (p*F.proj i*p*F.proj j)| ≤ s*Real.sqrt (Fintype.card I*(L+L)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let X := p*F.proj i*p
  have sa : IsSelfAdjoint X := by simp only [X,IsSelfAdjoint,star_mul,(F.selfAdjoint _).star_eq,hp.isSelfAdjoint.star_eq,mul_assoc]
  have nx : hsNorm X ≤ 1 := (hsNorm_le_matrixOpNorm _).trans (by
    change ‖p*F.proj i*p‖ ≤ 1
    have pf : ‖p*F.proj i‖ ≤ 1 := by
      apply (norm_mul_le _ _).trans
      simpa only [one_mul] using mul_le_mul (IsStarProjection.norm_le _ hp) (IsStarProjection.norm_le _ (F.isProj i)) (norm_nonneg _) zero_le_one
    exact (norm_mul_le _ _).trans (by simpa only [one_mul] using mul_le_mul pf (IsStarProjection.norm_le _ hp) (norm_nonneg _) zero_le_one))
  have cr := cs X (F.proj j-E.proj j)
  rw [sa.star_eq,mul_sub,map_sub,abs_sub_comm] at cr
  change |mTrace d (star (F.proj i*p*E.proj j)*(F.proj i*p*E.proj j))- _| ≤ _
  rw [test_gram (mTrace d) (matrixTraceReal_mul_comm d) _ _ _ (F.isProj _) (E.isProj _) hp.isSelfAdjoint]
  exact cr.trans (by simpa only [one_mul] using mul_le_mul nx (norm_diff hd F E p hp hs hn bnd j) (hsNorm_nonneg _) zero_le_one)

/-- Dimension-independent upper bound for any rotated score staying above the
given lower threshold. Competitors in this bound can depend on the scale. -/
theorem uniform_rotated_upper (a b f l r : I → ℝ) (ord : OrderedLists a b) (c : Moments I)
    (diag : ∀ i,c i i=0) (pos : ∀ i j,i≠j → 0<c i j) (sym : ∀ i j,c i j+c j i=2*denominator a b i j)
    (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ}, 0<d → ∀ (F E : Resolution I (CMatrix d)) (p : CMatrix d),
      IsStarProjection p → ∀ {s : ℝ}, 0<s → B ≤ crossCost (mTrace d) F E p c f s + marginal (mTrace d) F p l r →
      crossCost (mTrace d) F E p c f s + marginal (mTrace d) F p l r ≤
        partitionScore (mTrace d) F p (quotientWeight a b f) l r + s*C := by
  let H := (∑ i, |l i|)+(∑ i, |r i|)
  let q := denominator a b
  let g (i j) := f i-f j
  have dg (i) : g i i=0 := sub_self _
  have gs (i j) : g j i = -g i j := neg_sub .. |>.symm
  obtain ⟨L,hn,uniform⟩ := bounded_overlaps c g diag dg pos H B
  let M := (Fintype.card I:ℝ)*(L+L)
  let V := total (fun i j => |g i j*(1-c i j/q i j)|)
  let W := total (fun i j => c i j*(g i j/q i j)^2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (by
    rcases eq_or_ne i j with rfl|ne; rw [diag]; exact (pos _ _ ne).le) (sq_nonneg _)
  refine ⟨M*V+Real.sqrt M*W, by positivity, fun {d} hd F E p hp {s} hs low => ?_⟩
  let G := gram hd F E p hp s
  have margin : marginal (mTrace d) F p l r ≤ H := by
    have projB (i) : 0 ≤ mTrace d (F.proj i) ∧ mTrace d (F.proj i) ≤ 1 := by
      simpa only [mul_one] using mTrace_pair_bounds hd (F.isProj i).nonneg (F.isProj i).le_one (B := 1) zero_le_one le_rfl
    have mB (i) := mTrace_pair_bounds hd hp.nonneg hp.le_one (F.isProj i).nonneg (F.isProj i).le_one
    have bound (u y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) : |u*y| ≤ |u| := by rw [abs_mul,abs_of_nonneg hy.1]; exact mul_le_of_le_one_right (abs_nonneg _) hy.2
    have lhs := Finset.sum_le_sum (s := Finset.univ) fun i _ => (le_abs_self _).trans (bound (l i) _ (mB i))
    have rhs := Finset.sum_le_sum (s := Finset.univ) fun i _ => ((neg_le_abs _).trans (bound (r i) _ (projB i)))
    simp only [Finset.sum_neg_distrib] at rhs
    dsimp only [marginal,H]; linarith only [lhs,rhs]
  have bnd : ∀ i j,G.A i j ≤ L := uniform _ (low.trans (add_le_add le_rfl margin))
  let N (i j) := mTrace d (p*F.proj i*p*F.proj j)
  have ns (i j) : N j i = N i j := by
    simpa only [N,mTrace_apply,mul_assoc] using matrixTraceReal_mul_comm d (p*F.proj j) (p*F.proj i)
  have X := completed_upper c q g sym (denominator_swap a b) gs dg diag pos (fun i j ne => (ord i j ne).ne') G N ns
    (s*M) (s*Real.sqrt M) (antisymmetry_error hd F E p hp hs hn bnd) (mul_nonneg hs.le hM)
    (tester_block_error hd F E p hp hs hn bnd)
  change crossCost (mTrace d) F E p c f s ≤ total (fun i j => quotientWeight a b f i j*N i j) + s*M*V + s*Real.sqrt M*W at X
  change _ ≤ (total (fun i j => quotientWeight a b f i j*N i j) + _ - _) + _
  dsimp only [marginal]
  linarith only [X]

end SynchronousBinary.Six.Rotation
