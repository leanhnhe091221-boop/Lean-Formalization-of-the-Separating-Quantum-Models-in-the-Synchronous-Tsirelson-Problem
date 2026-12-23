import SynchronousBinary.Six.Analysis.SixTwoWallSchur

/-! Explicit two-sided and single-sided limits. The common scalar Green
factor cancels with its correct trace multiplicities, and cycling powers
keeps the order of the two noncommuting label measurements. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix Real Set Filter LogTrace ClockIntegral Dispersion
open scoped Matrix Real Ring CStarAlgebra ComplexOrder Classical
variable {I J : Type} [Fintype I] [Fintype J] {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

abbrev Sides (I J : Type) : Bool→Type | false=>I | true=>J
instance sidesFinite (k : Bool) : Fintype (Sides I J k) := by cases k <;> infer_instance

def twins (F : Resolution I A) (E : Resolution J A) : ∀ k,Resolution (Sides I J k) A | false=>F | true=>E
def offsets (l : I→ℕ) (r : J→ℕ) : ∀ k,Sides I J k→ℤ | false=>fun i=> -(l i:ℤ) | true=>fun j=>(r j:ℤ)
def singleLabels (F : Resolution I A) (_ : Unit) := F
def singleOffset (b : I→ℤ) (_ : Unit) := b

private def boolBox (a b c d : A) : Block Bool A := block (fun i j=>match i,j with | false,false=>a | false,true=>b | true,false=>c | true,true=>d)
private abbrev boolIndex : Bool ≃ Fin 2 := finTwoEquiv.symm
private def permute : Matrix Bool Bool A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) A := { Matrix.reindexAlgEquiv ℂ A boolIndex with map_star' := fun _=>rfl, map_smul' := fun _ _=>rfl }
private def relabel : Block Bool A ≃⋆ₐ[ℂ] Block (Fin 2) A :=
  (CStarMatrix.ofMatrixStarAlgEquiv : Matrix Bool Bool A ≃⋆ₐ[ℂ] Block Bool A).symm.trans (permute.trans CStarMatrix.ofMatrixStarAlgEquiv)

private lemma scalar_factor {D : Type} [CStarAlgebra D] [Nontrivial D] [PartialOrder D] [StarOrderedRing D] (τ : D →L[ℝ] ℝ) (cyc : ∀ x y,τ (x*y)=τ (y*x)) {c : ℂ} (cn : c≠0) {X : D} (u : IsUnit X) :
    determinant τ (c • X)=log ‖c‖*τ 1+determinant τ X := by
  have un : IsUnit (c • (1:D)) := by rw [←Algebra.algebraMap_eq_smul_one]; exact (IsUnit.mk0 c cn).map (algebraMap ℂ D)
  rw [show c • X=(c • (1:D))*X by rw [smul_mul_assoc,one_mul],determinant_mul τ cyc un u]; congr 1
  simpa only [sub_self,add_zero] using (scalar_corner τ (p:=(1:D)) (IsStarProjection.one D) cn).2

private lemma transfer_det {D B : Type} [CStarAlgebra D] [CStarAlgebra B] (e : D ≃⋆ₐ[ℂ] B) (τ : D →L[ℝ] ℝ) (σ : B →L[ℝ] ℝ) (pres : ∀ z,σ (e z)=τ z) (x : D) (u : IsUnit x) : determinant τ x=determinant σ (e x) := by
  have ct : ContinuousOn Real.log (spectrum ℝ (star x*x)) := Real.continuousOn_log.mono (fun t ht eq=>((spectrum.zero_notMem_iff ℝ).mpr (u.star.mul u)) (eq ▸ ht))
  have n := StarAlgHomClass.map_cfc e Real.log (star x*x) ct (map_continuous e) (IsSelfAdjoint.star_mul_self x) ((IsSelfAdjoint.star_mul_self x).map e.toStarAlgHom)
  change τ (cfc Real.log (star x*x))/2=_; rw [←pres,n,map_mul,map_star]; rfl

lemma single_free (τ : A →L[ℝ] ℝ) (F : Resolution I A) (s : I→ℤ) (θ : ℝ) {y : ℝ} (yp : 0<y) (h0 : 0<θ) (hπ : θ<π/2) :
    freeIntegrand τ (singleLabels F) (singleOffset s) θ y=log ‖((y:ℂ)*Complex.I)*( (zeta θ y)⁻¹-zeta θ y)⁻¹‖*τ 1 := by
  let z := zeta θ y; let g := (z⁻¹-z)⁻¹; let c := (y:ℂ)*Complex.I
  have diag : block (relativeRows z (singleLabels F) (singleOffset s))=g • (1:Block Unit A) := by
    apply CStarMatrix.ext; intro k l; cases k; cases l; change (∑ i,∑ j,green z (s i-s j) • (F.proj i*F.proj j))=_
    calc _ = ∑ i,g • F.proj i := by
               apply sum_congr rfl; intro i _; rw [sum_eq_single i]
               · simp [green,g,F.idem]
               · intro j _ ne; rw [F.orth _ _ ne.symm,smul_zero]
               · simp
         _ = _ := by rw [←smul_sum,F.total]; change g • (1:A)=g • ((1:Matrix Unit Unit A) () ()); simp
  have nz := zeta_spec h0 hπ yp
  have gg : g≠0 := by apply inv_ne_zero; intro q; have eq := congrArg norm (sub_eq_zero.mp q); rw [norm_inv] at eq; have a := inv_mul_cancel₀ (norm_pos_iff.mpr nz.1).ne'; rw [eq] at a; nlinarith only [a,mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) nz.2.1 nz.2.1.le]
  have u : c*g≠0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr yp.ne') Complex.I_ne_zero) gg
  change determinant _ (c • block (relativeRows z (singleLabels F) (singleOffset s)))=_; rw [diag,smul_smul]; change determinant _ ((c*g) • 1)=log ‖c*g‖*τ 1; simpa [amp,Fintype.sum_unique,CStarMatrix.one_apply] using (scalar_corner (amp τ Unit) (p:=(1:Block Unit A)) (IsStarProjection.one _) u).2

private lemma half_norm {V : Type} [Fintype V] (F : Resolution V A) (p : V→ℕ) (pp : ∀ i,0<p i) {z : ℂ} (zs : ‖z‖<1) :
    ‖diagonalField F (fun i=>z^(p i))‖≤‖z‖ := by
  apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_); intro i
  rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) zs.le (pp i).ne'
private lemma half_sq {V : Type} [Fintype V] (F : Resolution V A) (p : V→ℕ) (z : ℂ) :
    (diagonalField F (fun i=>z^(p i)))^2=diagonalField F (fun i=>z^(2*p i)) := by
  rw [←map_pow]; apply congrArg (diagonalField F); funext i; rw [Pi.pow_apply,←pow_mul,Nat.mul_comm]

/-- Fixed-height value after both exterior walls have receded. This is the
noncommuting interaction, not a product of independent scalar probabilities. -/
theorem mixed_free (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a)
    (F : Resolution I A) (E : Resolution J A) (l : I→ℕ) (r : J→ℕ) (lp : ∀ i,0<l i) (rp : ∀ j,0<r j) {θ y : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (yp : 0<y) :
    freeIntegrand τ (twins F E) (offsets l r) θ y-freeIntegrand τ (singleLabels F) (singleOffset (fun i=> -(l i:ℤ))) θ y-
      freeIntegrand τ (singleLabels E) (singleOffset (fun j=>(r j:ℤ))) θ y=
      -(∑' n : ℕ,τ ((diagonalField F (fun i=>(zeta θ y)^(2*l i))*diagonalField E (fun j=>(zeta θ y)^(2*r j)))^(n+1))/((n:ℝ)+1)) := by
  let z := zeta θ y; let g := (z⁻¹-z)⁻¹; let c := (y:ℂ)*Complex.I; let U := diagonalField F (fun i=>z^(l i)); let V := diagonalField E (fun j=>z^(r j))
  have e := folded_resolvent_blocks F.toPartition E.toPartition l r z g; obtain ⟨LL,RR,LR,RL⟩ := e
  have form : block (relativeRows z (twins F E) (offsets l r))=g • boolBox 1 (U*V) (V*U) 1 := by
    apply CStarMatrix.ext; intro i j; cases i <;> cases j
    · change (∑ i,∑ j,(g*z^(-(l i:ℤ)- -(l j:ℤ)).natAbs) • (F.proj i*F.proj j))=g • (1:A)
      change (∑ i,∑ j,(g*z^((l i:ℤ)-l j).natAbs) • (F.proj i*F.proj j))=g • (1:A) at LL
      simpa only [show ∀ i j,(-(l i:ℤ)- -(l j:ℤ)).natAbs=((l i:ℤ)-l j).natAbs from fun i j=>by rw [show -(l i:ℤ)- -(l j:ℤ)= -((l i:ℤ)-l j) by ring,Int.natAbs_neg]] using LL
    · change (∑ i,∑ j,(g*z^(-(l i:ℤ)-(r j:ℤ)).natAbs) • (F.proj i*E.proj j))=g • (U*V)
      change (∑ i,∑ j,(g*z^(l i+r j)) • (F.proj i*E.proj j))=g • (U*V) at LR
      simpa only [show ∀ i j,(-(l i:ℤ)-(r j:ℤ)).natAbs=l i+r j from fun i j=>by omega] using LR
    · change (∑ j,∑ i,(g*z^((r j:ℤ)- -(l i:ℤ)).natAbs) • (E.proj j*F.proj i))=g • (V*U)
      change (∑ j,∑ i,(g*z^(r j+l i)) • (E.proj j*F.proj i))=g • (V*U) at RL
      simpa only [show ∀ j i,((r j:ℤ)- -(l i:ℤ)).natAbs=r j+l i from fun j i=>by omega] using RL
    · exact RR
  obtain ⟨nz,zs,_⟩ := zeta_spec h0 hπ yp
  have gg : g≠0 := by apply inv_ne_zero; intro q; have eq := congrArg norm (sub_eq_zero.mp q); rw [norm_inv] at eq; have a := inv_mul_cancel₀ (norm_pos_iff.mpr nz).ne'; rw [eq] at a; nlinarith only [a,mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) zs zs.le]
  have cn : c*g≠0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr yp.ne') Complex.I_ne_zero) gg
  have un : ‖U‖<1 := (half_norm F l lp zs).trans_lt zs; have vn : ‖V‖<1 := (half_norm E r rp zs).trans_lt zs
  have prod {a b : A} (an : ‖a‖<1) (bn : ‖b‖<1) : ‖a*b‖<1 := (norm_mul_le ..).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) bn.le).trans_lt an)
  have schur := box_schur τ cyc herm (U*V) (V*U) (prod (prod vn un) (prod un vn))
  let M := boolBox 1 (U*V) (V*U) 1
  have eq : relabel M=box 1 (U*V) (V*U) 1 := by apply CStarMatrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
  have unitM : IsUnit M := by simpa only [←eq,StarAlgEquiv.symm_apply_apply] using schur.1.map (relabel (A:=A)).symm
  have pres (x : Block Bool A) : (amp τ (Fin 2)) (relabel x)=amp τ Bool x := by
    change (∑ i : Fin 2,τ (x (finTwoEquiv i) (finTwoEquiv i)))=∑ i : Bool,τ (x i i); rw [Fin.sum_univ_two,Fintype.sum_bool]; change τ (x false false)+τ (x true true)=_; abel
  have two : amp τ Bool 1=2*τ 1 := by change (∑ i : Bool,τ ((1:Matrix Bool Bool A) i i))=_; simp [two_mul]
  have tr := transfer_det relabel (amp τ Bool) (amp τ (Fin 2)) pres M unitM; rw [eq,schur.2] at tr
  have step : freeIntegrand τ (twins F E) (offsets l r) θ y=log ‖c*g‖*(2*τ 1)+determinant τ (1-(V*U)*(U*V)) := by
    change determinant _ (c • block (relativeRows z (twins F E) (offsets l r)))=_; rw [form,smul_smul,scalar_factor _ (amp_cyclic τ cyc) cn unitM,two,tr]
  have rotate (a b : A) (n : ℕ) : τ ((a*b)^n)=τ ((b*a)^n) := by
    cases n with
    | zero => simp
    | succ n => rw [pow_succ,←mul_assoc,mul_pow_mul,cyc,←mul_assoc,←pow_succ']
  have modes (n : ℕ) : τ (((V*U)*(U*V))^n)=τ ((diagonalField F (fun i=>z^(2*l i))*diagonalField E (fun j=>z^(2*r j)))^n) := by
    rw [←half_sq,←half_sq]; change _=τ ((U^2*V^2)^n); convert rotate V (U^2*V) n using 2 <;> simp only [sq,mul_assoc]
  rw [step,single_free _ _ _ _ yp h0 hπ,single_free _ _ _ _ yp h0 hπ,determinant_series τ cyc herm _ (prod (prod vn un) (prod un vn))]; change log ‖c*g‖*(2*τ 1)+ -(∑' n : ℕ,_)-log ‖c*g‖*τ 1-log ‖c*g‖*τ 1= -_
  simp_rw [modes]; ring

end SynchronousBinary.Six.Path.BlockTrace
