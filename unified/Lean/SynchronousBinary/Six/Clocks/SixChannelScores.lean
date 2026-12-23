import SynchronousBinary.Six.Analysis.SixSingleWallTrace

/-! Exact auxiliary and single-sided contributions of the constant path,
including their PVM weights in the original trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Six.Path.Sectors
open Finset Matrix MatrixAnalysis BlockTrace ClockIntegral Walls Real LogTrace
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m : ℕ} {I : Type} [Fintype I]

def channelDiag (F : Resolution I A) (d : I→Fin m→ℂ) := block (Matrix.diagonal fun k=>diagonalField F (fun i=>d i k))
private lemma sector_scalar (F : Resolution I A) (x : CMatrix m) : (∑ i,sector (F.isProj i) x)=scalarAmp A m x := by
  apply CStarMatrix.ext; intro i j
  change (∑ k,(fun a b=>x a b • F.proj k : Matrix (Fin m) (Fin m) A)) i j=(algebraMap ℂ A) (x i j); rw [Matrix.sum_apply]; simp only [←smul_sum,F.total,Algebra.algebraMap_eq_smul_one]
private lemma diagonal_parts (F : Resolution I A) (d : I→Fin m→ℂ) : (∑ i,sector (F.isProj i) (Matrix.diagonal (d i)))=channelDiag F d := by
  apply CStarMatrix.ext; intro a b; change (∑ k,(fun i j=>(Matrix.diagonal (d k) i j) • F.proj k : Matrix (Fin m) (Fin m) A)) a b=(Matrix.diagonal (fun t=>diagonalField F (fun k=>d k t))) a b
  rw [Matrix.sum_apply]; by_cases e : a=b; · subst b; simp only [Matrix.diagonal_apply_eq]; rfl
  · simp only [Matrix.diagonal_apply_ne _ e,zero_smul,sum_const_zero]
private lemma multiply (F : Resolution I A) (x y : I→CMatrix m) :
    (∑ i,sector (F.isProj i) (x i))*(∑ j,sector (F.isProj j) (y j))=∑ i,sector (F.isProj i) (x i*y i) := by
  rw [sum_mul_sum]; apply sum_congr rfl; intro i _; rw [sum_eq_single i,map_mul]
  · intro j _ ne; exact sector_disjoint _ _ (F.orth i j ne.symm) _ _
  · simp
lemma channel_score (τ : A →ₚ[ℂ] ℂ) (F : Resolution I A) (d : I→Fin m→ℂ) (x : CMatrix m) (sa : ∀ i,IsSelfAdjoint (Matrix.diagonal (d i)*x*Matrix.diagonal (d i))) :
    let h := channelDiag F d*scalarAmp A m x*channelDiag F d
    arrayScore (realPartTrace τ.toLinearMap) (entries h)=∑ i,((Matrix.diagonal (d i)*x*Matrix.diagonal (d i))⁺).trace.re*(τ (F.proj i)).re := by
  let h := channelDiag F d*scalarAmp A m x*channelDiag F d
  have e : h=∑ i,sector (F.isProj i) (Matrix.diagonal (d i)*x*Matrix.diagonal (d i)) := by dsimp only [h]; rw [←diagonal_parts F d,←sector_scalar F x,multiply,multiply]
  change (∑ k,(τ (h⁺ k k)).re)=_; rw [e]; exact sector_positive_sum τ F _ sa

theorem full_free_score (τ : A →ₚ[ℂ] ℂ) (one : τ 1=1) (m : ℕ) (θ : ℝ) :
    arrayScore (realPartTrace τ.toLinearMap) (entries (free A m θ))=wall (m+1) θ := by
  let φ := scalarAmp A m; let h := hamiltonian m θ
  have p : (φ h)⁺=φ h⁺ := (pos_natural φ.toNonUnitalStarAlgHom h (WallRemoval.free_sa _ _)).symm
  change (∑ i,(τ ((φ h)⁺ i i)).re)=_; rw [p]; change (∑ i,(τ (algebraMap ℂ A (h⁺ i i))).re)=_
  simp only [Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,one,mul_one]; rw [←Complex.re_sum]; exact wall_trace m θ

lemma single_proj_entries (F : Resolution I A) (t : I→Fin m) (k l : Fin m) :
    delProj (singleLabels F) (oneLocation t) k l = if k=l then (∑ i,if t i=k then F.proj i else 0) else 0 := by
  let V := columns (singleLabels F) (oneLocation t)
  have e (k) : V k ()=∑ i,if t i=k then F.proj i else 0 := by simp [V,columns,oneLocation,singleLabels,spike,eq_comm]
  have off (k l : Fin m) : (V*Vᴴ) k l=if k=l then V k () else 0 := by
    rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply]; change V k ()*star (V l ())=_
    rw [e,e,star_sum,sum_mul_sum]; have all (i j : I) : (if t i=k then F.proj i else 0)*star (if t j=l then F.proj j else 0)=if i=j ∧ t i=k ∧ k=l then F.proj i else 0 := by
      by_cases equal : i=j
      · subst j; split_ifs <;> simp_all [F.idem,(F.selfAdjoint _).star_eq]
      · split_ifs <;> simp_all [F.orth _ _ equal,(F.selfAdjoint _).star_eq]
    simp_rw [all]; by_cases h : k=l <;> simp [h,ite_and]
  change (V*Vᴴ) k l=_; rw [off,e]

/-- Central deletion on only one side, with the site chosen by the measured
label. The outer reindexing is already incorporated into `singleWall_trace`. -/
theorem single_sided_score (τ : A →ₚ[ℂ] ℂ) (F : Resolution I A) (t : I→Fin m) (θ : ℝ) :
    let p := block (delProj (singleLabels F) (oneLocation t)); let h := remove p (free A m θ)
    arrayScore (realPartTrace τ.toLinearMap) (entries h)=∑ i,(wall ((t i).val+1) θ+wall (m-(t i).val) θ)*(τ (F.proj i)).re := by
  let d := fun i k=>if k=t i then (0:ℂ) else 1; let V := columns (singleLabels F) (oneLocation t); let p := block (V*Vᴴ)
  have off (k l : Fin m) : (V*Vᴴ) k l=if k=l then (∑ i,if t i=k then F.proj i else 0) else 0 := single_proj_entries F t k l
  have keep : 1-p=channelDiag F d := by
    apply CStarMatrix.ext; intro k l; change (1:Matrix (Fin m) (Fin m) A) k l-(V*Vᴴ) k l=(Matrix.diagonal _) k l
    rw [off,Matrix.one_apply,Matrix.diagonal_apply]; by_cases h : k=l
    · subst l; simp only [eq_self,if_true]; change 1-(∑ i,if t i=k then F.proj i else 0)=∑ i,(if k=t i then (0:ℂ) else 1) • F.proj i
      rw [sub_eq_iff_eq_add]; calc _ = ∑ i,F.proj i := F.total.symm
                                   _ = _ := by rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; by_cases v : k=t i <;> simp [v,eq_comm]
    · simp [h]
  change arrayScore _ (entries ((1-p)*free A m θ*(1-p)))=_; rw [keep,show free A m θ=scalarAmp A m (hamiltonian m θ) from rfl,show arrayScore (realPartTrace τ.toLinearMap) (entries (channelDiag F d*scalarAmp A m (hamiltonian m θ)*channelDiag F d))=_ from channel_score τ F d _ (fun i=>cut_sa (t i) θ)]
  exact sum_congr rfl (fun i _=>congrArg (·*(τ (F.proj i)).re) (singleWall_trace (t i) θ))

/-- Exact contribution of a complementary auxiliary deletion: the sector
`p` keeps the distinguished site, while `1-p` does not. -/
theorem auxiliary_score (τ : A →ₚ[ℂ] ℂ) (one : τ 1=1) {p : A} (P : IsStarProjection p) (k : Fin m) (θ : ℝ) :
    let D := block (Matrix.diagonal (fun j : Fin m=>if j=k then p else 1))
    arrayScore (realPartTrace τ.toLinearMap) (entries (D*free A m θ*D))=
      wall (k.val+1) θ+wall (m-k.val) θ+(wall (m+1) θ-wall (k.val+1) θ-wall (m-k.val) θ)*(τ p).re := by
  let proj : Bool→A := fun a=>if a then p else 1-p
  have pr (a : Bool) : IsStarProjection (proj a) := by cases a; exact P.one_sub; exact P
  have ort (a b : Bool) (ne : a≠b) : proj a*proj b=0 := by
    cases a <;> cases b <;> first | exact (ne rfl).elim | change (1-p)*p=0; rw [sub_mul,one_mul,P.isIdempotentElem.eq,sub_self] | change p*(1-p)=0; rw [mul_sub,mul_one,P.isIdempotentElem.eq,sub_self]
  have total : ∑ a,proj a=1 := by rw [Fintype.sum_bool]; change p+(1-p)=1; abel
  let F : Resolution Bool A := ⟨⟨proj,fun a=>(pr a).isIdempotentElem.eq,ort,total⟩,fun a=>(pr a).isSelfAdjoint⟩
  let b := fun (a : Bool) (j : Fin m)=>if a=false ∧ j=k then (0:ℂ) else 1
  let H := hamiltonian m θ
  have freeD : Matrix.diagonal (b true)*H*Matrix.diagonal (b true)=H := by simp [b]
  have cutD : Matrix.diagonal (b false)*H*Matrix.diagonal (b false)=singleWall k θ := by simp [b,H,singleWall]
  have eq : block (Matrix.diagonal (fun j : Fin m=>if j=k then p else 1))=channelDiag F b := by
    apply congrArg block; apply congrArg Matrix.diagonal; funext j; change _=∑ i : Bool,b i j • proj i; rw [Fintype.sum_bool]; by_cases e : j=k <;> simp [b,proj,e]
  dsimp only; rw [eq,show free A m θ=scalarAmp A m H from rfl,channel_score τ F b H (fun a=>by cases a <;> first | rw [cutD]; exact cut_sa _ _ | rw [freeD]; exact WallRemoval.free_sa _ _),Fintype.sum_bool,freeD,cutD,singleWall_trace]
  change H⁺.trace.re*(τ p).re+(wall (k.val+1) θ+wall (m-k.val) θ)*(τ (1-p)).re=_; rw [show H⁺.trace.re=_ from wall_trace m θ,map_sub,one,Complex.sub_re,Complex.one_re]; ring

end SynchronousBinary.Six.Path.Sectors
