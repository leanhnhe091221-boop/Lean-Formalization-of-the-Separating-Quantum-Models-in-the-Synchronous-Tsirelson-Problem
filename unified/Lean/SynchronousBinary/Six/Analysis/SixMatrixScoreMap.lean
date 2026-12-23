import SynchronousBinary.Six.Analysis.SixTridiagonalScore

/-! Nonunital amplification preserves the positive part. Consequently the
unnormalized trace over the sites scales by exactly the same constant as the
coefficient trace; no factor of K is lost or counted twice. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Six.Path
open Front Flow Finset HilbertMatrix Matrix
open scoped ComplexOrder CStarAlgebra Classical
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {J : Type} [Fintype J] {e : A}

def fullPVM (F : Resolution J A) : CornerPVM (1:A) J := ⟨F.proj,F.isProj,fun h=>F.orth _ _ h,F.total⟩

def mapPVM (ψ : A →⋆ₙₐ[ℂ] B) (F : CornerPVM e J) : CornerPVM (ψ e) J :=
  ⟨fun i=>ψ (F.proj i),fun i=>(F.projection i).map ψ,fun ne=>by rw [←map_mul,F.orth ne,map_zero],(map_sum ψ _ _).symm.trans (congrArg ψ F.total)⟩
lemma map_field (ψ : A →⋆ₙₐ[ℂ] B) (F : CornerPVM e J) (f : J → ℝ) : (mapPVM ψ F).field f=ψ (F.field f) := by
  simp only [CornerPVM.field,mapPVM,map_sum,←Complex.coe_smul,map_smul]

def mapSite (ψ : A →⋆ₙₐ[ℂ] B) (s : SiteData e) : SiteData (ψ e) := ⟨s.Label,mapPVM ψ s.pvm,s.x,s.bit,s.lower,s.upper⟩
def matrixMap {I : Type*} [Fintype I] (ψ : A →⋆ₙₐ[ℂ] B) : Matrix I I A →⋆ₙₐ[ℂ] Matrix I I B where
  toFun m := m.map ψ
  map_zero' := by ext i j; exact map_zero ψ
  map_add' _ _ := by ext i j; exact map_add ψ _ _
  map_mul' X Y := by apply Matrix.ext; intro i j; simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
  map_smul' _ _ := by ext i j; exact map_smul ψ _ _
  map_star' _ := by ext i j; exact map_star ψ _

lemma matrixMap_diag {K : ℕ} (ψ : A →⋆ₙₐ[ℂ] B) (u : Fin K → A) : matrixMap ψ (Matrix.diagonal u)=Matrix.diagonal fun i=>ψ (u i) := by
  apply Matrix.ext; intro i j; change ψ ((Matrix.diagonal u) i j)=_; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
lemma matrixMap_path {K : ℕ} (ψ : A →⋆ₙₐ[ℂ] B) (s : Fin K → SiteData e) (d vu a b c : ℝ) :
    pathMatrix (fun i=>mapSite ψ (s i)) d vu a b c=matrixMap ψ (pathMatrix s d vu a b c) := by
  have cut (i) : (mapSite ψ (s i)).keep=ψ (s i).keep := by simp only [SiteData.keep,mapSite,map_field,map_sub]
  have pot (i) : (mapSite ψ (s i)).potential a b c=ψ ((s i).potential a b c) := map_field ..
  have wt : upper (fun i=>(mapSite ψ (s i)).weight d)=matrixMap ψ (upper fun i=>(s i).weight d) := by
    apply Matrix.ext; intro i j; change (if _ then _ else 0)=ψ (if i.val+1=j.val then _ else _); split_ifs; exact map_field ..; exact (map_zero _).symm
  simp only [pathMatrix,cut,pot,wt,map_mul,map_sub,map_add,map_star,matrixMap_diag,←Complex.coe_smul,map_smul]

lemma path_selfAdjoint {K : ℕ} (unit : IsSelfAdjoint e) (s : Fin K → SiteData e) (d vu a b c : ℝ) : IsSelfAdjoint (pathMatrix s d vu a b c) := by
  have diag (f : Fin K → A) (h : ∀ i,IsSelfAdjoint (f i)) : IsSelfAdjoint (Matrix.diagonal f) := by
    change (Matrix.diagonal f)ᴴ=_; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; exact (h i).star_eq
  let p := Matrix.diagonal (fun i=>(s i).keep); let u := upper (fun i=>(s i).weight d)
  have pp : IsSelfAdjoint p := diag _ (fun i=>unit.sub ((s i).pvm.field_sa _))
  have m := diag (fun i=>(s i).potential a b c) (fun i=>(s i).pvm.field_sa _)
  have su : IsSelfAdjoint (u+star u) := by simp only [IsSelfAdjoint,star_add,star_star,add_comm]
  have full := m.sub ((IsSelfAdjoint.all vu).smul su)
  change star (p*(_-vu • (u+star u))*p)=p*(_-vu • (u+star u))*p; rw [star_mul,star_mul,pp.star_eq,full.star_eq,mul_assoc]

variable {V V' I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V'] [Fintype I] [DecidableEq I]
variable {M : VonNeumannAlgebra V} {N : VonNeumannAlgebra V'}
lemma positive_map (ψ : M.toStarSubalgebra →⋆ₙₐ[ℂ] N.toStarSubalgebra) (h : Matrix I I M.toStarSubalgebra) (sa : IsSelfAdjoint h) :
    positiveMatrix N (matrixMap ψ h)=matrixMap ψ (positiveMatrix M h) := by
  let P := amplificationEquiv (I := I) M; let Q := amplificationEquiv (I := I) N
  let f : (amplification (I := I) M).toStarSubalgebra →⋆ₙₐ[ℂ] (amplification (I := I) N).toStarSubalgebra := Q.toNonUnitalStarAlgHom.comp ((matrixMap (I := I) ψ).comp P.symm.toNonUnitalStarAlgHom)
  have positive {x : (amplification (I := I) M).toStarSubalgebra} (px : 0≤x) : 0≤f x := by
    have h := star_mul_self_nonneg (f (CFC.sqrt x)); rwa [←map_star,←map_mul,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ px] at h
  let z := P h
  have sz : IsSelfAdjoint z := sa.map P.toStarAlgHom
  have parts := CFC.posPart_negPart_unique (show f z=f z⁺-f z⁻ by rw [←map_sub,CFC.posPart_sub_negPart z sz])
    (show f z⁺*f z⁻=0 by rw [←map_mul,CFC.posPart_mul_negPart,map_zero]) (positive (CFC.posPart_nonneg _)) (positive (CFC.negPart_nonneg _))
  have e : f z=Q (matrixMap ψ h) := by change Q (matrixMap ψ (P.symm (P h)))=_; rw [P.symm_apply_apply]
  change Q.symm (Q (matrixMap ψ h))⁺=matrixMap ψ (P.symm z⁺); exact Q.symm_apply_eq.mpr (e ▸ parts.1)
lemma score_map (ψ : M.toStarSubalgebra →⋆ₙₐ[ℂ] N.toStarSubalgebra) (τ : M.toStarSubalgebra →ₗ[ℝ] ℝ) (σ : N.toStarSubalgebra →ₗ[ℝ] ℝ) {c : ℝ} (pres : ∀ x,σ (ψ x)=c*τ x)
    (h : Matrix I I M.toStarSubalgebra) (sa : IsSelfAdjoint h) : positiveScore σ (matrixMap ψ h)=c*positiveScore τ h := by
  unfold positiveScore; rw [positive_map ψ h sa,mul_sum]; exact sum_congr rfl (fun i _=>pres _)
end SynchronousBinary.Six.Path
