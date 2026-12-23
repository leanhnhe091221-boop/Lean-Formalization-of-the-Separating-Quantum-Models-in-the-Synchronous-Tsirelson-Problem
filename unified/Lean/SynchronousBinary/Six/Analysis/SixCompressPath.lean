import SynchronousBinary.Six.Analysis.SixArrayLimits
import SynchronousBinary.Six.Analysis.SixCornerPathComparison

/-! Compress finite matrix corner PVMs onto the range of the actual root
projection. The site sum is unchanged and the trace divisor is exactly its
rank divided by the ambient dimension. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Path.Chart
open MatrixAnalysis Flow Finset Matrix
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ} (C : Chart I J K)
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {e : A} {e' : B}
lemma natural (ψ : A →⋆ₙₐ[ℂ] B) (F : CornerPVM e I) (E : CornerPVM e J) (F' : CornerPVM e' I) (E' : CornerPVM e' J) (unit : ψ e=e')
    (f : ∀ i,ψ (F.proj i)=F'.proj i) (g : ∀ i,ψ (E.proj i)=E'.proj i) (i₀ j₀) (d vu a b c : ℝ) :
    matrixMap ψ (pathMatrix (C.sites F E i₀ j₀) d vu a b c)=pathMatrix (C.sites F' E' i₀ j₀) d vu a b c := by
  subst e'
  have ext {T : Type} [Fintype T] (p : CornerPVM e T) (q : CornerPVM (ψ e) T) (h : ∀ t,ψ (p.proj t)=q.proj t) : mapPVM ψ p=q := by
    cases q with | mk f pr orth sum =>
      have e : (fun i=>ψ (p.proj i))=f := funext h
      subst f; rfl
  rw [←ext F F' f,←ext E E' g,←matrixMap_path]; congr 1; funext i
  by_cases h : C.side i
  · simp only [sites,if_pos h]; rfl
  · simp only [sites,if_neg h]; rfl
end SynchronousBinary.Six.Path.Chart

namespace SynchronousBinary.Six.CornerMatrices
open MatrixAnalysis Flow SynchronousBinary.Six.Path Finset Matrix
open scoped CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {d r : ℕ}

def embed (W : Matrix (Fin d) (Fin r) ℂ) (iso : Wᴴ*W=1) : CMatrix r →⋆ₙₐ[ℂ] CMatrix d where
  toFun x := W*x*Wᴴ
  map_zero' := by change W*(0:CMatrix r)*Wᴴ=0; simp
  map_add' a b := by change W*(a+b)*Wᴴ=_; rw [Matrix.mul_add,Matrix.add_mul]
  map_mul' a b := by
    calc _ = W*(a*(Wᴴ*W)*b)*Wᴴ := by rw [iso,mul_one]
         _ = _ := by simp only [Matrix.mul_assoc]
  map_smul' c x := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl
  map_star' x := by simp only [Matrix.star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
lemma trace_embed {e : CMatrix d} (W : Matrix (Fin d) (Fin r) ℂ) (iso : Wᴴ*W=1) (_onto : W*Wᴴ=e) (hr : 0<r) (te : e.trace=(r:ℂ)) (x : CMatrix r) :
    mTrace d (embed W iso x)=mTrace d e*mTrace r x := by
  have eq : (embed W iso x).trace=x.trace := by change (W*x*Wᴴ).trace=_; rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,iso,Matrix.one_mul]
  simp only [mTrace_norm,normalizedTrace,Complex.div_natCast_re,eq,te,Complex.natCast_re]; field_simp

lemma compress_pvm {e : CMatrix d} {I : Type*} [Fintype I] (p : IsStarProjection e) (W : Matrix (Fin d) (Fin r) ℂ) (iso : Wᴴ*W=1) (onto : W*Wᴴ=e) (F : CornerPVM e I) :
    ∃ T : Resolution I (CMatrix r),∀ i,embed W iso (T.proj i)=F.proj i := by
  let Q (i : I) := Wᴴ*F.proj i*W
  have pr (i) := frame_compression_projection W onto (F.projection i) (F.right p.isSelfAdjoint i)
  let T : Resolution I (CMatrix r) := {
    proj := Q
    idem := fun i=>(pr i).isIdempotentElem.eq
    selfAdjoint := fun i=>(pr i).isSelfAdjoint
    orth := fun i j ne=>by rw [show Q i*Q j=_ from frame_compression_product W onto _ _ (F.right p.isSelfAdjoint i),F.orth ne,Matrix.mul_zero,Matrix.zero_mul]
    total := by
      dsimp only [Q]; rw [←Matrix.sum_mul,←Matrix.mul_sum,F.total,←onto]
      calc _ = (Wᴴ*W)*(Wᴴ*W) := by simp only [Matrix.mul_assoc]
           _ = _ := by rw [iso,mul_one] }
  refine ⟨T,fun i=>?_⟩; change W*(Wᴴ*F.proj i*W)*Wᴴ=F.proj i
  calc _ = (W*Wᴴ)*F.proj i*(W*Wᴴ) := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [onto,F.left,F.right p.isSelfAdjoint]

lemma compress_score {e : CMatrix d} {I J : Type} [Fintype I] [Fintype J] {K : ℕ} (C : Chart I J K) (i₀ : I) (j₀ : J) (F : CornerPVM e I) (E : CornerPVM e J)
    (ep : IsStarProjection e) (hd : 0<d) (nz : e≠0) (bias vu a b c : ℝ) :
    ∃ (r : ℕ) (_ : 0<r) (L : Resolution I (CMatrix r)) (R : Resolution J (CMatrix r)),
      arrayScore (mTrace d) (pathMatrix (C.sites F E i₀ j₀) bias vu a b c)/mTrace d e=arrayScore (mTrace r) (pathMatrix (C.sites (fullPVM L) (fullPVM R) i₀ j₀) bias vu a b c) := by
  obtain ⟨r,hr,W,iso,onto,te⟩ := exists_projection_frame ep nz
  obtain ⟨L,lf⟩ := compress_pvm ep W iso onto F; obtain ⟨R,rf⟩ := compress_pvm ep W iso onto E
  have one : embed W iso 1=e := by change W*(1:CMatrix r)*Wᴴ=e; rw [Matrix.mul_one,onto]
  have scalar : mTrace d e≠0 := by rw [mTrace_norm,normalizedTrace,Complex.div_natCast_re,te,Complex.natCast_re]; positivity
  let x := pathMatrix (C.sites (fullPVM L) (fullPVM R) i₀ j₀) bias vu a b c
  have eq := C.natural (embed W iso) (fullPVM L) (fullPVM R) F E one lf rf i₀ j₀ bias vu a b c
  refine ⟨r,hr,L,R,(div_eq_iff scalar).mpr ?_⟩; rw [←eq,arrayScore_map (embed W iso) _ _ (mTrace d e) (trace_embed W iso onto hr te) _ (path_selfAdjoint (IsSelfAdjoint.one _) ..),mul_comm]
end SynchronousBinary.Six.CornerMatrices
