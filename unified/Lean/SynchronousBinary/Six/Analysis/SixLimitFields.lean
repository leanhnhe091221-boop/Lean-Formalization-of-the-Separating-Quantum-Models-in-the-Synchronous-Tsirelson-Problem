import SynchronousBinary.Six.Analysis.SixDoubleLimit

/-! Transport bounded operator fields, their continuous functional calculus
and their normalized real traces through the flattened matrix limit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 70000
noncomputable section
namespace SynchronousBinary.Six.Front.DoubleLimit
open MatrixAnalysis Filter
open scoped ENNReal Topology CStarAlgebra ComplexOrder
variable {γ r d α : ℝ} (C : ℕ → MatrixClock γ r d α)

abbrev ambient := matrixVonNeumannAlgebra (flatDims C) (flatPos C) flatU
abbrev trace := matrixFinitePositiveTrace (flatDims C) (flatPos C) flatU
abbrev Target : Type := (ambient C).toStarSubalgebra

def toLimit : Sections C →⋆ₐ[ℂ] Target C := (matrixFiniteEmbedding (flatDims C) (flatPos C) flatU).comp (joinMap C)

def eval (i : ℕ) : Sections C →⋆ₐ[ℂ] Fib C i where
  toFun s := s i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

def Related (f : ∀ i,Fib C i) (x : Target C) : Prop := ∃ s : Sections C, (∀ i,s i=f i) ∧ toLimit C s=x

namespace Related
variable {C}
variable {f g : ∀ i,Fib C i} {x y : Target C}
theorem bounded (f : ∀ i,Fib C i) {k : ℝ} (h : ∀ i,‖f i‖≤k) : ∃ x,Related C f x := by
  let s : Sections C := ⟨f,memℓp_infty ⟨k,by rintro z ⟨i,rfl⟩; exact h i⟩⟩
  exact ⟨toLimit C s,s,fun _=>rfl,rfl⟩
lemma eq (p : Related C f x) (q : Related C g y) (e : ∀ i,f i=g i) : x=y := by
  obtain ⟨s,hs,rfl⟩ := p; obtain ⟨t,ht,rfl⟩ := q
  exact congrArg (toLimit C) (Subtype.ext (funext (fun i=>(hs i).trans ((e i).trans (ht i).symm))))
lemma zero : Related C (fun _=>0) 0 := ⟨0,fun _=>rfl,map_zero _⟩
lemma one : Related C (fun _=>1) 1 := ⟨1,fun _=>rfl,map_one _⟩
lemma add (p : Related C f x) (q : Related C g y) : Related C (fun i=>f i+g i) (x+y) := by
  obtain ⟨s,hs,rfl⟩ := p; obtain ⟨t,ht,rfl⟩ := q; exact ⟨s+t,fun i=>congrArg₂ (·+·) (hs i) (ht i),map_add ..⟩
lemma sub (p : Related C f x) (q : Related C g y) : Related C (fun i=>f i-g i) (x-y) := by
  obtain ⟨s,hs,rfl⟩ := p; obtain ⟨t,ht,rfl⟩ := q; exact ⟨s-t,fun i=>congrArg₂ (·-·) (hs i) (ht i),map_sub ..⟩
lemma mul (p : Related C f x) (q : Related C g y) : Related C (fun i=>f i*g i) (x*y) := by
  obtain ⟨s,hs,rfl⟩ := p; obtain ⟨t,ht,rfl⟩ := q; exact ⟨s*t,fun i=>congrArg₂ (·*·) (hs i) (ht i),map_mul ..⟩
lemma star' (p : Related C f x) : Related C (fun i=>star (f i)) (star x) := by
  obtain ⟨s,hs,rfl⟩ := p; exact ⟨star s,fun i=>congrArg star (hs i),map_star ..⟩
lemma smul (p : Related C f x) (a : ℝ) : Related C (fun i=>a • f i) (a • x) := by
  obtain ⟨s,hs,rfl⟩ := p; exact ⟨a • s,fun i=>congrArg (a • ·) (hs i),by simp only [←Complex.coe_smul,map_smul]⟩
lemma sq (p : Related C f x) : Related C (fun i=>(f i)^2) (x^2) := by simpa only [pow_two] using p.mul p
lemma selfAdjoint (p : Related C f x) (h : ∀ i,IsSelfAdjoint (f i)) : IsSelfAdjoint x := p.star'.eq p (fun i=>(h i).star_eq)
lemma projection (p : Related C f x) (h : ∀ i,IsStarProjection (f i)) : IsStarProjection x :=
  ⟨(p.mul p).eq p (fun i=>(h i).isIdempotentElem.eq),p.selfAdjoint (fun i=>(h i).isSelfAdjoint)⟩
lemma nonneg (p : Related C f x) (h : ∀ i,0≤f i) : 0≤x := by
  obtain ⟨s,e,rep⟩ := p
  have b (i : ℕ) : ‖CFC.sqrt (f i)‖≤‖s‖+1 := by
    have n : ‖star (CFC.sqrt (f i))*CFC.sqrt (f i)‖=‖CFC.sqrt (f i)‖*‖CFC.sqrt (f i)‖ := CStarRing.norm_star_mul_self
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ (h i)] at n
    have u := lp.norm_apply_le_norm ENNReal.top_ne_zero s i; rw [e i] at u
    nlinarith only [n,u,sq_nonneg (‖CFC.sqrt (f i)‖-(1/2:ℝ))]
  obtain ⟨w,hw⟩ := bounded _ b
  have e' := (hw.star'.mul hw).eq (⟨s,e,rep⟩ : Related C f x) (fun i=> by rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ (h i)])
  exact e' ▸ star_mul_self_nonneg _
lemma le (p : Related C f x) (q : Related C g y) (h : ∀ i,f i≤g i) : x≤y := sub_nonneg.mp ((q.sub p).nonneg (fun i=>sub_nonneg.mpr (h i)))
lemma realTrace (p : Related C f x) : Tendsto (fun i=>((C i).τ (f i)).re) (U : Filter ℕ) (𝓝 ((trace C) x).re) := by
  obtain ⟨s,e,rfl⟩ := p
  have h := (Complex.continuous_re.continuousAt.tendsto.comp (join_trace C s))
  change Tendsto _ _ (𝓝 (matrixFiniteTrace (flatDims C) (flatPos C) flatU (matrixFiniteEmbedding _ _ _ (joinMap C s))).re)
  rw [matrixFiniteTrace_embedding]; simpa only [Function.comp_def,e] using h
lemma cfc' (p : Related C f x) (z : ℝ → ℝ) (cz : Continuous z) (sa : ∀ i,IsSelfAdjoint (f i)) : Related C (fun i=>cfc z (f i)) (cfc z x) := by
  obtain ⟨s,e,rfl⟩ := p
  have ss : IsSelfAdjoint s := Subtype.ext (funext (fun i=> by change star (s i)=s i; rw [e, (sa i).star_eq]))
  refine ⟨cfc z s,fun i=>?_,(toLimit C).map_cfc z s cz.continuousOn (map_continuous _) ss (ss.map _)⟩
  exact ((eval C i).map_cfc z s cz.continuousOn (map_continuous _) ss (ss.map _)).trans (congrArg (cfc z) (e i))
private lemma posPart_cfc {A : Type*} [CStarAlgebra A] (x : A) : x⁺=cfc (·⁺ : ℝ→ℝ) x := by rw [CFC.posPart_def,cfcₙ_eq_cfc]
private lemma sqrt_cfc {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (x : A) (hx : 0≤x) : CFC.sqrt x=cfc Real.sqrt x := by rw [CFC.sqrt_eq_real_sqrt _ hx,cfcₙ_eq_cfc]
lemma posPart (p : Related C f x) (sa : ∀ i,IsSelfAdjoint (f i)) : Related C (fun i=>(f i)⁺) x⁺ := by
  simpa only [posPart_cfc] using p.cfc' (·⁺) (by fun_prop) sa
lemma sqrt (p : Related C f x) (pos : ∀ i,0≤f i) : Related C (fun i=>CFC.sqrt (f i)) (CFC.sqrt x) := by
  have hf (i : ℕ) := sqrt_cfc (f i) (pos i)
  simpa only [sqrt_cfc x (p.nonneg pos),hf] using p.cfc' Real.sqrt Real.continuous_sqrt (fun i=>(pos i).isSelfAdjoint)

end Related
end SynchronousBinary.Six.Front.DoubleLimit
