import SynchronousBinary.Tsirelson.EmbeddingRelations

/-! §17. Simultaneous lifting of spectral tests. The graph is a real
linear subspace, single-valued on its domain. Its domain need not be
closed under products. The two polynomial relations are lifted by
including their spectral projections among the countable tests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

namespace SpectralTest
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]

def pos (x : A) := (1/2 : ℝ) • (x*x+x)
def neg (x : A) := (1/2 : ℝ) • (x*x-x)
def top (x : A) := (1/3 : ℝ) • (1+x)

def tests (S : Set A) : Set A :=
  insert 1 (S ∪ pos '' S ∪ neg '' S ∪ top '' S)

theorem pos_proj {x : A} (hs : star x = x) (h : x*x*x=x) : IsStarProjection (pos x) := by
  constructor
  · change pos x * pos x = pos x
    unfold pos
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have he : (x*x+x)*(x*x+x) = (x*x+x)+(x*x+x) := by
      rw [add_mul, mul_add, mul_add, ← mul_assoc (x*x), h, ← mul_assoc, h]
      abel
    rw [he,←two_smul ℝ,smul_smul]
    norm_num
  · change star (pos x) = pos x
    simp [pos,star_mul,hs]

theorem neg_proj {x : A} (hs : star x = x) (h : x*x*x=x) : IsStarProjection (neg x) := by
  have he : neg x = pos (-x) := by simp [pos,neg,sub_eq_add_neg]
  rw [he]
  exact pos_proj (by rw [star_neg, hs]) (by simp [h])

omit [StarModule ℝ A] [StarRing A] in
theorem disjoint {x : A} (h : x*x*x=x) : pos x * neg x = 0 := by
  unfold pos neg
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, mul_sub, ← mul_assoc (x*x), h,
    ← mul_assoc, h, sub_add_sub_cancel, sub_self, smul_zero, smul_zero]

theorem top_proj {x : A} (hs : star x = x) (h : x*x=1+1+x) : IsStarProjection (top x) := by
  constructor
  · change top x * top x = top x
    unfold top
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have he : (1+x)*(1+x) = (3 : ℝ) • (1+x) := by
      rw [add_mul,one_mul,mul_add,mul_one,h,show (3 : ℝ)=1+1+1 by norm_num,
        add_smul,add_smul,one_smul]
      abel
    rw [he,smul_smul]
    norm_num
  · change star (top x) = top x
    simp [top,hs]

/-- These are precisely the properties of the span supplied by pairwise
moment matching. The lift of a test uses the same graph for all tests. -/
structure Match (S : Set A) (τ : A →ₗ[ℝ] ℝ) (θ : B →ₗ[ℝ] ℝ) where
  R : Submodule ℝ (A × B)
  unit : ((1 : A),(1 : B)) ∈ R
  unique : ∀ {a b c}, (a,b) ∈ R → (a,c) ∈ R → b = c
  gram : ∀ {a b c d}, (a,b) ∈ R → (c,d) ∈ R → θ (star b * d) = τ (star a * c)
  proj : ∀ {x}, x ∈ tests S → IsStarProjection x → ∃ y, (x,y) ∈ R ∧ IsStarProjection y
  orthog : ∀ {x y a b}, (x,a) ∈ R → (y,b) ∈ R → IsStarProjection a →
    IsStarProjection b → x*y=0 → a*b=0

variable {S : Set A} {τ : A →ₗ[ℝ] ℝ} {θ : B →ₗ[ℝ] ℝ}

omit [StarModule ℝ B] in
theorem Match.cubic (M : Match S τ θ) {x : A} (hx : x ∈ S) (hs : star x = x)
    (h : x*x*x=x) : ∃ y, (x,y) ∈ M.R ∧ star y = y ∧ (x*x,y*y) ∈ M.R ∧ y*y*y=y := by
  obtain ⟨a,ha,hap⟩ := M.proj (x := pos x)
    (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨x,hx,rfl⟩)))) (pos_proj hs h)
  obtain ⟨b,hb,hbp⟩ := M.proj (x := neg x)
    (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨x,hx,rfl⟩))) (neg_proj hs h)
  have hab := M.orthog ha hb hap hbp (disjoint h)
  have hba : b*a=0 := by
    simpa only [star_mul, hap.isSelfAdjoint.star_eq, hbp.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hab
  have hd : pos x - neg x = x := by
    unfold pos neg
    rw [← smul_sub, show x*x+x-(x*x-x) = x+x by abel, ← two_smul ℝ, smul_smul]
    norm_num
  have hp : pos x + neg x = x*x := by
    unfold pos neg
    rw [← smul_add, show x*x+x+(x*x-x) = x*x+x*x by abel, ←two_smul ℝ,smul_smul]
    norm_num
  have he : (a-b)*(a-b)=a+b := by
    rw [sub_mul,mul_sub,mul_sub,hap.isIdempotentElem.eq,hab,hba,hbp.isIdempotentElem.eq]
    abel
  refine ⟨a-b,?_,?_,?_,?_⟩
  · rw [← hd]; exact M.R.sub_mem ha hb
  · rw [star_sub,hap.isSelfAdjoint.star_eq,hbp.isSelfAdjoint.star_eq]
  · rw [he,← hp]; exact M.R.add_mem ha hb
  · rw [he,add_mul,mul_sub,mul_sub,hap.isIdempotentElem.eq,hab,hba,hbp.isIdempotentElem.eq]
    abel

omit [StarModule ℝ B] in
theorem Match.quadratic (M : Match S τ θ) {x : A} (hx : x ∈ S) (hs : star x = x)
    (h : x*x=1+1+x) {y : B} (hy : (x,y) ∈ M.R) : y*y=1+1+y := by
  obtain ⟨a,ha,hap⟩ := M.proj (x := top x)
    (Set.mem_insert_of_mem _ (Or.inr ⟨x,hx,rfl⟩)) (top_proj hs h)
  have hm : ((3:ℝ) • top x - 1,(3:ℝ) • a - 1) ∈ M.R :=
    M.R.sub_mem (M.R.smul_mem (3 : ℝ) ha) M.unit
  have hd : (3:ℝ) • top x - 1 = x := by
    unfold top
    rw [smul_smul, show (3:ℝ)*(1/3)=1 by norm_num,one_smul]
    abel
  rw [hd] at hm
  rw [M.unique hy hm, show (3:ℝ)=1+1+1 by norm_num, add_smul, add_smul, one_smul]
  simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,hap.isIdempotentElem.eq]
  abel

def realUltratrace (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) :
    MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ) →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((matrixUltratraceLinear d hd (hyperfilter ℕ)).restrictScalars ℝ)

/-- Every countable set of the two types of tests can be lifted
simultaneously if every finite projection system is approximable. -/
theorem match_exists (hS : S.Countable) (hτ : τ 1 = 1)
    (h : ∀ (n : ℕ) (P : Fin n → A), (∀ i, IsStarProjection (P i)) →
      MatrixApproximable (fun i j => τ (P i * P j))) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n), Nonempty (Match S τ (realUltratrace d hd)) := by
  let T := {x ∈ tests S | IsStarProjection x}
  have hcount : T.Countable := by
    apply Set.Countable.mono (s₂ := tests S)
    · intro x hx; exact hx.1
    · exact (((hS.union (hS.image pos)).union (hS.image neg)).union (hS.image top)).insert _
  have hone : (1:A) ∈ T := ⟨Set.mem_insert _ _, ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩⟩
  obtain ⟨P,hP⟩ := hcount.exists_eq_range ⟨1,hone⟩
  have hp (i : ℕ) : IsStarProjection (P i) := by
    have hi : P i ∈ T := hP.symm ▸ Set.mem_range_self i
    exact hi.2
  obtain ⟨d,hd,Q,hq,he,_,hu⟩ := countable_projection_transfer τ P hp
    (fun n => h n (fun i => P i.val) (fun i => hp i.val))
  let θ := realUltratrace d hd
  have hm (i j) : θ (Q i * Q j) = τ (P i * P j) := he i j
  have hf (x) (hx : θ (star x*x)=0) : x=0 :=
    (matrixUltratrace_faithful d hd (hyperfilter ℕ) x).mp
      (Complex.ext hx (matrixUltratrace_gram_im d hd (hyperfilter ℕ) x))
  have ht (x y) : θ (x*y)=θ (y*x) :=
    congrArg Complex.re (matrixUltratrace_mul_comm d hd (hyperfilter ℕ) x y)
  have hθ : θ 1 = 1 := congrArg Complex.re (matrixUltratrace_one d hd (hyperfilter ℕ))
  let R := ProjectionTransfer.graph P Q
  have hR (i) : (P i,Q i) ∈ R := Submodule.subset_span ⟨i,rfl⟩
  have hg {a b c e} (hab : (a,b) ∈ R) (hce : (c,e) ∈ R) :
      θ (star b * e) = τ (star a * c) := ProjectionTransfer.graph_gram hp hq hm hab hce
  refine ⟨d,hd,⟨⟨R,?_,fun {_ _ _} hb hc => hu _ _ _ hb hc,
    fun {_ _ _ _} => hg,?_,?_⟩⟩⟩
  · rw [hP] at hone
    obtain ⟨i,hi⟩ := hone
    have hi' : θ (Q i) = 1 := by
      simpa only [hi,one_mul,(hq i).isIdempotentElem.eq,hτ] using hm i i
    have hqi : Q i = 1 := by
      apply sub_eq_zero.mp
      apply hf
      rw [star_sub,star_one,(hq i).isSelfAdjoint.star_eq,sub_mul,mul_sub,mul_one,
        (hq i).isIdempotentElem.eq,sub_self,one_mul,map_sub,map_zero,map_sub,hi',hθ]
      norm_num
    simpa only [hi,hqi] using hR i
  · intro x hx hpx
    have hx' : x ∈ T := ⟨hx,hpx⟩
    rw [hP] at hx'
    obtain ⟨i,rfl⟩ := hx'
    exact ⟨Q i,hR i,hq i⟩
  · intro x y a b hxa hyb ha hb hxy
    have hzero : θ (a*b) = 0 := by
      have hgram := hg hxa hyb
      have hsa : star x = x := by
        have hsa' {v w} (hv : (v,w) ∈ R) : star v = v := by
          change (v,w) ∈ Submodule.span ℝ (Set.range fun i => (P i,Q i)) at hv
          suffices ∀ z ∈ Submodule.span ℝ (Set.range fun i => (P i,Q i)), star z.1 = z.1
            from this (v,w) hv
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz => obtain ⟨i,rfl⟩ := hz; exact (hp i).isSelfAdjoint.star_eq
          | zero => simp
          | add z w _ _ h₁ h₂ => simp [h₁,h₂]
          | smul a z _ hz =>
            change star (a • z.1) = a • z.1
            rw [star_smul, star_trivial, hz]
        exact hsa' hxa
      rw [ha.isSelfAdjoint.star_eq,hsa,hxy,map_zero] at hgram
      exact hgram
    apply hf
    rw [star_mul,hb.isSelfAdjoint.star_eq,ha.isSelfAdjoint.star_eq,mul_assoc,
      ← mul_assoc a,ha.isIdempotentElem.eq,ht,mul_assoc,hb.isIdempotentElem.eq,hzero]

end SpectralTest
end SynchronousBinary.Tsirelson
