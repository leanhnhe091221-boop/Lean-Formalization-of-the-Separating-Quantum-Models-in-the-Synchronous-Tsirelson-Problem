import SynchronousBinary.Tsirelson.WordShiftPhysical
import SynchronousBinary.Tsirelson.FlowSectionVaryingChart

/-! Moving a five-question tuple into and out of the analytic chart.
The conjugation moves the fifth projection as well. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Response
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {B D : Type*} [CStarAlgebra B] [CStarAlgebra D]
  {a : Parameters} {F : Frame B} {M μ κ t ρ H ε : ℝ}

def liftTuple (S : Fin 4 → B) (p : B) : Fin 5 → B :=
  Fin.snoc (α := fun _ => B) (fun i => (1/2:ℝ) • (S i + 1)) p

lemma liftTuple_last (S : Fin 4 → B) (p : B) : liftTuple S p 4 = p :=
  Fin.snoc_last _ _

lemma liftTuple_sym (S : Fin 4 → B) (p : B) (i : Fin 4) :
    sym (liftTuple S p i.castSucc) = S i := by
  rw [liftTuple, Fin.snoc_castSucc, sym]
  module

lemma liftTuple_proj (S : Fin 4 → B) (p : B)
    (hS : ∀ i, star (S i) = S i ∧ S i * S i = 1)
    (hp : IsStarProjection p) (i : Fin 5) : IsStarProjection (liftTuple S p i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [liftTuple,Fin.snoc_last]
    exact hp
  rw [liftTuple,Fin.snoc_castSucc]
  constructor
  · change _ * _ = _
    rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,(hS j).2,one_mul,mul_one]
    module
  · simp only [IsSelfAdjoint,star_smul,star_trivial,star_add,(hS j).1,star_one]

def extract (P : Fin 5 → B) (i : Fin 4) := sym (P i.castSucc)

lemma extract_sym (P : Fin 5 → B) (hp : ∀ i, IsStarProjection (P i)) (i : Fin 4) :
    star (extract P i) = extract P i ∧ extract P i * extract P i = 1 :=
  ⟨by simp only [extract,sym,star_sub,star_add,star_one,(hp _).isSelfAdjoint.star_eq],
    sym_sq _ (hp _).isIdempotentElem.eq⟩

lemma sum_face (P : Fin 5 → B) (w : Fin 4 → ℝ) (b t : ℝ) :
    face P w b t ↔ ∑ i, w i • extract P i = b • (1:B) + t • P 4 := by
  unfold face plus extract
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

lemma map_face (φ : B →⋆ₐ[ℝ] D) (P : Fin 5 → B)
    {w : Fin 4 → ℝ} {b : ℝ} (h : face P w b t) : face (φ ∘ P) w b t := by
  simpa only [face, plus, sym,Function.comp_apply,map_sub,map_add,map_smul,map_one] using
    congrArg φ h

lemma map_reading (φ : B →⋆ₐ[ℝ] D) {σ : B →ₗ[ℝ] ℝ} {τ : D →ₗ[ℝ] ℝ}
    (h : ∀ x, τ (φ x) = σ x) (a : Parameters) (P : Fin 5 → B) :
    a.reading τ (φ ∘ P) = a.reading σ P := by
  simp only [Parameters.reading, field,plus,minus,sym,Function.comp_apply,← h,
    map_mul,map_add,map_sub,map_one,map_smul,map_pow]

def conjugate (u : B) (h : star u * u = 1) (h' : u * star u = 1) : B →⋆ₐ[ℝ] B where
  toFun x := star u * x * u
  map_one' := by rw [mul_one,h]
  map_zero' := by rw [mul_zero,zero_mul]
  map_add' _ _ := by rw [mul_add,add_mul]
  map_mul' x y := by
    simp only [mul_assoc]
    rw [← mul_assoc u (star u),h',one_mul]
  map_star' x := by rw [star_mul,star_mul,star_star,mul_assoc]
  commutes' t := by
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,h]

lemma conjugate_trace (u : B) (h : star u * u = 1) (h' : u * star u = 1)
    (σ : B →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a)) (x : B) :
    σ (conjugate u h h' x) = σ x := by
  change σ (star u * x * u) = _
  rw [cyc _ u,← mul_assoc,h',one_mul]

lemma conjugate_extract (u : B) (h : star u * u = 1) (h' : u * star u = 1)
    (P : Fin 5 → B) (i : Fin 4) :
    extract (conjugate u h h' ∘ P) i = star u * extract P i * u := by
  change _ = conjugate u h h' (extract P i)
  simp only [extract,sym,map_sub,map_add,map_one,Function.comp_apply]

def Forward (F : Frame B) (H ε : ℝ) :=
  ∀ x : B, ‖x‖ < ε → star x = x → F.E x = 0 →
    ∃ S : Fin 4 → B, (∀ i, star (S i) = S i ∧ S i * S i = 1) ∧
      ∑ i, F.w i • S i = F.b • (1:B) + x ∧
      ∀ i, ‖S i - F.s i - direction F x i‖ ≤ H * ‖x‖^2

def Backward (F : Frame B) (H ε : ℝ) :=
  ∀ Y : Fin 4 → B, (∀ i, ‖Y i - F.s i‖ < ε) →
    (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
    ∃ x u : B, star x = x ∧ F.E x = 0 ∧ star u * u = 1 ∧ u * star u = 1 ∧
      ∑ i, F.w i • (star u * Y i * u) = F.b • (1:B) + x ∧
      ∀ i, ‖star u * Y i * u - F.s i - direction F x i‖ ≤ H * ‖x‖^2

theorem chart_bounds {J : Type*} {A : J → Type*} [∀ j, CStarAlgebra (A j)] [∀ j, NormOneClass (A j)]
    (V : Flow.Varying A) (ho : ∀ j, (V.F j).OrbitExact) :
    ∃ H ε : ℝ, 0 < H ∧ 0 < ε ∧
      ∀ j, Forward (V.F j) H ε ∧ Backward (V.F j) H ε :=
  V.chart_bounds ho

variable {I A : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra A]
    {σ : B →ₗ[ℝ] ℝ} {τ : A →ₗ[ℝ] ℝ} {e : A} {L : Blocks σ τ e I}
    {c f : I → ℝ} {K : ShiftKernel (Option I)}

theorem Spectral.forward (h : Spectral L F a M μ κ t ρ c f K) (sec : Forward F H ε)
    (ht : 0 < t) (hu : t ≤ 1) (he : 2*t < ε) (hh : 0 ≤ H) (hm : 4*H ≤ M)
    (p : B) (hp : IsStarProjection p) (hs : ∑ i, L.π p i i = κ • e) :
    ∃ Q : Fin 5 → B, (∀ i, IsStarProjection (Q i)) ∧ face Q a.w a.b t ∧
      Expansion τ e (L.π p) c t μ (allowance I M t) K f (a.reading σ Q) := by
  have hx := (h.partialTrace p).mpr hs
  obtain ⟨S,hS,hw,hb⟩ := sec (t • center ρ p) ((small_center hp h.scalar ht.le).trans_lt he)
    (by simp only [center,star_smul,star_trivial,star_sub,star_one,hp.isSelfAdjoint.star_eq])
    (by rw [map_smul,hx,smul_zero])
  refine ⟨liftTuple S p,liftTuple_proj S p hS hp,?_,?_⟩
  · rw [sum_face,← h.weights,liftTuple_last,h.target]
    simp only [extract,liftTuple_sym,hw,center]
    module
  · have eq : (fun i : Fin 4 => sym (liftTuple S p i.castSucc)) = S :=
      funext (liftTuple_sym S p)
    rw [Parameters.reading,liftTuple_last,← a.eval_sym,eq]
    exact h.expansion ht.le hu hh hm p hp hx S hb

theorem Spectral.backward (h : Spectral L F a M μ κ t ρ c f K) (sec : Backward F H ε)
    (ht : 0 < t) (hu : t ≤ 1) (hh : 0 ≤ H) (hm : 4*H ≤ M)
    (cyc : ∀ x y, σ (x*y) = σ (y*x))
    (P : Fin 5 → B) (hp : ∀ i, IsStarProjection (P i))
    (hf : face P a.w a.b t) (hn : ∀ i, ‖extract P i - F.s i‖ < ε) :
    ∃ Q : Matrix (Option I) (Option I) A, IsStarProjection Q ∧ (∑ i, Q i i) = κ • e ∧
      Expansion τ e Q c t μ (allowance I M t) K f (a.reading σ P) := by
  obtain ⟨x,u,_,hx,hus,huu,hs,hb⟩ := sec (extract P) hn (extract_sym P hp)
  let φ := conjugate u hus huu
  let R := φ ∘ P
  have hR : face R a.w a.b t := map_face φ P hf
  have eq (i) : star u * extract P i * u = extract R i := (conjugate_extract u hus huu P i).symm
  simp only [eq] at hs hb
  rw [sum_face,← h.weights,h.target,hs] at hR
  have ex : x = t • center ρ (R 4) := by
    apply add_left_cancel (a:=F.b • (1:B))
    rw [hR,center]
    module
  rw [ex,map_smul] at hx
  rw [ex] at hb
  have he := (smul_eq_zero.mp hx).resolve_left ht.ne'
  have hq : IsStarProjection (R 4) := (hp 4).map φ
  refine ⟨L.π (R 4),⟨?_,?_⟩,(h.partialTrace _).mp he,?_⟩
  · change L.π (R 4) * L.π (R 4) = _
    rw [← map_mul,hq.isIdempotentElem.eq]
  · change star (L.π (R 4)) = _
    rw [← map_star,hq.isSelfAdjoint.star_eq]
  · have hr : a.reading σ R = a.reading σ P :=
      map_reading φ (conjugate_trace u hus huu σ cyc) a P
    rw [← hr,Parameters.reading,← a.eval_sym]
    exact h.expansion ht.le hu hh hm (R 4) hq he (extract R) hb

end SynchronousBinary.Tsirelson.Word.Shift

