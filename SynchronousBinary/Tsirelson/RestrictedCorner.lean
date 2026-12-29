import SynchronousBinary.Tsirelson.RestrictedClass
import SynchronousBinary.Tsirelson.RestrictedCopies

/-! A normalized corner embeds into a further tracial ultraproduct of
amplifications. With n + 1 copies and projection mass t, the chosen size
is floor ((n + 1) t) + 1, so their total normalized mass tends to one. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter VonNeumannFactor ProjectionCorner
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

namespace Corners

def size (t : ℝ) (n : ℕ) : ℕ := ⌊((n : ℝ)+1)*t⌋₊ + 1

theorem size_pos (t : ℝ) (n : ℕ) : 0 < size t n := Nat.succ_pos _

theorem size_lt (t : ℝ) (n : ℕ) : ((n+1 : ℕ) : ℝ) * t < size t n := by
  simp only [size,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem ratio (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => ((n+1 : ℕ) : ℂ) / size t n) atTop (𝓝 ((t : ℂ)⁻¹)) := by
  have h : Tendsto (fun n => (size t n : ℝ) / (n+1:ℝ)) atTop (𝓝 t) := by
    have h' : Tendsto (fun n : ℕ => t + 1/((n:ℝ)+1)) atTop (𝓝 t) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' ?_ ?_
    · intro n
      rw [le_div_iff₀ (by positivity),mul_comm]
      simpa only [Nat.cast_add,Nat.cast_one] using (size_lt t n).le
    · intro n
      have hn := Nat.floor_le (show 0 ≤ ((n:ℝ)+1)*t by positivity)
      rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm t]
      simpa only [size,Nat.cast_add,Nat.cast_one] using add_le_add_left hn 1
  have ht' := Complex.continuous_ofReal.continuousAt.tendsto.comp (h.inv₀ ht.ne')
  simpa only [Function.comp_def,inv_div,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_one,Nat.cast_add,Nat.cast_one] using ht'

variable (X : Space) (p : X.Alg) (hp : IsStarProjection p)

private theorem corner_closed : IsClosed (starSubalgebra p hp : Set X.Alg) := by
  have he : (starSubalgebra p hp : Set X.Alg) = {a | p*a=a} ∩ {a | a*p=a} := by
    exact Set.ext fun _ => Subsemigroup.mem_corner_iff hp.isIdempotentElem
  rw [he]
  exact (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq (by fun_prop) continuous_id)

theorem sections (Y : ℕ → Space) (g : ∀ n, Corner p hp →⋆ₙₐ[ℂ] (Y n).Alg) :
    ∃ G : Corner p hp →⋆ₙₐ[ℂ] Sections Y, ∀ x n, G x n = g n x := by
  let : IsClosed (starSubalgebra p hp : Set X.Alg) := corner_closed X p hp
  let G : Corner p hp →⋆ₙₐ[ℂ] Sections Y :=
    { toFun := fun a => bounded Y (fun n => g n a) ‖(a : X.Alg)‖
        (fun n => NonUnitalStarAlgHom.norm_apply_le (g n) a)
      map_zero' := ext _ _ _ (fun n => map_zero (g n))
      map_mul' := fun a b => ext _ _ _ (fun n => map_mul (g n) a b)
      map_add' := fun a b => ext _ _ _ (fun n => map_add (g n) a b)
      map_star' := fun a => ext _ _ _ (fun n => map_star (g n) a)
      map_smul' := fun c a => ext _ _ _ (fun n => map_smul (g n) c a) }
  exact ⟨G,fun _ _ => rfl⟩

theorem unitalize {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₙₐ[ℂ] X.Alg) (hf : X.tr (f 1) = 1)
    (faith : ∀ a, X.tr (star a * a) = 0 → a = 0) :
    ∃ F : A →⋆ₐ[ℂ] X.Alg, ∀ a, F a = f a := by
  have h : f 1 = 1 := by
    have p := ((IsStarProjection.one A).map f).one_sub
    have h0 : 1-f 1 = 0 := faith _ (by
      rw [p.isSelfAdjoint.star_eq,p.isIdempotentElem.eq,map_sub,X.one,hf,sub_self])
    exact (sub_eq_zero.mp h0).symm
  refine ⟨{ toFun := f
            map_one' := h
            map_zero' := map_zero f
            map_add' := map_add f
            map_mul' := map_mul f
            map_star' := map_star f
            commutes' := fun c => by
              rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,h] },
    fun _ => rfl⟩

theorem into_product (hf : IsFactor X.M) (ht : 0 < (X.tr p).re)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (hb : ∀ n : ℕ, ((n+1 : ℕ) : ℝ) * (X.tr p).re < d n)
    (hr : Tendsto (fun n => ((n+1 : ℕ) : ℂ) / d n) atTop (𝓝 (((X.tr p).re : ℂ)⁻¹))) :
    ∃ F : Corner p hp →⋆ₐ[ℂ] (product (fun n => X.amp (d n) (hd n)) U).Alg,
      ∀ a, (product (fun n => X.amp (d n) (hd n)) U).tr (F a) =
        X.tr (a : X.Alg) / X.tr p := by
  let Y := fun n => X.amp (d n) (hd n)
  have hne : X.tr p ≠ 0 := fun h => ht.ne' (by rw [h,Complex.zero_re])
  have he : ((X.tr p).re : ℂ) = X.tr p := Complex.ext rfl (X.tr.map_nonneg hp.nonneg).2
  choose g hg using fun n => embed_copies X p hp hf (n+1) _ (hd n) (hb n)
  obtain ⟨G,hG⟩ := sections X p hp Y g
  let f := (mk Y U).toNonUnitalStarAlgHom.comp G
  have htr (a : Corner p hp) : (product Y U).tr (f a) = X.tr (a : X.Alg) / X.tr p := by
    have h := (hr.mono_left hU).mul_const (X.tr (a : X.Alg))
    rw [he,← div_eq_inv_mul] at h
    apply tendsto_nhds_unique (trace_tendsto Y U (G a))
    exact h.congr (fun n => by rw [hG]; exact (hg n a).symm)
  have h1 : (product Y U).tr (f 1) = 1 := by rw [htr,corner_coe_one,div_self hne]
  obtain ⟨F,hF⟩ := unitalize _ f h1 (faithful Y U)
  exact ⟨F,fun a => (congrArg _ (hF a)).trans (htr a)⟩

theorem transport {Y : Space} (f : X.Alg →⋆ₐ[ℂ] Y.Alg) :
    ∃ F : Corner p hp →⋆ₐ[ℂ] Corner (f p) (hp.map f), ∀ a, (F a : Y.Alg) = f (a : X.Alg) := by
  have hm (a : Corner p hp) : f (a : X.Alg) ∈ starSubalgebra (f p) (hp.map f) := by
    apply (Subsemigroup.mem_corner_iff (hp.map f).isIdempotentElem).mpr
    rw [← map_mul,← map_mul,corner_left p hp,corner_right p hp]
    exact ⟨rfl,rfl⟩
  refine ⟨{ toFun := fun a => ⟨f a,hm a⟩
            map_one' := Subtype.ext rfl
            map_zero' := Subtype.ext (map_zero f)
            map_add' := fun a b => Subtype.ext (map_add f (a : X.Alg) (b : X.Alg))
            map_mul' := fun a b => Subtype.ext (map_mul f (a : X.Alg) (b : X.Alg))
            map_star' := fun a => Subtype.ext (map_star f (a : X.Alg))
            commutes' := fun c => Subtype.ext (by
              rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
              exact map_smul f c p) },fun _ => rfl⟩

end Corners

universe u

private theorem corner_injective {Y Z : Space.{u}} (faith : ∀ a, Y.tr (star a*a) = 0 → a = 0)
    (p : Y.Alg) (hp : IsStarProjection p) (hn : Y.tr p ≠ 0) (F : Corner p hp →⋆ₐ[ℂ] Z.Alg)
    (he : ∀ a, Z.tr (F a) = Y.tr (a : Y.Alg) / Y.tr p) : Function.Injective F := by
  intro a b hab
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply faith
  have hz := he (star (a-b)*(a-b))
  rw [map_mul F,map_sub,hab,sub_self,mul_zero,map_zero,corner_coe_mul,corner_coe_star] at hz
  exact (div_eq_zero_iff.mp hz.symm).resolve_right hn

/-- Every nonzero corner of a faithful model in the restricted class
embeds unitally with its normalized trace into another restricted model. -/
theorem InClass.corner {X Y : Space.{u}} (h : InClass X Y) (hf : IsFactor X.M)
    (faith : ∀ a, Y.tr (star a * a) = 0 → a = 0) (p : Y.Alg)
    (hp : IsStarProjection p) (hne : p ≠ 0) :
    ∃ Z : Space.{u}, InClass X Z ∧
      ∃ F : Corner p hp →⋆ₐ[ℂ] Z.Alg, Function.Injective F ∧
        ∀ a, Z.tr (F a) = Y.tr (a : Y.Alg) / Y.tr p := by
  have hn : Y.tr p ≠ 0 := fun h0 => hne (faith p (by
    rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq,h0]))
  have ht : 0 < (Y.tr p).re := lt_of_le_of_ne (Y.tr.map_nonneg hp.nonneg).1 (fun e =>
    hn (Complex.ext e.symm (Y.tr.map_nonneg hp.nonneg).2.symm))
  obtain ⟨T,hT,tf,_,_,f,tr⟩ := h.factor_extension hf
  obtain ⟨L,hL⟩ := Corners.transport Y p hp f
  let U := hyperfilter ℕ
  have hu : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let t := (T.tr (f p)).re
  have ht' : 0 < t := by unfold t; rw [tr]; exact ht
  obtain ⟨G,hG⟩ := Corners.into_product T (f p) (hp.map f) tf ht' U hu
    (Corners.size t) (Corners.size_pos t) (Corners.size_lt t) (Corners.ratio t ht')
  let Z := product (fun n => T.amp (Corners.size t n) (Corners.size_pos t n)) U
  let F := G.comp L
  have he (a : Corner p hp) : Z.tr (F a) = Y.tr (a : Y.Alg) / Y.tr p := by
    exact (hG (L a)).trans (by rw [hL,tr,tr])
  refine ⟨Z,InClass.ultraproduct (fun i => hT.amp _ (Corners.size_pos t i)) U hu,F,?_,he⟩
  exact corner_injective faith p hp hn F he

/-- Explicit target ultraproduct for a normalized corner. -/
theorem InClass.corner_embedding {X Y : Space.{u}} (h : InClass X Y) (hf : IsFactor X.M)
    (faith : ∀ a, Y.tr (star a * a) = 0 → a = 0) (p : Y.Alg)
    (hp : IsStarProjection p) (hne : p ≠ 0) :
    ∃ (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∃ F : Corner p hp →⋆ₐ[ℂ] (product (fun n => X.amp (k n) (hk n)) U).Alg,
        Function.Injective F ∧ ∀ a, (product (fun n => X.amp (k n) (hk n)) U).tr (F a) =
          Y.tr (a : Y.Alg) / Y.tr p := by
  obtain ⟨Z,⟨k,hk,U,hU,g,hg⟩,f,_,htr⟩ := h.corner hf faith p hp hne
  let F := g.comp f
  have he (a : Corner p hp) : (product (fun n => X.amp (k n) (hk n)) U).tr (F a) =
      Y.tr (a : Y.Alg) / Y.tr p := (hg _).trans (htr a)
  refine ⟨k,hk,U,hU,F,?_,he⟩
  have hn : Y.tr p ≠ 0 := fun h0 => hne (faith p (by
    rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq,h0]))
  exact corner_injective faith p hp hn F he

end SynchronousBinary.Tsirelson.Restricted
