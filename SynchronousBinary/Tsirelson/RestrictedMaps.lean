import SynchronousBinary.Tsirelson.EmbeddingNested

/-! Trace-preserving maps and their functoriality for restricted models. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

namespace Maps
variable {X Y Z : Space}

theorem refl (X : Space) : Maps X X := ⟨StarAlgHom.id ℂ X.Alg,fun _ => rfl⟩

theorem trans (f : Maps X Y) (g : Maps Y Z) : Maps X Z := by
  obtain ⟨φ,hφ⟩ := f
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨ψ.comp φ,fun a => (hψ _).trans (hφ a)⟩

theorem injective (h : Maps X Y) (hf : ∀ a, X.tr (star a*a) = 0 → a = 0) :
    ∃ f : X.Alg →⋆ₐ[ℂ] Y.Alg, Function.Injective f ∧ ∀ a, Y.tr (f a) = X.tr a := by
  obtain ⟨f,hf'⟩ := h
  refine ⟨f,?_,hf'⟩
  intro a b he
  apply sub_eq_zero.mp
  apply hf
  rw [← hf',map_mul f,map_sub,he,sub_self,mul_zero,map_zero]

theorem test (h : Maps X Y) {m : ℕ} (ht : Y.Test m) : X.Test m := by
  obtain ⟨φ,hφ⟩ := h
  exact ht.of_map φ hφ

theorem amp (h : Maps X Y) (k : ℕ) (hk : 0 < k) : Maps (X.amp k hk) (Y.amp k hk) := by
  obtain ⟨φ,hφ⟩ := h
  let E := X.matrixEquiv k hk
  let F := Y.matrixEquiv k hk
  refine ⟨F.toStarAlgHom.comp ((Amplify.onEntries φ).comp E.symm.toStarAlgHom),fun a => ?_⟩
  obtain ⟨b,rfl⟩ := E.surjective a
  change (Y.amp k hk).tr (F (Amplify.onEntries φ (E.symm (E b)))) = _
  rw [E.symm_apply_apply]
  simp only [F,E,Space.matrix_trace,Amplify.onEntries_apply,hφ]
  exact (X.matrix_trace k hk b).symm

theorem descend {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] X.Alg) (g : A →⋆ₐ[ℂ] Y.Alg) (hs : Function.Surjective f)
    (hf : ∀ a, Y.tr (star a*a) = 0 → a = 0) (ht : ∀ a, Y.tr (g a) = X.tr (f a)) :
    Maps X Y := by
  have hc {a b : A} (h : f a = f b) : g a = g b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hf
    rw [← map_star,← map_mul,ht,map_mul f,map_sub,h,sub_self,mul_zero,map_zero]
  choose lift hl using hs
  let φ : X.Alg →⋆ₐ[ℂ] Y.Alg :=
    { toFun := fun x => g (lift x)
      map_zero' := by rw [← map_zero g]; apply hc; rw [hl,map_zero]
      map_one' := by rw [← map_one g]; apply hc; rw [hl,map_one]
      map_mul' := by intro a b; rw [← map_mul]; apply hc; rw [hl,map_mul,hl,hl]
      map_add' := by intro a b; rw [← map_add]; apply hc; rw [hl,map_add,hl,hl]
      map_star' := by intro a; rw [← map_star]; apply hc; rw [hl,map_star,hl]
      commutes' := by intro z; rw [← g.commutes]; apply hc; rw [hl]; exact (f.commutes z).symm }
  exact ⟨φ,fun a => (ht _).trans (congrArg X.tr (hl a))⟩

end Maps

theorem maps_product {X Y : ℕ → Space} (h : ∀ n, Maps (X n) (Y n))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : Maps (product X U) (product Y U) := by
  unfold Maps at h
  choose f hf using h
  let F : Sections X →⋆ₐ[ℂ] Sections Y :=
    { toFun := fun a => bounded Y (fun n => f n (a n)) ‖a‖
        (fun n => (NonUnitalStarAlgHom.norm_apply_le (f n) _).trans (bound _ a n))
      map_zero' := ext Y _ _ (fun n => map_zero (f n))
      map_one' := ext Y _ _ (fun n => map_one (f n))
      map_add' := fun a b => ext Y _ _ (fun n => map_add (f n) (a n) (b n))
      map_mul' := fun a b => ext Y _ _ (fun n => map_mul (f n) (a n) (b n))
      map_star' := fun a => ext Y _ _ (fun n => map_star (f n) (a n))
      commutes' := fun z => ext Y _ _ (fun n => (f n).commutes z) }
  apply Maps.descend (mk X U) ((mk Y U).comp F) (surjective X U hU) (faithful Y U)
  intro a
  exact tendsto_nhds_unique (trace_tendsto Y U (F a))
    ((trace_tendsto X U a).congr (fun n => (hf n (a n)).symm))

end SynchronousBinary.Tsirelson.Restricted
