import SynchronousBinary.Tsirelson.HornRankDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! An increasing sequence of spaces whose dimensions grow at most
linearly can be enlarged to a flag with exact dimensions by descending
induction. The codimension of an inverse image is bounded by the
corresponding codimension on the enlarged space. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Matrix
open scoped ComplexOrder

namespace FlagRank
open Module
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

lemma between {U V : Submodule ℂ X} (h : U ≤ V) {r : ℕ} (hu : finrank ℂ U ≤ r)
    (hv : r ≤ finrank ℂ V) :
    ∃ L : Submodule ℂ X, U ≤ L ∧ L ≤ V ∧ finrank ℂ L = r := by
  induction r, hu using Nat.le_induction with
  | base => exact ⟨U,le_rfl,h,rfl⟩
  | succ r _ ih =>
    obtain ⟨L,h₁,h₂,hd⟩ := ih (by omega)
    have hne : ¬ V ≤ L := fun he => by have := Submodule.finrank_mono he; omega
    obtain ⟨v,hv,hn⟩ := Set.not_subset.mp hne
    refine ⟨L ⊔ Submodule.span ℂ {v},h₁.trans le_sup_left,sup_le h₂ ?_,?_⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    · rw [Submodule.finrank_sup_span_singleton hn,hd]

lemma extend {D k : ℕ} (hd : finrank ℂ X = D*k) (S : ℕ → Submodule ℂ X)
    (hm : Monotone S) (hs : ∀ i, i ≤ D → finrank ℂ (S i) ≤ i*k) :
    ∃ V : ℕ → Submodule ℂ X, Monotone V ∧
      ∀ i, i ≤ D → S i ≤ V i ∧ finrank ℂ (V i) = i*k := by
  suffices h : ∀ t, t ≤ D → ∃ V : ℕ → Submodule ℂ X, Monotone V ∧
      ∀ i, t ≤ i → i ≤ D → S i ≤ V i ∧ finrank ℂ (V i) = i*k by
    obtain ⟨V,hv,h⟩ := h 0 (Nat.zero_le _)
    exact ⟨V,hv,fun i => h i (Nat.zero_le _)⟩
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self =>
    refine ⟨fun _ => ⊤, monotone_const,?_⟩
    intro i hi hi'
    have : i=D := by omega
    subst i
    exact ⟨le_top,by rw [finrank_top,hd]⟩
  | of_succ i hi ih =>
    obtain ⟨V,hv,hV⟩ := ih
    obtain ⟨h₁,h₂⟩ := hV (i+1) le_rfl hi
    obtain ⟨L,hl,hL,hr⟩ := between ((hm (Nat.le_succ i)).trans h₁)
      (hs i (by omega)) (by rw [h₂]; exact Nat.mul_le_mul_right _ (Nat.le_succ i))
    refine ⟨fun a => if a ≤ i then L else V a,?_,?_⟩
    · intro a b hab
      dsimp
      split_ifs with ha hb hb
      · exact le_rfl
      · exact hL.trans (hv (by omega))
      · omega
      · exact hv hab
    · intro a ha hb
      dsimp
      by_cases he : a ≤ i
      · simp only [if_pos he]
        have : a=i := by omega
        subst a
        exact ⟨hl,(congrArg (fun p : Submodule ℂ X => finrank ℂ p)
          (show (if i ≤ i then L else V i) = L from if_pos le_rfl)).trans hr⟩
      · simp only [if_neg he]
        obtain ⟨h₁,h₂⟩ := hV a (by omega) hb
        exact ⟨h₁,(congrArg (fun p : Submodule ℂ X => finrank ℂ p)
          (show (if a ≤ i then L else V a) = V a from if_neg he)).trans h₂⟩

omit [FiniteDimensional ℂ Y] in
lemma restrict_dim (f : X →ₗ[ℂ] Y) (S : Submodule ℂ X) :
    finrank ℂ (S.map f) + finrank ℂ ↥(S ⊓ LinearMap.ker f) = finrank ℂ S := by
  have he := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at he
  rw [← Submodule.map_comap_subtype,Submodule.finrank_map_subtype_eq]
  exact he

theorem preimage_dim (f : X →ₗ[ℂ] Y) (S : Submodule ℂ X) (V W : Submodule ℂ Y)
    (hle : S.map f ≤ V) (hd : finrank ℂ S = finrank ℂ V) :
    finrank ℂ ↥(V ⊓ W) ≤ finrank ℂ ↥(S ⊓ W.comap f) := by
  have h₁ := restrict_dim (W.mkQ.comp f) S
  rw [Submodule.map_comp,LinearMap.ker_comp,Submodule.ker_mkQ] at h₁
  have h₂ := restrict_dim W.mkQ V
  rw [Submodule.ker_mkQ] at h₂
  have h₃ := Submodule.finrank_mono (Submodule.map_mono (f := W.mkQ) hle)
  omega

end FlagRank

end SynchronousBinary.Tsirelson.Weighted.Horn
