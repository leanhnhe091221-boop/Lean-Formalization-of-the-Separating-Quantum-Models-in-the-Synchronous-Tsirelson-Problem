import SynchronousBinary.Tsirelson.RigidOrbit
import SynchronousBinary.Tsirelson.RigidSpectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! Exact spectral support in Lemma 7.1 in an arbitrary nonzero unital
C⋆-algebra. The weighted case states the excluded resonance equations, and
the equal-weight case has no exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid

variable {X Y E F : Set ℝ} {n : ℕ}

lemma Pair.not_end {ι : Type*} (p : Pair ι) (i : ι) (hi : i ≠ p.endpt) :
    p.x i ∉ Ends p.u p.v := by
  obtain ⟨h₁,h₂⟩ := p.inside i hi
  have h : 0 < p.u+p.v := add_pos p.hu p.hv
  intro he
  rcases he with he | he | he | he
  · rw [he,abs_of_pos h] at h₂; exact lt_irrefl _ h₂
  · rw [he,abs_neg,abs_of_pos h] at h₂; exact lt_irrefl _ h₂
  · rw [he] at h₁; exact lt_irrefl _ h₁
  · rw [he,abs_neg] at h₁; exact lt_irrefl _ h₁

lemma Pair.propagate {ι : Type*} (p : Pair ι) (hE : E ⊆ Ends p.u p.v)
    (hr : Reflects X E) (i : ι) : p.x i ∈ X ↔ p.x (p.flip i) ∈ X := by
  have hstep (j : ι) (hj : p.x j ∈ X) : p.x (p.flip j) ∈ X := by
    by_cases e : j = p.endpt
    · rwa [(p.fixed j).mpr e]
    rw [p.reflect j e]
    exact (hr _ hj).resolve_left fun he => p.not_end j e (hE he)
  exact ⟨hstep i,fun hi => by simpa only [p.inv i] using hstep _ hi⟩

lemma Orbit.full_chain (p : Weights n) (h : Orbit X Y E F p.b)
    (hE : E ⊆ Ends p.u p.v) (hF : F ⊆ Ends p.w p.z)
    (hne : X.Nonempty) (hsub : ∀ x ∈ X, ∃ i, x = p.x i) :
    X = Set.range p.x := by
  have hconst : ∀ i, p.x i ∈ X ↔ p.x 0 ∈ X := by
    intro i
    induction i using Fin.induction with
    | zero => exact Iff.rfl
    | succ i ih =>
      refine Iff.trans ?_ ih
      by_cases he : i.val % 2 = 0
      · have hs : p.second.flip i.castSucc = i.succ := by
          change rightFlip _ = _
          apply Fin.ext
          simp only [rightFlip,Fin.val_castSucc,Fin.val_succ]
          split <;> omega
        have hm := p.second.propagate hF h.reflectY i.castSucc
        rw [hs] at hm
        rw [h.paired,h.paired (p.x i.castSucc)]
        exact hm.symm
      · have hs : p.first.flip i.castSucc = i.succ := by
          change leftFlip _ = _
          apply Fin.ext
          simp [leftFlip,he]
        have hm := p.first.propagate hE h.reflectX i.castSucc
        rw [hs] at hm
        exact hm.symm
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,rfl⟩ := hsub x hx
  have h₀ := (hconst i).mp hx
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨j,hj⟩ := hsub y hy
    exact ⟨j,hj.symm⟩
  · rintro _ ⟨j,rfl⟩
    exact (hconst j).mpr h₀

section CStar
variable {A : Type*} [CStarAlgebra A]

lemma spectral_orbit {D G : A} {b : ℝ} (hb : 0 < b)
    (he : D + G = b • (1 : A))
    (hr : Reflects (spectrum ℝ D) E) (hs : Reflects (spectrum ℝ G) F) :
    Orbit (spectrum ℝ D) (spectrum ℝ G) E F b := by
  have hu (a : A) : BoundedAbove (spectrum ℝ a) := by
    obtain ⟨r,h⟩ := (spectrum.isCompact (𝕜 := ℝ) a).bddAbove
    exact ⟨r,fun _ hx => h hx⟩
  refine ⟨hb,hu D,hu G,?_,hr,hs⟩
  intro x
  have h : (b-x) • (1 : A) - G = -(x • (1 : A) - D) := by
    rw [sub_smul,← he]
    abel
  simp only [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,h,IsUnit.neg_iff]

variable [Nontrivial A]

theorem weighted_spectrum (p : Weights n)
    (ha : NoSame (Ends p.u p.v) p.b) (hb : NoSame (Ends p.w p.z) p.b)
    (hc : Mixed (Ends p.u p.v) (Ends p.w p.z) (p.u+p.v) p.b n)
    {S T U V : A} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hS : S*S = 1) (hT : T*T = 1) (hU : U*U = 1) (hV : V*V = 1)
    (hrel : (p.u • S + p.v • T) + (p.w • U + p.z • V) = p.b • (1 : A)) :
    spectrum ℝ (p.u • S + p.v • T) = Set.range p.x := by
  have hr : Reflects (spectrum ℝ (p.u • S + p.v • T)) (Ends p.u p.v) :=
    fun _ hx => spectrum_reflect hs ht hS hT hx
  have hr' : Reflects (spectrum ℝ (p.w • U + p.z • V)) (Ends p.w p.z) :=
    fun _ hx => spectrum_reflect hu hv hU hV hx
  have h := spectral_orbit p.hb hrel hr hr'
  have hd : IsSelfAdjoint (p.u • S + p.v • T) := by
    simp only [IsSelfAdjoint,star_add,star_smul,star_trivial,hs.star_eq,ht.star_eq]
  exact h.full_chain p (Set.Subset.refl _) (Set.Subset.refl _)
    (ContinuousFunctionalCalculus.spectrum_nonempty _ hd) (fun _ hx => h.on_chain ha hb hc hx)

theorem equal_spectrum (n : ℕ) {S T U V : A}
    (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hS : S*S = 1) (hT : T*T = 1) (hU : U*U = 1) (hV : V*V = 1)
    (hrel : (S + T) + (U + V) = (4/size n) • (1 : A)) :
    spectrum ℝ (S+T) = Set.range (coord (n := n) 2 (4/size n)) := by
  have hr : Reflects (spectrum ℝ (S+T)) Outer := by
    intro x hx
    exact or_assoc.mpr (spectrum_reflect_equal hs ht hS hT hx)
  have hr' : Reflects (spectrum ℝ (U+V)) Outer := by
    intro x hx
    exact or_assoc.mpr (spectrum_reflect_equal hu hv hU hV hx)
  have h := spectral_orbit (div_pos (by norm_num) (size_pos n)) hrel hr hr'
  have hsub : Outer ⊆ Ends 1 1 := by
    intro x hx
    rcases hx with rfl | rfl
    · left; norm_num
    · right; left; norm_num
  have he : (caseII n).x = coord (n := n) 2 (4/size n) := by
    change coord (n := n) (1+1) _ = _
    norm_num
    rfl
  rw [← he]
  apply Orbit.full_chain (caseII n) h hsub hsub
    (ContinuousFunctionalCalculus.spectrum_nonempty _ (hs.add ht))
  rw [he]
  exact fun _ hx => h.on_equal_chain hx

end CStar
end SynchronousBinary.Tsirelson.Rigid
