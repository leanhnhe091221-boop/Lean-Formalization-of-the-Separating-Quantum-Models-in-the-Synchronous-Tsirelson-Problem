import SynchronousBinary.Six.Analysis.SixMaskRelaxation

/-! Exact *neighborhoods* of the encoded sites. Besides the four specified
readouts, every other active digit in the windows used for coefficient
relaxation is zero. The reflection at the complementary marker is reversed
only within its own label word. -/
noncomputable section
namespace SynchronousBinary.Six.Word.Layout
open Finset
variable {r S : Finset ℕ} {h J D : ℕ} (L : Layout r S h J D)
include L
lemma high_end_band {s k : ℕ} (hs : s∈S) (near : D≤k+18*h) : k∈allowed r S h J D s ↔ k=D+s := by
  have room := L.room; have big := L.large; have pos := L.pos; have ls := L.labels s hs
  have gap : k∉cover r S h J := by
    intro m; rcases mem_union.mp m with u|v
    · obtain ⟨t,ht,z⟩ := mem_biUnion.mp u; obtain ⟨a,ha,e⟩ := mem_slide.mp z; have e' := L.bounds ha; have tl := L.labels t ht; omega
    · obtain ⟨_,hi⟩ := mem_Icc.mp v; omega
  simp only [allowed,mem_union,mem_sdiff,gap,false_and,false_or,mem_insert,mem_singleton]; omega

lemma reflected_band {s k : ℕ} (hs : s∈S) (lo : D≤k+169*h) (hi : k+150*h≤D) :
    k∈allowed r S h J D s ↔ ∃ t∈S,k=D-160*h+t ∧ s≠t := by
  have room := L.room; have pos := L.pos; have big := L.large; have sl := L.labels s hs
  have iso {j : ℕ} (hj : j∈S) : k∈slide r j ↔ k=D-160*h+j := by
    constructor
    · rintro mem; obtain ⟨u,hu,e⟩ := mem_slide.mp mem
      have ul := (L.interior u hu).2.le; have jl := L.labels j hj
      have label := (L.mask_spec (D-u) (by omega)).mp ((L.symm u ul).mp hu); rcases label with p|p|p|p <;> omega
    · intro e; apply mem_slide.mpr; refine ⟨D-160*h,?_,by omega⟩
      apply (L.symm _ (by omega)).mpr; rw [show D-(D-160*h)=160*h by omega]; exact (L.mask_spec _ (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have cover_iff : k∈cover r S h J ↔ ∃ t∈S,k=D-160*h+t := by
    constructor
    · intro mem; rcases mem_union.mp mem with q|q
      · obtain ⟨t,ht,hk⟩ := mem_biUnion.mp q; exact ⟨t,ht,(iso ht).mp hk⟩
      · obtain ⟨_,v⟩ := mem_Icc.mp q; omega
    · rintro ⟨t,ht,e⟩; exact L.stay ht ((iso ht).mpr e)
  have ex : k≠40*h+J+1 ∧ k≠s ∧ k≠D+s := by omega
  simp only [allowed,mem_union,mem_sdiff,mem_insert,mem_singleton,ex.1,ex.2.1,ex.2.2,false_or,or_false,cover_iff,iso hs]
  constructor
  · rintro ⟨⟨t,ht,et⟩,ne⟩; exact ⟨t,ht,et,fun eq=>ne (eq ▸ et)⟩
  · rintro ⟨t,ht,e,ne⟩; exact ⟨⟨t,ht,e⟩,by omega⟩

end SynchronousBinary.Six.Word.Layout
