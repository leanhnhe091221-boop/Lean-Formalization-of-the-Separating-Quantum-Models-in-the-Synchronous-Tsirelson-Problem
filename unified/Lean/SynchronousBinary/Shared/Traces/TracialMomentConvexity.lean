import SynchronousBinary.Shared.Traces.TracialMomentRealization
import Mathlib.Analysis.Convex.Basic

/-! Convexity of the complete tracial moment set, retaining actual GNS realizations. -/
noncomputable section
namespace SynchronousBinary.TracialWords
variable {ι : Type*}

lemma pairing_mix (f g : List ι → ℂ) (a b : ℂ) (p q : WordPolynomial ι) :
    pairing (fun w => a*f w+b*g w) p q=a*pairing f p q+b*pairing g p q := by
  simp only [pairing,Finsupp.sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem wordState_convex : Convex ℝ {f : List ι → ℂ | IsTracialWordState f} := by
  intro f hf g hg a b ha hb hab
  change IsTracialWordState (fun w => (a:ℂ)*f w+(b:ℂ)*g w)
  constructor
  · simp [hf.normalized,hg.normalized,←Complex.ofReal_add,hab]
  · intro w
    simp [hf.reverse,hg.reverse,star_add,star_mul,mul_comm]
  · intro u v
    rw [hf.cyclic u v,hg.cyclic u v]
  · intro u v i
    rw [hf.projection u v i,hg.projection u v i]
  · intro p
    rw [pairing_mix,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg ha (hf.positive p)) (mul_nonneg hb (hg.positive p))
  · intro w
    calc
      _ ≤ ‖(a:ℂ)*f w‖+‖(b:ℂ)*g w‖ := norm_add_le _ _
      _ = a*‖f w‖+b*‖g w‖ := by simp [Complex.norm_real,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hf.bounded w) ha)
        (mul_le_mul_of_nonneg_left (hg.bounded w) hb)
      _ = 1 := by simpa using hab

theorem tracialMomentSet_convex : Convex ℝ (tracialMomentSet ι) := by
  rintro x ⟨f,hf,rfl⟩ y ⟨g,hg,rfl⟩ a b ha hb hab
  refine ⟨a • f+b • g,wordState_convex hf hg ha hb hab,?_⟩
  ext i j
  simp [wordMoments,Complex.real_smul]

theorem faithful_tracial_moments_convex :
    Convex ℝ {m : Moments ι | ∃ (f : List ι → ℂ) (r : FaithfulTracialRealization f),
      (fun i j => (r.trace (r.projections i*r.projections j)).re)=m} := by
  convert tracialMomentSet_convex (ι := ι) using 1
  ext m
  exact (mem_tracialMomentSet_iff m).symm

end SynchronousBinary.TracialWords
