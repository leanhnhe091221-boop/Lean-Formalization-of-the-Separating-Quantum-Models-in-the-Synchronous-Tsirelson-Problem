import SynchronousBinary.Tsirelson.PermuteUnused
import SynchronousBinary.Tsirelson.PermuteRatioPermutation
import SynchronousBinary.Tsirelson.AppendixAChart
import SynchronousBinary.Tsirelson.AppendixALabels
import SynchronousBinary.Tsirelson.GapIndependentChange

/-! Applying the two degree obstructions on a labeled inverse chart. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Permute Word MvPolynomial
open scoped Classical
set_option maxHeartbeats 1250000

variable {n : ℕ} {x z : GapVector} {e : Rigid.Site n → ℝ}

theorem GoodRootData.full (h : GoodRootData n x e) (hx : AlgebraicIndependent ℚ x) :
    RealFull e := by
  obtain ⟨q,hq,_⟩ := h.1
  obtain ⟨π,hπ⟩ := hq.relabel h.2.2 h.2.1.1
  apply fieldK_realFull q x hq hx
  rw [hq.charpoly_eigen,hπ,← Equiv.prod_comp π (fun i =>
    Polynomial.X - Polynomial.C (eigen q x i))]
  rfl

theorem GoodRootData.scale (h : GoodRootData n x e) (hx : AlgebraicIndependent ℚ x) :
    ScaleStable e := by
  obtain ⟨q,hq,_⟩ := h.1
  obtain ⟨π,hπ⟩ := hq.relabel h.2.2 h.2.1.1
  rw [hπ]
  intro t ht
  obtain ⟨L,s,hs,σ,hσ⟩ := eigen_scale q x hq hx t ht
  exact ⟨L,s ∘ π,fun i => hs (π i),σ,fun i => hσ (π i)⟩

theorem sum_outside {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) (f : Option (Fin 8) → ι)
    (hf : Function.Injective f) :
    unusedSum r f = ∑ j : Unused f, (r j - r (f none)) := by
  let e : (Option (Fin 8) ⊕ Unused f) ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl (Unused f))).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range f))
  have he := Equiv.sum_comp e (fun i => r i - r (f none))
  rw [Fintype.sum_sum_type,Fintype.sum_option] at he
  change (r (f none) - r (f none) + ∑ i, (r (f (some i)) - r (f none))) +
    (∑ j : Unused f, (r j - r (f none))) = totalGap r (f none) at he
  rw [unusedSum,← he]
  ring

theorem squareValue_ne {ι : Type} {r m : ι → ℝ} {b : ι → ι → ℝ}
    {f : Option (Fin 8) → ι} {i : Fin 8} (h : RatioScale r m b)
    (hi : limitValue r m f i ≠ 0) : squareValue r m b f i ≠ 0 := by
  intro hz
  have hr : RatioRel r m b f i i 0 1 := by simp [RatioRel,hz]
  have hh := congrArg (fun p => Polynomial.coeff p 1) (h.ray_identity hr)
  apply hi
  simpa [eq_comm] using hh

end SynchronousBinary.Tsirelson.AppendixA
