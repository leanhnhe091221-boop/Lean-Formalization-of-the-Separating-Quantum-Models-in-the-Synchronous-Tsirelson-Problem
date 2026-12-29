import SynchronousBinary.Tsirelson.ThresholdCone
import SynchronousBinary.Tsirelson.ThresholdSites

/-! Difference quotients on physical data modulo row and column terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter Positions
open scoped ComplexOrder

open scoped Topology
namespace Physical

def Good (R : Table) : Prop := CoreTransfer (C R) (t R)

theorem Good.of_positions {R : Table} (h : PositionTransfer (C R) (t R)) : Good R :=
  release _ _ (filler R) h

lemma Good.gauge {R S : Table} (h : Good R) (r c : Fin 8 → ℝ)
    (he : ∀ i j, i ≠ j → R i j = S i j + r i + c j) : Good S := by
  obtain ⟨hC, ht⟩ := Physical.gauge R S r c he
  intro n hn b ℓ X z
  obtain ⟨Y, hy, hu⟩ := h n hn b ℓ X z
  have e (i j : Fin 4) :
      (if i < j then C R i.castSucc j.castSucc else 0) =
      (if i < j then C S i.castSucc j.castSucc else 0) := by
    split
    · exact hC _ _ (Fin.castSucc_injective _ |>.ne (by omega))
    · rfl
  refine ⟨Y, hy, ?_⟩
  simpa only [core, e, ht] using hu

lemma Good.scaled {R : Table} (h : Good R) {a : ℝ} (ha : 0 < a) :
    Good (fun i j => a * R i j) := by
  unfold Good at *
  have hC : C (fun i j => a * R i j) = fun i j => a * C R i j := by
    funext i j; rw [C_expand, C_expand]; ring
  have ht : t (fun i j => a * R i j) = fun i => a * t R i := by
    funext i; rw [t_expand, t_expand]; ring
  rw [hC, ht]
  exact h.scaled ha

lemma Good.limit {α : Type*} {l : Filter α} [l.NeBot] {F : α → Table} {R : Table}
    (h : ∀ᶠ x in l, Good (F x)) (ht : ∀ i j, Tendsto (fun x => F x i j) l (𝓝 (R i j))) :
    Good R := by
  have hh : Tendsto F l (𝓝 R) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (ht i))
  have hc (i j) : Continuous (fun T : Table => C T i j) := by
    simp only [C_expand]
    fun_prop
  have hz (i) : Continuous (fun T : Table => t T i) := by
    simp only [t_expand]
    fun_prop
  exact CoreTransfer.limit (A := fun x => C (F x)) (s := fun x => t (F x))
    (fun i j => ((hc i j).tendsto R).comp hh) (fun i => ((hz i).tendsto R).comp hh) h

lemma Good.variation (F : ℝ → Table) (R : Table) (r c v w : Fin 8 → ℝ)
    (h₀ : ∀ i j, i ≠ j → F 0 i j = r i + c j)
    (hd : ∀ i j, i ≠ j → HasDerivAt (fun z => F z i j) (R i j + v i + w j) 0)
    (ht : ∀ᶠ z in 𝓝[>] (0:ℝ), PositionTransfer (C (F z)) (t (F z))) :
    Good R := by
  let A (z : ℝ) : Table := fun i j => if i = j then 0 else z⁻¹ * (F z i j - F 0 i j)
  let T : Table := fun i j => if i = j then 0 else R i j + v i + w j
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), Good (A z) := by
    filter_upwards [ht, self_mem_nhdsWithin] with z he hz
    change 0 < z at hz
    apply ((Good.of_positions he).scaled (inv_pos.mpr hz)).gauge (fun i => z⁻¹ * r i)
      (fun i => z⁻¹ * c i)
    intro i j hij
    rw [show A z i j = _ from if_neg hij, h₀ i j hij]
    ring
  have good : Good T := by
    refine Good.limit hh ?_
    intro i j
    by_cases hij : i = j
    · simp only [A, T, if_pos hij]
      exact tendsto_const_nhds
    · simpa only [T, A, if_neg hij, zero_add, smul_eq_mul] using
        (hd i j hij).tendsto_slope_zero_right
  exact good.gauge v w fun i j hij => if_neg hij

def first (a b : ℝ) (j : Fin 8 → ℕ) (i : Fin 8) := 1 / Word.site a b (j i)
def second (a b : ℝ) (j : Fin 8 → ℕ) (i : Fin 8) := 1 / (b - Word.site a b (j i))

def variation (b h g u v z : ℝ) (p q : Fin 8 → ℝ) : Table := fun i j =>
  u * (-h * p i * p j) + v * (-g * q i * q j) +
    z * (-(2*h*g/b) * (p i+q i) * (p j+q j))

/-- What is used from the earlier physical construction for one fixed geometry.
Only off-diagonal response derivatives are needed. -/
def Directions (a b h g : ℝ) (j : Fin 8 → ℕ) : Prop :=
  ∀ u v z : ℝ, ∃ (F : ℝ → Table) (r c s w : Fin 8 → ℝ),
    (∀ i k, i ≠ k → F 0 i k = r i + c k) ∧
    (∀ i k, i ≠ k → HasDerivAt (fun t => F t i k)
      (variation b h g u v z (first a b j) (second a b j) i k + s i + w k) 0) ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), PositionTransfer (C (F ε)) (t (F ε))

lemma Directions.all_forms {a b h g : ℝ} {j : Fin 8 → ℕ}
    (hd : Directions a b h g j) (hb : b ≠ 0) (hh : h ≠ 0) (hg : g ≠ 0)
    (A B D : ℝ) : Good (kernel A B D (first a b j) (second a b j)) := by
  obtain ⟨u, v, z, he⟩ := Word.all_bilinear_forms b h g A B D hb hh hg
  obtain ⟨F, r, c, s, w, h₀, h₁, h₂⟩ := hd u v z
  refine Good.variation F _ r c s w h₀ ?_ h₂
  intro i k hik
  simpa only [variation, he, kernel, W] using h₁ i k hik

end Physical
end SynchronousBinary.Tsirelson.Threshold
