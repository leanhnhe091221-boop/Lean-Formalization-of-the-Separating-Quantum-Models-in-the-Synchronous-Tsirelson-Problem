import SynchronousBinary.Tsirelson.AppendixAOpen

/-! Any locally analytic tracking of the simple roots, including the
labeling by physical positions at a diagonal field, has the same generic
algebraic independence and separation properties. -/
noncomputable section
set_option maxHeartbeats 700000
namespace SynchronousBinary.Tsirelson.AppendixA
open Polynomial Filter Topology Word
variable {n : ℕ} {x : GapVector} {e : Rigid.Site n → ℝ}

def RootList (n : ℕ) (x : GapVector) (e : Rigid.Site n → ℝ) : Prop :=
  ∀ i, (fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) (pad8 x)).charpoly.eval (e i) = 0

theorem Matches.relabel {q : Rigid.Weights n} (h : Matches q (pad8 x))
    (he : RootList n x e) (hi : Function.Injective e) :
    ∃ π : Equiv.Perm (Rigid.Site n), e = eigen q x ∘ π := by
  have hex (i) : ∃ j, e i = eigen q x j := by
    have he' := he i
    rw [h.charpoly_eigen] at he'
    simpa [eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero] using he'
  choose g hg using hex
  have hgi : Function.Injective g := by
    intro i j hij
    apply hi
    rw [hg i,hg j,hij]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi),funext hg⟩

theorem separated_relabel {ι : Type} {u : ι → ℝ} (h : Separated u) (π : Equiv.Perm ι) :
    Separated (u ∘ π) := by
  refine ⟨h.1.comp π.injective,?_⟩
  intro i j k l hij hkl e
  obtain ⟨a,b⟩ := h.2 _ _ _ _ (π.injective.ne hij) (π.injective.ne hkl) e
  exact ⟨π.injective a,π.injective b⟩

theorem eventual_labeled_independence :
    ∀ᶠ n : ℕ in atTop, ∀ x : GapVector, AlgebraicIndependent ℚ x → AdmissibleAt n x →
      ∀ e : Rigid.Site n → ℝ, RootList n x e → Function.Injective e →
        Separated e ∧ ∀ f : Option (Fin 8) → Rigid.Site n, Function.Injective f →
          AlgebraicIndependent ℚ (fun j => e (f (some j)) - e (f none)) := by
  filter_upwards [eventual_every_gap] with n hn
  rintro x hx ⟨q,hq,_⟩ e he hi
  obtain ⟨π,rfl⟩ := hq.relabel he hi
  exact ⟨separated_relabel (separated_of_full (hq.eigen_full hx)) π,
    fun f hf => hn x hx q hq (π ∘ f) (π.injective.comp hf)⟩

theorem injective_near {ι : Type} [Finite ι] {r : GapVector → ι → ℝ}
    (hc : ContinuousAt r x) (h : Function.Injective (r x)) :
    ∀ᶠ y in 𝓝 x, Function.Injective (r y) := by
  have hr (i) := (continuous_apply i).continuousAt.comp hc
  unfold Function.Injective
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  · filter_upwards [((hr i).sub (hr j)).eventually_ne
      (sub_ne_zero.mpr (mt (@h i j) hij))] with y hy he
    exact (hy (sub_eq_zero.mpr he)).elim

end SynchronousBinary.Tsirelson.AppendixA
