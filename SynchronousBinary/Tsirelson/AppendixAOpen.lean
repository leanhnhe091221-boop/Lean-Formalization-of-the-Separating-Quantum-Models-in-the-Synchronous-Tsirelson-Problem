import SynchronousBinary.Tsirelson.AppendixABranch
import SynchronousBinary.Tsirelson.PermutePhysical
import SynchronousBinary.Tsirelson.RigidExceptions
import SynchronousBinary.Tsirelson.ArithmeticChart

/-! Open conditions in the spectral chart. The finite list of rigid
resonances, simplicity, the least-root order, and separation of the
ordered nonzero differences persist in a whole neighborhood. -/
noncomputable section
set_option maxHeartbeats 800000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology Word
variable {n : ℕ} {x : GapVector}

def AdmissibleAt (n : ℕ) (x : GapVector) : Prop :=
  ∃ q : Rigid.Weights n, Matches q (pad8 x) ∧ Rigid.Admissible q

theorem avoids_at_independent (n : ℕ) (h : AlgebraicIndependent ℚ x) :
    ∀ᶠ y in 𝓝 x, Rigid.Avoids n (weightsOf y) := by
  unfold Rigid.Avoids
  apply (Filter.eventually_all_finset _).mpr
  rintro ⟨m,r,s,u,v⟩ hm
  have he : Rigid.affine n (m,r,s,u,v) (weightsOf x) ≠ 0 := by
    intro hz
    have hp := Rigid.proper_exception hm
    obtain ⟨_,hs,hu,hv⟩ := Rigid.generic_relation (weights_independent h) n m r s u v
      ((Rigid.affine_zero _ _ _ _ _ _ _).mp hz)
    exact hp.elim (fun h => h (sub_eq_zero.mpr hs))
      (fun h => h.elim (fun h => h (sub_eq_zero.mpr hu)) (fun h => h (sub_eq_zero.mpr hv)))
  have hc : Continuous fun y => Rigid.affine n (m,r,s,u,v) (weightsOf y) := by
    simp only [Rigid.affine,weightsOf,Function.comp_apply]
    fun_prop
  exact hc.continuousAt.eventually_ne he

theorem admissible_near (n : ℕ) {x₀ : GapVector} (h₀ : weightsOf x₀ = 1) :
    ∀ᶠ x in 𝓝 x₀, AlgebraicIndependent ℚ x → ∀ᶠ y in 𝓝 x, AdmissibleAt n y := by
  have ht : Tendsto weightsOf (𝓝 x₀) (𝓝 1) := by
    rw [← h₀]
    exact (continuous_pi fun i => continuous_apply (weightIndex i)).continuousAt
  filter_upwards [(ht.eventually (Rigid.caseI_parameters n)).eventually_nhds] with x hx hi
  filter_upwards [hx,avoids_at_independent n hi] with y hy ha
  obtain ⟨q,hu,hv,hw,hz,_,hs,had⟩ := hy ha
  have hd : q.w ≠ q.z := by
    have he := had.2.2.2
    rw [hs,neg_one_mul,←sub_eq_add_neg] at he
    exact sub_ne_zero.mp he
  exact ⟨q,⟨hu,hv,hw,hz,hs,hd,rfl,rfl⟩,had⟩

def Separated {ι : Type} (r : ι → ℝ) : Prop :=
  Function.Injective r ∧ ∀ i j k l, i ≠ j → k ≠ l →
    r i - r j = r k - r l → i = k ∧ j = l

theorem separated_of_full {ι : Type} {e : ι → ℝ} (h : Permute.RealFull e) :
    Separated e :=
  ⟨h.injective,fun _ _ _ _ hij hkl => h.difference_injective hij hkl⟩

theorem separated_near {ι : Type} [Finite ι] {r : GapVector → ι → ℝ}
    (hc : ContinuousAt r x) (h : Separated (r x)) :
    ∀ᶠ y in 𝓝 x, Separated (r y) := by
  have hr (i) := (continuous_apply i).continuousAt.comp hc
  apply Eventually.and
  · unfold Function.Injective
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · filter_upwards [((hr i).sub (hr j)).eventually_ne
        (sub_ne_zero.mpr (mt (@h.1 i j) hij))] with y hy he
      exact (hy (sub_eq_zero.mpr he)).elim
  · apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases h₁ : i = j
    · exact Eventually.of_forall fun _ hn => (hn h₁).elim
    by_cases h₂ : k = l
    · exact Eventually.of_forall fun _ _ hn => (hn h₂).elim
    by_cases h₃ : i = k ∧ j = l
    · exact Eventually.of_forall fun _ _ _ _ => h₃
    have he := ((hr i).sub (hr j)).sub ((hr k).sub (hr l))
    filter_upwards [he.eventually_ne (sub_ne_zero.mpr (mt (h.2 i j k l h₁ h₂) h₃))]
      with y hy _ _ he
    exact (hy (sub_eq_zero.mpr he)).elim

def StrictLeast {ι : Type} (r : ι → ℝ) (o : ι) : Prop :=
  ∀ j, j ≠ o → r o < r j

theorem least_near {ι : Type} [Finite ι] {r : GapVector → ι → ℝ}
    {o : ι} (hc : ContinuousAt r x) (h : StrictLeast (r x) o) :
    ∀ᶠ y in 𝓝 x, StrictLeast (r y) o := by
  have hr (i) := (continuous_apply i).continuousAt.comp hc
  apply eventually_all.mpr
  intro i
  by_cases he : i = o
  · exact Eventually.of_forall fun _ hn => (hn he).elim
  · filter_upwards [(hr o).eventually_lt (hr i) (h i he)] with y hy _ using hy

def GoodRootData (n : ℕ) (x : GapVector) (e : Rigid.Site n → ℝ) : Prop :=
  AdmissibleAt n x ∧ Separated e ∧ ∀ i,
    (fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) (pad8 x)).charpoly.eval (e i) = 0

def selected {ι : Type} (r : GapVector → ι → ℝ) (f : Option (Fin 8) → ι)
    (y : GapVector) : GapVector := fun j => r y (f (some j)) - r y (f none)

theorem eventual_physical_branch :
    ∀ᶠ n : ℕ in atTop, ∀ x₀ : GapVector, weightsOf x₀ = 1 →
      ∀ᶠ x in 𝓝 x₀, AlgebraicIndependent ℚ x → ∃ (q : Rigid.Weights n)
        (r : GapVector → Rigid.Site n → ℝ), Matches q (pad8 x) ∧ Rigid.Admissible q ∧
        r x = eigen q x ∧ AnalyticAt ℝ r x ∧ (∀ᶠ y in 𝓝 x, GoodRootData n y (r y)) ∧
        ∀ f : Option (Fin 8) → Rigid.Site n, Function.Injective f →
          AlgebraicIndependent ℚ (selected r f x) := by
  filter_upwards [eventual_every_gap] with n hn
  intro x₀ h₀
  filter_upwards [admissible_near n h₀] with x hx hi
  obtain ⟨q,hq,ha⟩ := (hx hi).self_of_nhds
  have hs := separated_of_full (hq.eigen_full hi)
  obtain ⟨r,he,hr,hp⟩ := hq.analytic_branches hi hs.1
  refine ⟨q,r,hq,ha,he,hr,?_,?_⟩
  · exact (hx hi).and ((separated_near hr.continuousAt (he.symm ▸ hs)).and hp)
  · intro f hf
    unfold selected
    rw [he]
    exact hn x hi q hq f hf

end SynchronousBinary.Tsirelson.AppendixA
