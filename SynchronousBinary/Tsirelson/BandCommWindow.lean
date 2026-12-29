import SynchronousBinary.Tsirelson.DistancesSkewWindow

/-! Varying majorants for the commutator terms of (15.2). For a pair of
separating windows only the left factor needs to be tight. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.CommWindow
open Filter Topology
set_option maxHeartbeats 1000000

abbrev Seq := ℤ → ℝ
abbrev Pair := ℤ × ℤ
abbrev Tile := ℤ → ℤ → ℝ
def UnitMass (u : Seq) := HasSum (fun i => u i ^ 2) 1

def mass (u : Seq) (i : ℤ) := u (i-1)^2 + u i^2 + u (i+1)^2
def env (u : Seq) (p : Pair) := 16 * (mass u p.1 * mass u p.2)

theorem mass_nonneg (u : Seq) (i : ℤ) : 0 ≤ mass u i := by unfold mass; positivity

theorem mass_ge (u : Seq) (i j : ℤ) (h : j = i-1 ∨ j = i ∨ j = i+1) :
    u j ^ 2 ≤ mass u i := by
  unfold mass
  rcases h with h|h|h <;> rw [h] <;>
    linarith [sq_nonneg (u (i-1)),sq_nonneg (u i),sq_nonneg (u (i+1))]

theorem env_nonneg (u : Seq) (p : Pair) : 0 ≤ env u p :=
  mul_nonneg (by norm_num) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))

theorem env_swap (u : Seq) (i j : ℤ) : env u (i,j) = env u (j,i) := by
  simp [env,mul_comm]

theorem UnitMass.env_sum {u : Seq} (hu : UnitMass u) : HasSum (env u) 144 := by
  have h₁ : HasSum (fun i => u (i-1)^2) 1 :=
    (Equiv.subRight (1:ℤ)).hasSum_iff.mpr hu
  have h₂ : HasSum (fun i => u (i+1)^2) 1 :=
    (Equiv.addRight (1:ℤ)).hasSum_iff.mpr hu
  have hm : HasSum (mass u) 3 := by
    rw [show (3:ℝ) = 1+1+1 by norm_num]; exact (h₁.add hu).add h₂
  have he := hm.mul hm (hm.summable.mul_of_nonneg hm.summable
    (mass_nonneg _) (mass_nonneg _))
  rw [show (144:ℝ) = 16 * (3*3) by norm_num]; exact he.mul_left 16

theorem env_limit {x : ℕ → Seq} {u : Seq}
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (u i))) (p : Pair) :
    Tendsto (fun n => env (x n) p) atTop (𝓝 (env u p)) := by
  have hm (i : ℤ) : Tendsto (fun n => mass (x n) i) atTop (𝓝 (mass u i)) :=
    (((hx (i-1)).pow 2).add ((hx i).pow 2)).add ((hx (i+1)).pow 2)
  exact ((hm p.1).mul (hm p.2)).const_mul _

theorem shifted_vanish {d k l : ℕ → ℕ} {x : ∀ a, Fin (d a) → ℝ} {u : Seq}
    (hx : Localized x l u) (hkl : Apart k l) (i : ℤ) :
    Tendsto (fun a => shifted (x a) (k a) i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs,Function.comp_def,Real.sqrt_zero] using (hx.escape hkl i).sqrt

def Controlled (x : Seq) (A : Tile) := ∀ i j, (A i j)^2 ≤ env x (i,j)
def pairing (A B : Tile) (p : Pair) := A p.1 p.2 * B p.2 p.1

variable {x y : Seq} {A B : Tile}

theorem Controlled.young (ha : Controlled x A) (hb : Controlled y B) (p : Pair)
    {ε : ℝ} (hε : 0 < ε) :
    |pairing A B p| ≤ ε⁻¹*env x p + ε*env y p := by
  have hx := ha p.1 p.2
  have hy := hb p.2 p.1
  rw [env_swap] at hy
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy hε.le))
  rw [pairing,abs_mul]
  field_simp
  nlinarith [sq_nonneg (|A p.1 p.2| - ε*|B p.2 p.1|),sq_abs (A p.1 p.2),
    congrArg (fun r : ℝ => ε^2*r) (sq_abs (B p.2 p.1)),sq_nonneg (A p.1 p.2),
    sq_nonneg (ε*B p.2 p.1)]

theorem Controlled.bound (ha : Controlled x A) (hb : Controlled y B) (p : Pair) :
    |pairing A B p| ≤ env x p + env y p := by simpa using ha.young hb p zero_lt_one

theorem Controlled.summable (ha : Controlled x A) (hb : Controlled y B)
    (hx : UnitMass x) (hy : UnitMass y) : Summable (pairing A B) :=
  Summable.of_norm_bounded (hx.env_sum.add hy.env_sum).summable
    (fun p => by rw [Real.norm_eq_abs];exact ha.bound hb p)

variable {X Y : ℕ → Seq} {F G : ℕ → Tile} {w : ℕ → ℝ}

theorem matching_limit
    (hX : ∀ a, UnitMass (X a)) (hY : ∀ a, UnitMass (Y a))
    (hx : UnitMass x) (hy : UnitMass y)
    (hx' : ∀ i, Tendsto (fun a => X a i) atTop (𝓝 (x i)))
    (hy' : ∀ i, Tendsto (fun a => Y a i) atTop (𝓝 (y i)))
    (hf : ∀ a, Controlled (X a) (F a)) (hg : ∀ a, Controlled (Y a) (G a))
    (hf' : ∀ i j, Tendsto (fun a => F a i j) atTop (𝓝 (A i j)))
    (hg' : ∀ i j, Tendsto (fun a => G a i j) atTop (𝓝 (B i j)))
    (hw : ∀ a, HasSum (pairing (F a) (G a)) (w a)) :
    Tendsto w atTop (𝓝 (AppendixB.tracePair A B)) := by
  have ha : Controlled x A := fun i j =>
    le_of_tendsto_of_tendsto' ((hf' i j).pow 2) (env_limit hx' (i,j)) (fun a => hf a i j)
  have hb : Controlled y B := fun i j =>
    le_of_tendsto_of_tendsto' ((hg' i j).pow 2) (env_limit hy' (i,j)) (fun a => hg a i j)
  exact moving_sum hw (fun a => (hX a).env_sum.add (hY a).env_sum)
    (ha.summable hb hx hy).hasSum (hx.env_sum.add hy.env_sum)
    (.of_forall fun a => (hf a).bound (hg a))
    (fun p => (hf' _ _).mul (hg' _ _)) (fun p => (env_limit hx' p).add (env_limit hy' p))

theorem separating_limit
    (hX : ∀ a, UnitMass (X a)) (hY : ∀ a, UnitMass (Y a))
    (hx : UnitMass x)
    (hx' : ∀ i, Tendsto (fun a => X a i) atTop (𝓝 (x i)))
    (hy' : ∀ i, Tendsto (fun a => Y a i) atTop (𝓝 0))
    (hf : ∀ a, Controlled (X a) (F a)) (hg : ∀ a, Controlled (Y a) (G a))
    (hw : ∀ a, HasSum (pairing (F a) (G a)) (w a)) :
    Tendsto w atTop (𝓝 0) := by
  have hl (p : Pair) : Tendsto (fun a => env (Y a) p) atTop (𝓝 0) := by
    simpa [env,mass] using env_limit (u := fun _ => 0) hy' p
  have ht (p : Pair) : Tendsto (fun a => pairing (F a) (G a) p) atTop (𝓝 0) := by
    have hh (a : ℕ) : pairing (F a) (G a) p ^ 2 ≤ env (X a) p * env (Y a) p := by
      rw [pairing,mul_pow]
      exact mul_le_mul (hf _ _ _) ((hg a p.2 p.1).trans_eq (env_swap _ _ _))
        (sq_nonneg _) (env_nonneg _ _)
    have hs : Tendsto (fun a => pairing (F a) (G a) p ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun a => env (X a) p * env (Y a) p) atTop (𝓝 0) by
          simpa using (env_limit hx' p).mul (hl p)) (fun _ => sq_nonneg _) hh
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs,Function.comp_def] using hs.sqrt
  have major (ε : ℝ) (a : ℕ) :=
    ((hX a).env_sum.mul_left ε⁻¹).add ((hY a).env_sum.mul_left ε)
  have lim (ε : ℝ) (p : Pair) :
      Tendsto (fun a => ε⁻¹*env (X a) p + ε*env (Y a) p) atTop (𝓝 (ε⁻¹*env x p)) := by
    simpa using ((env_limit hx' p).const_mul ε⁻¹).add ((hl p).const_mul ε)
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · let ε := -c/288
    have he : 0 < ε := by unfold ε; linarith
    have h := lower_sum (fun a => (major ε a).add (hw a)) (hx.env_sum.mul_left ε⁻¹)
      (.of_forall fun a p => by linarith only [(abs_le.mp ((hf a).young (hg a) p he)).1])
      (fun p => by simpa using (lim ε p).add (ht p)) (ε⁻¹*144 + ε*144 + c)
      (by unfold ε;linarith)
    exact h.mono fun a ha => by linarith
  · let ε := c/288
    have he : 0 < ε := by unfold ε; linarith
    have h := lower_sum (fun a => (major ε a).sub (hw a)) (hx.env_sum.mul_left ε⁻¹)
      (.of_forall fun a p => sub_nonneg.mpr (abs_le.mp ((hf a).young (hg a) p he)).2)
      (fun p => by simpa using (lim ε p).sub (ht p)) (ε⁻¹*144 + ε*144 - c)
      (by unfold ε;linarith)
    exact h.mono fun a ha => by linarith

end SynchronousBinary.Tsirelson.Band.CommWindow
