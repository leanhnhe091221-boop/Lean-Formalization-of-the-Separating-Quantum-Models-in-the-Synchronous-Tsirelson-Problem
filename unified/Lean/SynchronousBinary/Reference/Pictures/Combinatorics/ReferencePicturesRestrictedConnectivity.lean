/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Pictures/RestrictedConnectivity.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Pictures.Combinatorics.ReferencePicturesRibbonConnectivity

/-!
# Lifting paths inside an invariant set

A map defined only on an invariant set can still transport every path
whose endpoints lie there. The proof extends the map by one endpoint
outside the set; invariance makes both generators preserve the two cases.
-/


namespace SynchronousBinary.Pictures.RibbonConnectivity.Connected

open Equiv

variable {A B : Type*} {p f : Perm A} {x y : A}

theorem lift_restricted (h : Connected p f x y) (M : A → Prop)
    (hp : ∀ a, M (p a) ↔ M a) (hf : ∀ a, M (f a) ↔ M a)
    (hx : M x) (hy : M y) (e : Subtype M → B)
    {r : B → B → Prop} (hr : Equivalence r)
    (ep : ∀ a : Subtype M, r (e a) (e ⟨p a.val, (hp a.val).mpr a.property⟩))
    (ef : ∀ a : Subtype M, r (e a) (e ⟨f a.val, (hf a.val).mpr a.property⟩)) :
    r (e ⟨x, hx⟩) (e ⟨y, hy⟩) := by
  classical
  let g (a : A) : B := if ha : M a then e ⟨a, ha⟩ else e ⟨x, hx⟩
  have hpg (a : A) : r (g a) (g (p a)) := by
    by_cases ha : M a
    · have hb := (hp a).mpr ha
      simpa only [g, dif_pos ha, dif_pos hb] using ep ⟨a, ha⟩
    · have hb : ¬ M (p a) := fun hb => ha ((hp a).mp hb)
      simp only [g, dif_neg ha, dif_neg hb]
      exact hr.refl _
  have hfg (a : A) : r (g a) (g (f a)) := by
    by_cases ha : M a
    · have hb := (hf a).mpr ha
      simpa only [g, dif_pos ha, dif_pos hb] using ef ⟨a, ha⟩
    · have hb : ¬ M (f a) := fun hb => ha ((hf a).mp hb)
      simp only [g, dif_neg ha, dif_neg hb]
      exact hr.refl _
  simpa only [g, dif_pos hx, dif_pos hy] using h.lift g hr hpg hfg

end SynchronousBinary.Pictures.RibbonConnectivity.Connected
