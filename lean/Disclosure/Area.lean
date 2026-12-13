import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
An elementary integral interface for monotone curves on [0,1].
No measure-theory axioms or imports. The primitive is constructed as the
supremum of left rectangle sums. Affine comparison follows by midpoint bisection.
-/
noncomputable section
namespace Disclosure

def Increasing (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y

def Area (f F : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    (y-x)*f x ≤ F y - F x ∧ F y - F x ≤ (y-x)*f y

inductive Stair (f : ℝ → ℝ) : ℝ → ℝ → Prop where
  | start : Stair f 0 0
  | step {x y s : ℝ} : Stair f x s → x ≤ y → Stair f y (s+(y-x)*f x)

theorem stair_nonneg {f : ℝ → ℝ} {x s : ℝ} (h : Stair f x s) : 0 ≤ x := by
  induction h with
  | start => exact le_rfl
  | step _ hxy ih => exact ih.trans hxy

theorem stair_upper {f : ℝ → ℝ} (hf : Increasing f) {x s : ℝ}
    (h : Stair f x s) (hx : x ≤ 1) : s ≤ x*f x := by
  induction h with
  | start => simp
  | @step a b u hst hab ih =>
    have ha := stair_nonneg hst
    calc
      u+(b-a)*f a ≤ a*f a+(b-a)*f a := add_le_add (ih (hab.trans hx)) le_rfl
      _ = b*f a := by ring
      _ ≤ b*f b := mul_le_mul_of_nonneg_left (hf a b ha hab hx) (ha.trans hab)

def stairSet (f : ℝ → ℝ) (x : ℝ) : Set ℝ := {s | Stair f x s}
def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := sSup (stairSet f x)

theorem stair_nonempty (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (stairSet f x).Nonempty := ⟨0+(x-0)*f 0, Stair.step Stair.start hx⟩

theorem stair_bounded {f : ℝ → ℝ} (hf : Increasing f) {x : ℝ}
    (hx : x ≤ 1) : BddAbove (stairSet f x) :=
  ⟨x*f x, fun _ h => stair_upper hf h hx⟩

theorem stair_le {f : ℝ → ℝ} (hf : Increasing f) {x s : ℝ}
    (hx : x ≤ 1) (h : Stair f x s) : s ≤ prim f x :=
  le_csSup (stair_bounded hf hx) h

theorem stair_cut {f : ℝ → ℝ} (hf : Increasing f) {x y s : ℝ}
    (h : Stair f y s) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    s ≤ prim f x + (y-x)*f y := by
  induction h with
  | start =>
    have e : x = 0 := le_antisymm hxy hx
    subst x
    simpa using (stair_le hf (x := 0) zero_le_one Stair.start)
  | @step a b u hst hab ih =>
    have ha := stair_nonneg hst
    have hfab := hf a b ha hab hy
    rcases le_total x a with hxa | hax
    · have h0 := ih hxa (hab.trans hy)
      calc
        u+(b-a)*f a ≤ (prim f x+(a-x)*f a)+(b-a)*f a := by linarith
        _ = prim f x+(b-x)*f a := by ring
        _ ≤ prim f x+(b-x)*f b := by
          linarith [mul_le_mul_of_nonneg_left hfab (sub_nonneg.mpr hxy)]
    · have h0 := stair_le hf (hxy.trans hy) (Stair.step hst hax)
      calc
        u+(b-a)*f a = (u+(x-a)*f a)+(b-x)*f a := by ring
        _ ≤ prim f x+(b-x)*f b :=
          add_le_add h0 (mul_le_mul_of_nonneg_left hfab (sub_nonneg.mpr hxy))

theorem prim_area {f : ℝ → ℝ} (hf : Increasing f) : Area f (prim f) := by
  intro x y hx hxy hy
  constructor
  · have hu : prim f x ≤ prim f y - (y-x)*f x := by
      apply csSup_le (stair_nonempty f hx)
      intro u hu
      have hm := stair_le hf hy (Stair.step (show Stair f x u from hu) hxy)
      linarith
    linarith
  · have hu : prim f y ≤ prim f x + (y-x)*f y := by
      apply csSup_le (stair_nonempty f (hx.trans hxy))
      intro u hu
      exact stair_cut hf hu hx hxy hy
    linarith

/-- A telescoping remainder (y-x)(R(y)-R(x)) vanishes under bisection. -/
theorem vanish_error (g R : ℝ → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hb : ∀ x y : ℝ, l ≤ x → x ≤ y → y ≤ r →
      0 ≤ g y-g x + (y-x)*(R y-R x)) : g l ≤ g r := by
  have amp : ∀ n : ℕ, ∀ x y : ℝ, l ≤ x → x ≤ y → y ≤ r →
      0 ≤ ((n:ℝ)+1)*(g y-g x) + (y-x)*(R y-R x) := by
    intro n
    induction n with
    | zero =>
      intro x y hx hxy hy
      simpa using hb x y hx hxy hy
    | succ n ih =>
      intro x y hx hxy hy
      rw [Nat.cast_succ]
      let z := (x+y)/2
      have hxz : x ≤ z := by dsimp [z]; linarith
      have hzy : z ≤ y := by dsimp [z]; linarith
      have h1 := ih x z hx hxz (hzy.trans hy)
      have h2 := ih z y (hx.trans hxz) hzy hy
      rcases le_total (g y) (g x) with hn | hp
      · have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
        have h3 := mul_nonneg hnn (sub_nonneg.mpr hn)
        dsimp [z] at h1 h2
        linarith only [h1,h2,h3]
      · linarith only [ih x y hx hxy hy,hp]
  by_contra hn
  have hg : 0 < g l-g r := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨n,hn'⟩ := exists_nat_gt (((r-l)*(R r-R l))/(g l-g r))
  have he := (div_lt_iff₀ hg).mp hn'
  linarith only [amp n l r le_rfl hlr le_rfl, he, hg]

/-- From a pointwise affine minorant on a segment to its exact area. -/
theorem affine_area {f g F G : ℝ → ℝ} (hf : Increasing f) (hg : Increasing g)
    (hF : Area f F) (hG : Area g G)
    {l r c a b : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, l ≤ s → s ≤ r → c*g s+a*s+b ≤ 2*f s) :
    c*(G r-G l) + a*(r^2-l^2)/2 + b*(r-l) ≤ 2*(F r-F l) := by
  let P := fun t : ℝ => 2*F t-c*G t-a*t^2/2-b*t
  let R := fun t : ℝ => 2*f t+c*g t
  have hh : P l ≤ P r := by
    apply vanish_error P R hlr
    intro x y hxl hxy hyr
    have hx := hl.trans hxl
    have hy := hyr.trans hr
    let z := (x+y)/2
    have hxz : x ≤ z := by dsimp [z]; linarith
    have hzy : z ≤ y := by dsimp [z]; linarith
    have h1 := (hF x y hx hxy hy).1
    have h2 := mul_le_mul_of_nonneg_left (hG x y hx hxy hy).2 hc
    have h3 := mul_le_mul_of_nonneg_left (hg x z hx hxz (hzy.trans hy)) hc
    have h4 := hf z y (hx.trans hxz) hzy hy
    have h5 : c*g x+a*z+b ≤ 2*f y := by
      linarith only [h3,h4,h z (hxl.trans hxz) (hzy.trans hyr)]
    have h6 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hxy)
    dsimp [z] at h6
    dsimp [P,R]
    linarith only [h1,h2,h6]
  dsimp [P] at hh
  linarith only [hh]

/-- The simple rectangle interface determines all segment increments
uniquely. In particular any standard integral with the rectangle property
has exactly the same normalized mean as the primitive just constructed. -/
theorem area_unique {f F G : ℝ → ℝ} (hF : Area f F) (hG : Area f G)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    F r-F l = G r-G l := by
  have one : ∀ A B : ℝ → ℝ, Area f A → Area f B → A l-B l ≤ A r-B r := by
    intro A B ha hb
    apply vanish_error (fun x => A x-B x) f hlr
    intro x y hxl hxy hyr
    have hx := hl.trans hxl
    have hy := hyr.trans hr
    linarith only [(ha x y hx hxy hy).1,(hb x y hx hxy hy).2]
  linarith only [one F G hF hG,one G F hG hF]

end Disclosure
