import Disclosure.Aggregate

/-!
Recover quantile areas from the actual winner law. No probability integral
transform or mass-splitting construction at atoms is used. For a monotone
test f put D(a) = E[min(f(Y),f(a))]. Then a primitive is
D(Q(p)) - (1-p) f(Q(p)), even on quantile plateaus.
-/
noncomputable section
namespace Disclosure

/-- Elementary properties of expectation on bounded nondecreasing tests.
No positivity or linearity on arbitrary unbounded functions is requested.
The last two equalities are adding a constant times one tail indicator. -/
structure Law (K : Quantiles) where
  E : (ℝ → ℝ) → ℝ
  mono : ∀ f g, Increasing f → Increasing g →
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ g t) → E f ≤ E g
  const : ∀ c, E (fun _ => c) = c
  leftBound : ∀ p, 0 ≤ p → p ≤ 1 → K.left (K.Q p) ≤ p
  strictTail : ∀ f, Increasing f → ∀ a d : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ d →
    E (fun t => f t + (if a < t then d else 0)) = E f + (1-K.H a)*d
  closedTail : ∀ f, Increasing f → ∀ a d : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ d →
    E (fun t => f t + (if a ≤ t then d else 0)) = E f + (1-K.left a)*d

namespace Law
variable {K : Quantiles} (L : Law K)
variable {f g : ℝ → ℝ}

def cap (f : ℝ → ℝ) (a t : ℝ) := min (f t) (f a)

theorem cap_inc (hf : Increasing f) (a : ℝ) : Increasing (cap f a) := by
  intro x y hx hxy hy
  exact min_le_min (hf x y hx hxy hy) le_rfl

theorem strict_inc (hf : Increasing f) (a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    Increasing (fun t => f t + (if a < t then d else 0)) := by
  intro x y hx hxy hy
  apply add_le_add (hf x y hx hxy hy)
  by_cases h : a < x
  · simp [h,h.trans_le hxy]
  · by_cases h' : a < y
    · simpa [h,h'] using hd
    · simp [h,h']

theorem closed_inc (hf : Increasing f) (a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    Increasing (fun t => f t + (if a ≤ t then d else 0)) := by
  intro x y hx hxy hy
  apply add_le_add (hf x y hx hxy hy)
  by_cases h : a ≤ x
  · simp [h,h.trans hxy]
  · by_cases h' : a ≤ y
    · simpa [h,h'] using hd
    · simp [h,h']

theorem econgr (hf : Increasing f) (hg : Increasing g)
    (eq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t = g t) : L.E f = L.E g :=
  le_antisymm (L.mono _ _ hf hg fun t hx hy => (eq t hx hy).le)
    (L.mono _ _ hg hf fun t hx hy => (eq t hx hy).ge)

theorem cap_upper (hf : Increasing f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    L.E (cap f b) ≤ L.E (cap f a)+(1-K.H a)*(f b-f a) := by
  have hf0 := cap_inc hf a
  have hd := sub_nonneg.mpr (hf a b ha hab hb)
  rw [← L.strictTail _ hf0 a _ ha (hab.trans hb) hd]
  apply L.mono _ _ (cap_inc hf b) (strict_inc hf0 a hd)
  intro t ht0 ht1
  change min (f t) (f b) ≤ min (f t) (f a) + (if a < t then f b-f a else 0)
  by_cases h : a < t
  · rw [if_pos h,min_eq_right (hf a t ha h.le ht1)]
    linarith only [min_le_right (f t) (f b)]
  · rw [if_neg h,min_eq_left (hf t a ht0 (le_of_not_gt h) (hab.trans hb)),add_zero]
    exact min_le_left _ _

theorem cap_lower (hf : Increasing f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    L.E (cap f a)+(1-K.left b)*(f b-f a) ≤ L.E (cap f b) := by
  have hf0 := cap_inc hf a
  have hfab := hf a b ha hab hb
  have hd := sub_nonneg.mpr hfab
  rw [← L.closedTail _ hf0 b _ (ha.trans hab) hb hd]
  apply L.mono _ _ (closed_inc hf0 b hd) (cap_inc hf b)
  intro t ht0 ht1
  change min (f t) (f a) + (if b ≤ t then f b-f a else 0) ≤ min (f t) (f b)
  by_cases h : b ≤ t
  · have hh := hf b t (ha.trans hab) h ht1
    rw [if_pos h,min_eq_right (hfab.trans hh),min_eq_right hh]
    linarith
  · rw [if_neg h,add_zero]
    exact min_le_min le_rfl hfab

def primitive (f : ℝ → ℝ) (p : ℝ) :=
  L.E (cap f (K.Q p)) - (1-p)*f (K.Q p)

theorem area (hf : Increasing f) :
    Area (fun p => f (K.Q p)) (L.primitive f) := by
  intro x y hx hxy hy
  have hx1 := hxy.trans hy
  have hy0 := hx.trans hxy
  have ha := K.q0 hx hx1
  have hab := K.qInc x y hx hxy hy
  have hb := K.q1 hy0 hy
  have hH : x ≤ K.H (K.Q x) := by
    rcases eq_or_lt_of_le hx with he|he
    · rw [← he,K.qZero]
      exact (K.leftNonneg 0 le_rfl zero_le_one).trans
        (K.leftBelow 0 0 le_rfl le_rfl zero_le_one)
    · exact K.reach x he hx1
  have hd := sub_nonneg.mpr (hf _ _ ha hab hb)
  dsimp [primitive]
  constructor
  · linarith only [L.cap_lower hf ha hab hb,mul_le_mul_of_nonneg_right (L.leftBound y hy0 hy) hd]
  · linarith only [L.cap_upper hf ha hab hb,mul_le_mul_of_nonneg_right hH hd]

theorem mean (hf : Increasing f) : L.primitive f 1-L.primitive f 0 = L.E f := by
  have h0 : L.E (cap f 0) = f 0 := by
    have hc : Increasing (fun _ : ℝ => f 0) := fun _ _ _ _ _ => le_rfl
    exact (L.econgr (cap_inc hf 0) hc
      (fun t ht ht1 => min_eq_right (hf 0 t le_rfl ht ht1))).trans (L.const _)
  have h1 : L.E (cap f 1) = L.E f :=
    L.econgr (cap_inc hf 1) hf (fun t ht ht1 => min_eq_left (hf t 1 ht ht1 le_rfl))
  have hq := K.q0 (p:=1) zero_le_one le_rfl
  have ht : K.H (K.Q 1) = 1 := le_antisymm (K.bound _ hq K.qTop)
    (K.reach _ zero_lt_one le_rfl)
  have htop : L.E (cap f (K.Q 1)) = L.E f := by
    apply le_antisymm
    · exact L.mono _ _ (cap_inc hf _) hf (fun _ _ _ => min_le_left _ _)
    · have hh := L.cap_upper hf hq K.qTop le_rfl
      rw [ht,sub_self,zero_mul,add_zero,h1] at hh
      exact hh
  unfold primitive
  rw [K.qZero,h0,htop]
  ring

end Law

/-- End-to-end scalar upper theorem with no primitive-area, integration or
quantile-pushforward identities supplied by the caller. The two remaining
winner identities are for the actual score and fee, not quantile integrals. -/
theorem sharp_from_law {ι Ω : Type*} {K : Quantiles} (L : Law K) (agents : Finset ι)
    (avg : ι → (Ω → ℝ) → ℝ) (havg : ∀ i ∈ agents, Monotone (avg i))
    (gain cost : ι → Ω → ℝ)
    (cells : ∀ i ∈ agents, ∀ ω, Charged K (gain i ω) (cost i ω))
    {k B W : ℝ} (hk : 0 ≤ k)
    (best : B ≤ k*K.cut + ∑ i ∈ agents, avg i (gain i))
    (fees : (∑ i ∈ agents, avg i (cost i)) = k*L.E K.C)
    (winner : W = k*L.E (fun x => x)) :
    B ≤ (1+Real.sqrt 2)*W := by
  have hi : Increasing (fun x : ℝ => x) := fun _ _ _ h _ => h
  have hF : Area K.Q (L.primitive (fun x => x)) := L.area hi
  have hG : Area K.m (L.primitive K.C) := L.area K.cost_inc
  apply sharp_upper K agents avg havg gain cost cells hF hG hk best
  · rw [L.mean K.cost_inc]
    exact fees
  · rw [L.mean hi]
    exact winner

end Disclosure
