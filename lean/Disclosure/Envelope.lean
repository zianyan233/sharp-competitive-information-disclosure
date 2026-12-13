import Disclosure.Geometry

/-!
Definitions on [0,1]. At 0 take Q(0)=0; this does not affect any area.
The quantile contract is limited to pointwise order and inversion laws.
No compactness of the score support or continuity of a CDF is assumed.
-/
noncomputable section
namespace Disclosure

structure Quantiles where
  H : ℝ → ℝ
  left : ℝ → ℝ
  Q : ℝ → ℝ
  top : H 1 = 1
  bound : ∀ t, 0 ≤ t → t ≤ 1 → H t ≤ 1
  leftNonneg : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ left y
  leftBelow : ∀ y t, 0 ≤ y → y ≤ t → t ≤ 1 → left y ≤ H t
  qInc : Increasing Q
  qZero : Q 0 = 0
  qTop : Q 1 ≤ 1
  reach : ∀ p, 0 < p → p ≤ 1 → p ≤ H (Q p)
  bracket : ∀ p t, 0 < p → p ≤ 1 → 0 ≤ t → t ≤ 1 → p ≤ H t → Q p ≤ t
  above : ∀ p y, 0 < p → p ≤ 1 → 0 ≤ y → y ≤ 1 → left y < p → y ≤ Q p

namespace Quantiles
variable (K : Quantiles)

def prices (x : ℝ) : Set ℝ :=
  {v | ∃ t : ℝ, x ≤ t ∧ t ≤ 1 ∧ 0 < K.H t ∧ v = t / K.H t}

def C (x : ℝ) := sInf (K.prices x)
def m (p : ℝ) := K.C (K.Q p)

theorem price_exists {x : ℝ} (hx : x ≤ 1) : (K.prices x).Nonempty :=
  ⟨1/K.H 1,1,hx,le_rfl,by rw [K.top]; norm_num,rfl⟩

theorem price_floor {x : ℝ} (hx : 0 ≤ x) {v : ℝ} (hv : v ∈ K.prices x) : x ≤ v := by
  rcases hv with ⟨t,hxt,ht,hH,rfl⟩
  apply (le_div_iff₀ hH).2
  have hh := mul_le_mul_of_nonneg_left (K.bound t (hx.trans hxt) ht) hx
  linarith only [hh,hxt]

theorem cost_le {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (ht : t ≤ 1)
    (hH : 0 < K.H t) : K.C x ≤ t/K.H t := by
  have hb : BddBelow (K.prices x) := ⟨x,fun _ hv => K.price_floor hx hv⟩
  exact csInf_le hb (show t/K.H t ∈ K.prices x from ⟨t,hxt,ht,hH,rfl⟩)

theorem floor_cost {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ K.C x :=
  le_csInf (K.price_exists hx1) (fun _ hv => K.price_floor hx hv)

theorem cost_inc : Increasing K.C := by
  intro x y hx hxy hy
  apply le_csInf (K.price_exists hy)
  rintro v ⟨t,hyt,ht,hH,rfl⟩
  exact K.cost_le hx (hxy.trans hyt) ht hH

theorem q0 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ K.Q p := by
  have h := K.qInc 0 p le_rfl hp hp1
  rw [K.qZero] at h
  exact h

theorem q1 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : K.Q p ≤ 1 :=
  (K.qInc p 1 hp hp1 le_rfl).trans K.qTop

theorem minor {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : p*K.m p ≤ K.Q p := by
  have h0 := K.q0 hp hp1
  rcases eq_or_lt_of_le hp with h|h
  · simpa [← h] using h0
  have h1 := K.q1 hp hp1
  have hH := K.reach p h hp1
  have hH0 := h.trans_le hH
  have hc := (le_div_iff₀ hH0).mp (K.cost_le h0 le_rfl h1 hH0)
  have hm : 0 ≤ K.C (K.Q p) := h0.trans (K.floor_cost h0 h1)
  unfold m
  linarith only [hc,mul_le_mul_of_nonneg_left hH hm]

/-- Agreement with the infimum over quantile prices for genuine CDFs.
The main upper bound uses the equivalent threshold definition directly. -/
theorem quantile_inf (mono : Increasing K.H) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    K.m p = sInf {v : ℝ | ∃ q : ℝ, p ≤ q ∧ q ≤ 1 ∧ v = K.Q q/q} := by
  let R := {v : ℝ | ∃ q : ℝ, p ≤ q ∧ q ≤ 1 ∧ v = K.Q q/q}
  have hm : ∀ v ∈ R, K.m p ≤ v := by
    rintro v ⟨q,hpq,hq,rfl⟩
    have hq0 := hp.trans_le hpq
    have hcost : K.m p ≤ K.m q :=
      K.cost_inc _ _ (K.q0 hp.le hp1) (K.qInc p q hp.le hpq hq) (K.q1 hq0.le hq)
    apply hcost.trans
    apply (le_div_iff₀ hq0).2
    rw [mul_comm]
    exact K.minor hq0.le hq
  have hn : R.Nonempty := ⟨K.Q p/p,p,le_rfl,hp1,rfl⟩
  have hb : BddBelow R := ⟨K.m p,hm⟩
  change K.m p = sInf R
  apply le_antisymm
  · exact le_csInf hn hm
  · apply le_csInf (K.price_exists (K.q1 hp.le hp1))
    rintro v ⟨t,hqt,ht,hH,rfl⟩
    have h0 := K.q0 hp.le hp1
    have ht0 := h0.trans hqt
    have hh := (K.reach p hp hp1).trans (mono _ _ h0 hqt ht)
    have hu := K.bound t ht0 ht
    have hmem : K.Q (K.H t)/K.H t ∈ R := ⟨K.H t,hh,hu,rfl⟩
    exact (csInf_le hb hmem).trans
      (div_le_div_of_nonneg_right (K.bracket _ _ hH hu ht0 ht le_rfl) hH.le)

/-- A direct supporting ray for the triangle, even if a threshold infimum
is not attained: every admissible price lies above the required slope. -/
theorem ray {p s : ℝ} (hp : 0 ≤ p) (hps : p ≤ s) (hs : s ≤ 1) :
    K.Q p-s*K.m p ≤ K.Q s-s*K.m s := by
  have hp1 := hps.trans hs
  have hs0 := hp.trans hps
  have hq := K.qInc p s hp hps hs
  rcases eq_or_lt_of_le hs0 with hz|hz
  · simpa [← hz] using hq
  have hh : (K.Q p - (K.Q s-s*K.m s))/s ≤ K.C (K.Q p) := by
    apply le_csInf (K.price_exists (K.q1 hp hp1))
    rintro v ⟨t,htp,ht,hH,rfl⟩
    apply (div_le_iff₀ hz).2
    rcases le_total (K.Q s) t with hst|hts
    · have hc : K.m s ≤ t/K.H t := K.cost_le (K.q0 hs0 hs) hst ht hH
      linarith only [hq,mul_le_mul_of_nonneg_left hc hs0]
    · rcases eq_or_lt_of_le hts with hte|hlt
      · have hc : K.m s ≤ t/K.H t := K.cost_le (K.q0 hs0 hs) hte.ge ht hH
        linarith only [hq,mul_le_mul_of_nonneg_left hc hs0]
      · have ht0 := (K.q0 hp hp1).trans htp
        have hHs : K.H t < s := lt_of_not_ge fun h =>
          (not_le_of_gt hlt) (K.bracket s t hz hs ht0 ht h)
        have hh1 := mul_le_mul_of_nonneg_left hHs.le (div_nonneg ht0 hH.le)
        rw [div_mul_cancel₀ _ hH.ne'] at hh1
        linarith only [K.minor hs0 hs,htp,hh1]
  have hh' := (div_le_iff₀ hz).mp hh
  change K.Q p-(K.Q s-s*K.m s) ≤ K.m p*s at hh'
  linarith only [hh']

theorem shape : Shape K.Q K.m where
  incQ := K.qInc
  incM := fun p s hp hps hs =>
    K.cost_inc _ _ (K.q0 hp (hps.trans hs)) (K.qInc p s hp hps hs) (K.q1 (hp.trans hps) hs)
  nonneg := fun p hp hp1 => (K.q0 hp hp1).trans (K.floor_cost (K.q0 hp hp1) (K.q1 hp hp1))
  minor := fun _ hp hp1 => K.minor hp hp1
  terminal := by
    have h0 := K.q0 (p:=1) zero_le_one le_rfl
    have hle : K.Q 1 ≤ K.m 1 := K.floor_cost h0 K.qTop
    have hge := K.minor (p:=1) zero_le_one le_rfl
    linarith only [hle,hge]
  support := fun _ _ hp hps hs => K.ray hp hps hs

def gaps : Set ℝ := {d | ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ d = K.Q p-p*K.m p}
def cut := sSup K.gaps

theorem gap_nonempty : K.gaps.Nonempty :=
  ⟨K.Q 0-0*K.m 0,0,le_rfl,zero_le_one,rfl⟩

theorem gap_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    K.Q p-p*K.m p ≤ K.cut := by
  have hb : BddAbove K.gaps := by
    refine ⟨1,?_⟩
    rintro d ⟨s,h0,h1,rfl⟩
    exact (sub_le_self _ (mul_nonneg h0 (K.shape.nonneg _ h0 h1))).trans (K.q1 h0 h1)
  exact le_csSup hb (show K.Q p-p*K.m p ∈ K.gaps from ⟨p,hp,hp1,rfl⟩)

theorem cut_nonneg : 0 ≤ K.cut :=
  (sub_nonneg.mpr (K.minor (p:=1) zero_le_one le_rfl)).trans (K.gap_bound zero_le_one le_rfl)

/-- Limiting a linear inequality from the right; no regularity of the
selection function is required. -/
theorem right_limit {a b c d : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (h : ∀ r : ℝ, a < r → r ≤ b → d ≤ r*c) : d ≤ a*c := by
  rcases eq_or_lt_of_le hc with he|he
  · simpa [← he] using h b hab le_rfl
  by_contra hn
  have ha : a < d/c := (lt_div_iff₀ he).2 (lt_of_not_ge hn)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hab ha)
  exact (not_le_of_gt ((lt_div_iff₀ he).mp (lt_min_iff.mp hr').2))
    (h r hr (lt_min_iff.mp hr').1.le)

theorem slope {y t : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ 1)
    (hH : 0 < K.H t) : y-K.cut ≤ K.left y * (t/K.H t) := by
  have hy1 := hyt.trans ht
  have hlt := K.leftBelow y t hy hyt ht
  rcases eq_or_lt_of_le hlt with he|he
  · rw [he,mul_div_cancel₀ _ hH.ne']
    exact (sub_le_self y K.cut_nonneg).trans hyt
  apply right_limit he (div_nonneg (hy.trans hyt) hH.le)
  intro r hr hr'
  have hr0 := (K.leftNonneg y hy hy1).trans_lt hr
  have hr1 := hr'.trans (K.bound t (hy.trans hyt) ht)
  have hlow := K.above r y hr0 hr1 hy hy1 hr
  have hu := K.bracket r t hr0 hr1 (hy.trans hyt) ht hr'
  have hm : K.m r ≤ t/K.H t := K.cost_le (K.q0 hr0.le hr1) hu ht hH
  linarith only [hlow, K.gap_bound hr0.le hr1, mul_le_mul_of_nonneg_left hm hr0.le]

theorem area_bound {F G : ℝ → ℝ} (hf : Area K.Q F) (hg : Area K.m G) :
    K.cut + (G 1-G 0) ≤ (1+Real.sqrt 2)*(F 1-F 0) := by
  have hw : 0 ≤ F 1-F 0 := by
    linarith only [K.qZero,(hf 0 1 le_rfl zero_le_one le_rfl).1]
  have hu : 0 ≤ G 1-G 0 := by
    linarith only [K.shape.nonneg 0 le_rfl zero_le_one,(hg 0 1 le_rfl zero_le_one le_rfl).1]
  apply (le_sub_iff_add_le).mp
  unfold cut
  apply csSup_le K.gap_nonempty
  rintro d ⟨p,hp,hp1,rfl⟩
  have h := point_geometry K.shape hf hg hp hp1
  linarith only [sharp_scalar hu hw h.2 h.1]

end Quantiles
end Disclosure
