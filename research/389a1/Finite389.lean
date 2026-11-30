import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-! A kernel-checked lower bound for the 100-term Mellin integral of 389.a1 on [1,200].
The rational cell endpoints are witnesses. Lean checks their validity and all lower bounds. -/

open Real Set MeasureTheory
namespace Finite389
structure Cell where
  x : ℚ
  y : ℚ
  ql : ℚ
  qu : ℚ
  ll : ℚ
  lu : ℚ
deriving DecidableEq

def hor : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c::cs, q => c + q * hor cs q

def bounds (l u : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0,0)
  | c::cs => let (a,b) := bounds l u cs
             (c + min (l*a) (u*a), c + max (l*b) (u*b))

lemma hor_mem {l u : ℚ} {q : ℝ} (hq : 0 ≤ q) (hl : (l:ℝ) ≤ q) (hu : q ≤ (u:ℝ)) (cs : List ℚ) :
    ((bounds l u cs).1:ℝ) ≤ hor cs q ∧ hor cs q ≤ ((bounds l u cs).2:ℝ) := by
  induction cs with
  | nil => simp [bounds,hor]
  | cons c cs ih =>
    obtain ⟨a,b⟩ := ih
    simp only [bounds, hor, Rat.cast_add, Rat.cast_min, Rat.cast_max, Rat.cast_mul,
      add_le_add_iff_left] at *
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left a hq)
      by_cases h : 0 ≤ ((bounds l u cs).1:ℝ)
      · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hl h)
      · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hu (le_of_not_ge h))
    · apply le_trans (mul_le_mul_of_nonneg_left b hq)
      by_cases h : 0 ≤ ((bounds l u cs).2:ℝ)
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hu h)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hl (le_of_not_ge h))

lemma exp_sand (x : ℝ) (hx : x ≤ 128) (hx0 : 0 ≤ x) :
    (1-x/128)^128 ≤ exp (-x) ∧ exp (-x) ≤ ((1+x/128)^128)⁻¹ := by
  have H (z : ℝ) (hz : 0 ≤ 1+z/128) : (1+z/128)^128 ≤ exp z := by
    calc
      _ ≤ (exp (z/128))^128 := pow_le_pow_left₀ hz (by linarith [Real.add_one_le_exp (z/128)]) _
      _ = exp z := by rw [← Real.exp_nat_mul]; push_cast; ring
  constructor
  · convert H (-x) (by linarith) using 1 <;> ring
  · rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (H x (by positivity))

def OK (c : Cell) : Prop :=
  1 ≤ c.x ∧ c.x ≤ c.y ∧ c.y/(313/100) ≤ 128 ∧ 0 ≤ c.ll ∧ c.ll ≤ 100 ∧ 0 ≤ c.lu ∧
  c.ql ≤ (1-c.y/(313/100)/128)^128 ∧ ((1+c.x/(315/100)/128)^128)⁻¹ ≤ c.qu ∧
  (1-c.ll/128)^128 * c.x ≥ 1 ∧ c.y ≤ (1+c.lu/128)^128 ∧ c.lu ≤ 128
deriving Decidable

lemma cell_mem (c : Cell) (hc : OK c) {A t : ℝ} (ha : 313/100 ≤ A) (hb : A ≤ 315/100)
    (hx : (c.x:ℝ) ≤ t) (hy : t ≤ c.y) :
    ((c.ql:ℝ) ≤ exp (-t/A) ∧ exp (-t/A) ≤ (c.qu:ℝ)) ∧
    ((c.ll:ℝ) ≤ log t ∧ log t ≤ (c.lu:ℝ)) := by
  unfold OK at hc
  rcases hc with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  have boundsR : (1:ℝ) ≤ c.x ∧ (c.x:ℝ) ≤ c.y ∧ (c.y:ℝ)/(313/100) ≤ 128 ∧
      (0:ℝ) ≤ c.ll ∧ (c.ll:ℝ) ≤ 100 ∧ (0:ℝ) ≤ c.lu ∧
      (c.ql:ℝ) ≤ (1-(c.y:ℝ)/(313/100)/128)^128 ∧
      ((1+(c.x:ℝ)/(315/100)/128)^128)⁻¹ ≤ (c.qu:ℝ) ∧
      1 ≤ (1-(c.ll:ℝ)/128)^128 * (c.x:ℝ) ∧ (c.y:ℝ) ≤ (1+(c.lu:ℝ)/128)^128 ∧ (c.lu:ℝ) ≤ 128 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have hh := (Rat.cast_le (K := ℝ)).2 h1
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h4
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h5
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h6
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h7
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h8
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h9
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h10
      push_cast at hh
      exact hh
    · have hh := (Rat.cast_le (K := ℝ)).2 h11
      push_cast at hh
      exact hh
  obtain ⟨x1,xy,y128,l0,l100,u0,ql,qu,ll,lu,u128⟩ := boundsR
  have ht : 0 < t := by linarith
  have hap : 0 < A := by linarith
  have low : (c.x:ℝ)/(315/100) ≤ t/A := div_le_div₀ (by linarith) hx hap hb
  have high : t/A ≤ (c.y:ℝ)/(313/100) := div_le_div₀ (by linarith) hy (by norm_num) ha
  have cx : 0 ≤ (c.x:ℝ) := by linarith
  have cy : 0 ≤ (c.y:ℝ) := by linarith
  rw [neg_div]
  constructor
  · exact ⟨ql.trans (((exp_sand _ y128 (by positivity)).1).trans (exp_le_exp.mpr (neg_le_neg high))),
      (exp_le_exp.mpr (neg_le_neg low)).trans (((exp_sand _ (by linarith) (by positivity)).2).trans qu)⟩
  · constructor
    · apply (Real.le_log_iff_exp_le ht).2
      have hh := (exp_sand (c.ll:ℝ) (by linarith) l0).1
      rw [exp_neg] at hh
      have hp := (mul_le_mul_of_nonneg_right hh (by linarith : (0:ℝ) ≤ c.x))
      have hp' : 1 ≤ (c.x:ℝ) / exp (c.ll:ℝ) := by simpa [div_eq_inv_mul] using ll.trans hp
      have hle := (le_div_iff₀ (exp_pos _)).1 hp'
      linarith
    · apply (Real.log_le_iff_le_exp ht).2
      have hh := (exp_sand (c.lu:ℝ) u128 u0).2
      rw [exp_neg] at hh
      exact hy.trans (lu.trans ((inv_le_inv₀ (exp_pos _) (by positivity)).1 hh))
-- DATA
def coeff : List ℚ := [0, 1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4, -3, 10, 6, -4, -6, -2, 5, -6, 10, 8, -4, 0, 4, 6, 4, -10, -6, -12, 4, 8, 8, 12, 15, 2, -8, -10, 6, 0, -3, -20, 12, -8, -3, 8, -2, 8, 18, -8, 12, -6, -6, -8, 12, 0, -10, 12, 3, 12, -8, -8, -5, -8, 9, -16, -5, -12, 8, -30, -10, 0, -7, 16, -8, 10, 20, -12, -13, 12, -11, 6, -12, 20, 18, -24, 12, 0, -8, 6, 15, -8, -8, 4, -15, -16, -9, -36, -4, 8]
def c0 : Cell := ⟨1,(5/4),(67031/100000),(7283/10000),0,(447/2000)⟩
def c1 : Cell := ⟨(5/4),(3/2),(61869/100000),(8411/12500),(557/2500),(4063/10000)⟩
def c2 : Cell := ⟨(3/2),(7/4),(57101/100000),(62171/100000),(4047/10000),(561/1000)⟩
def c3 : Cell := ⟨(7/4),2,(52697/100000),(28723/50000),(2791/5000),(869/1250)⟩
def c4 : Cell := ⟨2,(9/4),(48631/100000),(53083/100000),(6911/10000),(8137/10000)⟩
def c5 : Cell := ⟨(9/4),(5/2),(11219/25000),(49053/100000),(4041/5000),(9197/10000)⟩
def c6 : Cell := ⟨(5/2),(11/4),(4141/10000),(11333/25000),(9129/10000),(5079/5000)⟩
def c7 : Cell := ⟨(11/4),3,(1194/3125),(20947/50000),(403/400),(2207/2000)⟩
def c8 : Cell := ⟨3,(13/4),(35253/100000),(242/625),(5469/5000),(5921/5000)⟩
def c9 : Cell := ⟨(13/4),(7/2),(1301/4000),(8947/25000),(11731/10000),(12591/10000)⟩
def c10 : Cell := ⟨(7/2),(15/4),(15003/50000),(33079/100000),(2493/2000),(1661/1250)⟩
def c11 : Cell := ⟨(15/4),4,(27681/100000),(30577/100000),(3287/2500),(697/500)⟩
def c12 : Cell := ⟨4,(17/4),(5107/20000),(5653/20000),(13787/10000),(14553/10000)⟩
def c13 : Cell := ⟨(17/4),(9/2),(23553/100000),(2613/10000),(7193/5000),(15131/10000)⟩
def c14 : Cell := ⟨(9/2),(19/4),(869/4000),(24157/100000),(14951/10000),(7839/5000)⟩
def c15 : Cell := ⟨(19/4),5,(20037/100000),(11167/50000),(3097/2000),(16197/10000)⟩
def c16 : Cell := ⟨5,(21/4),(231/1250),(413/2000),(1999/1250),(4173/2500)⟩
def c17 : Cell := ⟨(21/4),(11/2),(17043/100000),(19093/100000),(8237/5000),(17163/10000)⟩
def c18 : Cell := ⟨(11/2),(23/4),(3929/25000),(3531/20000),(16933/10000),(8807/5000)⟩
def c19 : Cell := ⟨(23/4),6,(14493/100000),(8163/50000),(4343/2500),(3609/2000)⟩
def c20 : Cell := ⟨6,(25/4),(13363/100000),(7549/50000),(17791/10000),(18459/10000)⟩
def c21 : Cell := ⟨(25/4),(13/2),(12321/100000),(6981/50000),(9097/5000),(18857/10000)⟩
def c22 : Cell := ⟨(13/2),(27/4),(71/625),(12913/100000),(929/500),(481/250)⟩
def c23 : Cell := ⟨(27/4),7,(10473/100000),(11943/100000),(2369/1250),(19609/10000)⟩
def c24 : Cell := ⟨7,(29/4),(1931/20000),(11047/100000),(1931/1000),(9983/5000)⟩
def c25 : Cell := ⟨(29/4),(15/2),(8901/100000),(5109/50000),(2457/1250),(2031/1000)⟩
def c26 : Cell := ⟨(15/2),(31/4),(1641/20000),(2363/25000),(1999/1000),(20643/10000)⟩
def c27 : Cell := ⟨(31/4),8,(3781/50000),(1093/12500),(20313/10000),(10483/5000)⟩
def c28 : Cell := ⟨8,(33/4),(697/10000),(8089/100000),(33/16),(21279/10000)⟩
def c29 : Cell := ⟨(33/4),(17/2),(803/12500),(1871/25000),(1308/625),(10791/5000)⟩
def c30 : Cell := ⟨(17/2),(35/4),(37/625),(1731/25000),(21221/10000),(21877/10000)⟩
def c31 : Cell := ⟨(35/4),9,(341/6250),(6407/100000),(10753/5000),(22163/10000)⟩
def c32 : Cell := ⟨9,(37/4),(1257/25000),(741/12500),(21783/10000),(11221/5000)⟩
def c33 : Cell := ⟨(37/4),(19/2),(4633/100000),(2743/50000),(22053/10000),(11357/5000)⟩
def c34 : Cell := ⟨(19/2),(39/4),(4269/100000),(1269/25000),(4463/2000),(11489/5000)⟩
def c35 : Cell := ⟨(39/4),10,(3933/100000),(2349/50000),(2257/1000),(5809/2500)⟩
def c36 : Cell := ⟨10,(41/4),(3623/100000),(1087/25000),(11409/5000),(23487/10000)⟩
def c37 : Cell := ⟨(41/4),(21/2),(1669/50000),(503/12500),(23061/10000),(23733/10000)⟩
def c38 : Cell := ⟨(21/2),(43/4),(123/4000),(931/25000),(11649/5000),(5993/2500)⟩
def c39 : Cell := ⟨(43/4),11,(177/6250),(3447/100000),(23529/10000),(12103/5000)⟩
def c40 : Cell := ⟨11,(45/4),(2609/100000),(3191/100000),(11877/5000),(4887/2000)⟩
def c41 : Cell := ⟨(45/4),(23/2),(2403/100000),(1477/50000),(959/400),(24659/10000)⟩
def c42 : Cell := ⟨(23/2),(47/4),(2213/100000),(547/20000),(2419/1000),(24879/10000)⟩
def c43 : Cell := ⟨(47/4),12,(1019/50000),(633/25000),(24401/10000),(25093/10000)⟩
def c44 : Cell := ⟨12,(49/4),(1877/100000),(293/12500),(1538/625),(3163/1250)⟩
def c45 : Cell := ⟨(49/4),(25/2),(54/3125),(217/10000),(2481/1000),(2551/1000)⟩
def c46 : Cell := ⟨(25/2),(51/4),(1591/100000),(201/10000),(1563/625),(1607/625)⟩
def c47 : Cell := ⟨(51/4),13,(293/20000),(1861/100000),(12601/5000),(2591/1000)⟩
def c48 : Cell := ⟨13,(53/4),(1349/100000),(1723/100000),(25393/10000),(3263/1250)⟩
def c49 : Cell := ⟨(53/4),(27/2),(621/50000),(399/25000),(25579/10000),(5259/2000)⟩
def c50 : Cell := ⟨(27/2),(55/4),(1143/100000),(739/50000),(25763/10000),(13241/5000)⟩
def c51 : Cell := ⟨(55/4),14,(263/25000),(1369/100000),(12971/5000),(13333/5000)⟩
def c52 : Cell := ⟨14,(57/4),(121/12500),(317/25000),(26119/10000),(26847/10000)⟩
def c53 : Cell := ⟨(57/4),(29/2),(891/100000),(587/50000),(6573/2500),(1689/625)⟩
def c54 : Cell := ⟨(29/2),(59/4),(41/5000),(34/3125),(26463/10000),(27199/10000)⟩
def c55 : Cell := ⟨(59/4),15,(151/20000),(63/6250),(2663/1000),(2737/1000)⟩
def c56 : Cell := ⟨15,(61/4),(139/20000),(467/50000),(5359/2000),(27539/10000)⟩
def c57 : Cell := ⟨(61/4),(31/2),(639/100000),(173/20000),(6739/2500),(5541/2000)⟩
def c58 : Cell := ⟨(31/2),(63/4),(147/25000),(801/100000),(6779/2500),(27869/10000)⟩
def c59 : Cell := ⟨(63/4),16,(541/100000),(743/100000),(3409/1250),(2803/1000)⟩
def c60 : Cell := ⟨16,17,(387/100000),(43/6250),(13713/5000),(573/200)⟩
def c61 : Cell := ⟨17,18,(277/100000),(127/25000),(28019/10000),(14617/5000)⟩
def c62 : Cell := ⟨18,19,(99/50000),(3/800),(14289/5000),(29787/10000)⟩
def c63 : Cell := ⟨19,20,(141/100000),(277/100000),(29107/10000),(3789/1250)⟩
def c64 : Cell := ⟨20,21,(1/1000),(41/20000),(3701/1250),(7703/2500)⟩
def c65 : Cell := ⟨21,22,(71/100000),(19/12500),(6017/2000),(3911/1250)⟩
def c66 : Cell := ⟨22,23,(1/2000),(113/100000),(30539/10000),(1984/625)⟩
def c67 : Cell := ⟨23,24,(7/20000),(21/25000),(30973/10000),(1609/500)⟩
def c68 : Cell := ⟨24,25,(1/4000),(63/100000),(7847/2500),(16299/5000)⟩
def c69 : Cell := ⟨25,26,(17/100000),(47/100000),(15893/5000),(33001/10000)⟩
def c70 : Cell := ⟨26,27,(3/25000),(7/20000),(4021/1250),(8347/2500)⟩
def c71 : Cell := ⟨27,28,(1/12500),(13/50000),(4067/1250),(33761/10000)⟩
def c72 : Cell := ⟨28,29,(1/20000),(1/5000),(32891/10000),(34121/10000)⟩
def c73 : Cell := ⟨29,30,(3/100000),(3/20000),(2077/625),(34469/10000)⟩
def c74 : Cell := ⟨30,31,(1/50000),(3/25000),(33563/10000),(17403/5000)⟩
def c75 : Cell := ⟨31,32,(1/100000),(9/100000),(16941/5000),(8783/2500)⟩
def c76 : Cell := ⟨32,40,0,(7/100000),(34191/10000),(37427/10000)⟩
def c77 : Cell := ⟨40,50,0,(1/50000),(36361/10000),(19863/5000)⟩
def c78 : Cell := ⟨50,75,0,(1/50000),(38527/10000),(43913/10000)⟩
def c79 : Cell := ⟨75,100,0,(1/50000),(42453/10000),(11723/2500)⟩
def c80 : Cell := ⟨100,150,0,(1/50000),(2827/625),(51101/10000)⟩
def c81 : Cell := ⟨150,200,0,(1/50000),(49137/10000),(54097/10000)⟩
-- MID

def low4 (a b l u : ℚ) := min (min (a*l) (a*u)) (min (b*l) (b*u))
lemma low4_le {a b l u : ℚ} {p w : ℝ} (ha : a ≤ p) (hb : p ≤ b) (hl : l ≤ w) (hu : w ≤ u) :
    ((low4 a b l u:ℚ):ℝ) ≤ p*w := by
  simp only [low4,Rat.cast_min,Rat.cast_mul]
  by_cases hw : 0 ≤ w
  · apply (min_le_left ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right ha hw)
    by_cases h : 0 ≤ (a:ℝ)
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hl h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hu (le_of_not_ge h))
  · apply (min_le_right ..).trans
    apply le_trans _ (mul_le_mul_of_nonpos_right hb (le_of_not_ge hw))
    by_cases h : 0 ≤ (b:ℝ)
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hl h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hu (le_of_not_ge h))

noncomputable def integrand (A C t : ℝ) := hor coeff (exp (-t/A)) * (log t ^ 2 + C)
lemma hor_cont (cs : List ℚ) : Continuous (hor cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)
lemma integrable389 (A C : ℝ) {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    IntervalIntegrable (integrand A C) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hy]
  apply ((hor_cont coeff).comp (Real.continuous_exp.comp (continuous_neg.div_const A))).continuousOn.mul
  apply ContinuousOn.add _ continuousOn_const
  apply ContinuousOn.pow
  exact Real.continuousOn_log.mono (fun t ht => by simp only [mem_compl_iff,mem_singleton_iff]; linarith [ht.1])

def area (c : Cell) := (c.y-c.x) * low4 (bounds c.ql c.qu coeff).1 (bounds c.ql c.qu coeff).2
  (c.ll^2-2) (c.lu^2)
lemma integrate_cell (c : Cell) (hc : OK c) {A C : ℝ} (ha : 313/100 ≤ A) (hb : A ≤ 315/100)
    (hC : -2 ≤ C) (hC' : C ≤ 0) :
    (area c:ℝ) ≤ ∫ t in (c.x:ℝ)..(c.y:ℝ), integrand A C t := by
  have xy : (c.x:ℝ) ≤ c.y := by exact_mod_cast hc.2.1
  have x1 : (1:ℝ) ≤ c.x := by exact_mod_cast hc.1
  let v := low4 (bounds c.ql c.qu coeff).1 (bounds c.ql c.qu coeff).2 (c.ll^2-2) (c.lu^2)
  have h := intervalIntegral.integral_mono_on (μ := volume) xy (intervalIntegrable_const (c := (v:ℝ))) (integrable389 A C x1 xy) (fun t ht => by
    obtain ⟨⟨ql,qu⟩,ll,lu⟩ := cell_mem c hc ha hb ht.1 ht.2
    have l0 : (0:ℝ) ≤ c.ll := by exact_mod_cast hc.2.2.2.1
    have ⟨pl,pu⟩ := hor_mem (exp_pos _).le ql qu coeff
    apply low4_le pl pu
    · push_cast
      nlinarith [mul_self_le_mul_self l0 ll]
    · push_cast
      nlinarith [mul_self_le_mul_self (l0.trans ll) lu])
  simpa [area, v, intervalIntegral.integral_const, smul_eq_mul] using h

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem check0 : OK c0 ∧ ((-1/80) : ℚ) ≤ area c0 := by decide +kernel
private theorem check1 : OK c1 ∧ ((-77/2500) : ℚ) ≤ area c1 := by decide +kernel
private theorem check2 : OK c2 ∧ ((-429/10000) : ℚ) ≤ area c2 := by decide +kernel
private theorem check3 : OK c3 ∧ ((-473/10000) : ℚ) ≤ area c3 := by decide +kernel
private theorem check4 : OK c4 ∧ ((-449/10000) : ℚ) ≤ area c4 := by decide +kernel
private theorem check5 : OK c5 ∧ ((-377/10000) : ℚ) ≤ area c5 := by decide +kernel
private theorem check6 : OK c6 ∧ ((-17/625) : ℚ) ≤ area c6 := by decide +kernel
private theorem check7 : OK c7 ∧ ((-3/200) : ℚ) ≤ area c7 := by decide +kernel
private theorem check8 : OK c8 ∧ ((-21/2500) : ℚ) ≤ area c8 := by decide +kernel
private theorem check9 : OK c9 ∧ ((-21/2000) : ℚ) ≤ area c9 := by decide +kernel
private theorem check10 : OK c10 ∧ ((-97/10000) : ℚ) ≤ area c10 := by decide +kernel
private theorem check11 : OK c11 ∧ ((-17/2500) : ℚ) ≤ area c11 := by decide +kernel
private theorem check12 : OK c12 ∧ ((-7/2500) : ℚ) ≤ area c12 := by decide +kernel
private theorem check13 : OK c13 ∧ ((7/5000) : ℚ) ≤ area c13 := by decide +kernel
private theorem check14 : OK c14 ∧ ((53/10000) : ℚ) ≤ area c14 := by decide +kernel
private theorem check15 : OK c15 ∧ ((93/10000) : ℚ) ≤ area c15 := by decide +kernel
private theorem check16 : OK c16 ∧ ((33/2500) : ℚ) ≤ area c16 := by decide +kernel
private theorem check17 : OK c17 ∧ ((21/1250) : ℚ) ≤ area c17 := by decide +kernel
private theorem check18 : OK c18 ∧ ((201/10000) : ℚ) ≤ area c18 := by decide +kernel
private theorem check19 : OK c19 ∧ ((23/1000) : ℚ) ≤ area c19 := by decide +kernel
private theorem check20 : OK c20 ∧ ((51/2000) : ℚ) ≤ area c20 := by decide +kernel
private theorem check21 : OK c21 ∧ ((69/2500) : ℚ) ≤ area c21 := by decide +kernel
private theorem check22 : OK c22 ∧ ((293/10000) : ℚ) ≤ area c22 := by decide +kernel
private theorem check23 : OK c23 ∧ ((153/5000) : ℚ) ≤ area c23 := by decide +kernel
private theorem check24 : OK c24 ∧ ((63/2000) : ℚ) ≤ area c24 := by decide +kernel
private theorem check25 : OK c25 ∧ ((321/10000) : ℚ) ≤ area c25 := by decide +kernel
private theorem check26 : OK c26 ∧ ((13/400) : ℚ) ≤ area c26 := by decide +kernel
private theorem check27 : OK c27 ∧ ((13/400) : ℚ) ≤ area c27 := by decide +kernel
private theorem check28 : OK c28 ∧ ((81/2500) : ℚ) ≤ area c28 := by decide +kernel
private theorem check29 : OK c29 ∧ ((4/125) : ℚ) ≤ area c29 := by decide +kernel
private theorem check30 : OK c30 ∧ ((63/2000) : ℚ) ≤ area c30 := by decide +kernel
private theorem check31 : OK c31 ∧ ((309/10000) : ℚ) ≤ area c31 := by decide +kernel
private theorem check32 : OK c32 ∧ ((301/10000) : ℚ) ≤ area c32 := by decide +kernel
private theorem check33 : OK c33 ∧ ((293/10000) : ℚ) ≤ area c33 := by decide +kernel
private theorem check34 : OK c34 ∧ ((71/2500) : ℚ) ≤ area c34 := by decide +kernel
private theorem check35 : OK c35 ∧ ((137/5000) : ℚ) ≤ area c35 := by decide +kernel
private theorem check36 : OK c36 ∧ ((33/1250) : ℚ) ≤ area c36 := by decide +kernel
private theorem check37 : OK c37 ∧ ((253/10000) : ℚ) ≤ area c37 := by decide +kernel
private theorem check38 : OK c38 ∧ ((243/10000) : ℚ) ≤ area c38 := by decide +kernel
private theorem check39 : OK c39 ∧ ((29/1250) : ℚ) ≤ area c39 := by decide +kernel
private theorem check40 : OK c40 ∧ ((221/10000) : ℚ) ≤ area c40 := by decide +kernel
private theorem check41 : OK c41 ∧ ((211/10000) : ℚ) ≤ area c41 := by decide +kernel
private theorem check42 : OK c42 ∧ ((201/10000) : ℚ) ≤ area c42 := by decide +kernel
private theorem check43 : OK c43 ∧ ((191/10000) : ℚ) ≤ area c43 := by decide +kernel
private theorem check44 : OK c44 ∧ ((181/10000) : ℚ) ≤ area c44 := by decide +kernel
private theorem check45 : OK c45 ∧ ((171/10000) : ℚ) ≤ area c45 := by decide +kernel
private theorem check46 : OK c46 ∧ ((81/5000) : ℚ) ≤ area c46 := by decide +kernel
private theorem check47 : OK c47 ∧ ((153/10000) : ℚ) ≤ area c47 := by decide +kernel
private theorem check48 : OK c48 ∧ ((9/625) : ℚ) ≤ area c48 := by decide +kernel
private theorem check49 : OK c49 ∧ ((17/1250) : ℚ) ≤ area c49 := by decide +kernel
private theorem check50 : OK c50 ∧ ((8/625) : ℚ) ≤ area c50 := by decide +kernel
private theorem check51 : OK c51 ∧ ((3/250) : ℚ) ≤ area c51 := by decide +kernel
private theorem check52 : OK c52 ∧ ((113/10000) : ℚ) ≤ area c52 := by decide +kernel
private theorem check53 : OK c53 ∧ ((53/5000) : ℚ) ≤ area c53 := by decide +kernel
private theorem check54 : OK c54 ∧ ((1/100) : ℚ) ≤ area c54 := by decide +kernel
private theorem check55 : OK c55 ∧ ((47/5000) : ℚ) ≤ area c55 := by decide +kernel
private theorem check56 : OK c56 ∧ ((11/1250) : ℚ) ≤ area c56 := by decide +kernel
private theorem check57 : OK c57 ∧ ((41/5000) : ℚ) ≤ area c57 := by decide +kernel
private theorem check58 : OK c58 ∧ ((77/10000) : ℚ) ≤ area c58 := by decide +kernel
private theorem check59 : OK c59 ∧ ((9/1250) : ℚ) ≤ area c59 := by decide +kernel
private theorem check60 : OK c60 ∧ ((21/1000) : ℚ) ≤ area c60 := by decide +kernel
private theorem check61 : OK c61 ∧ ((2/125) : ℚ) ≤ area c61 := by decide +kernel
private theorem check62 : OK c62 ∧ ((121/10000) : ℚ) ≤ area c62 := by decide +kernel
private theorem check63 : OK c63 ∧ ((9/1000) : ℚ) ≤ area c63 := by decide +kernel
private theorem check64 : OK c64 ∧ ((67/10000) : ℚ) ≤ area c64 := by decide +kernel
private theorem check65 : OK c65 ∧ ((49/10000) : ℚ) ≤ area c65 := by decide +kernel
private theorem check66 : OK c66 ∧ ((9/2500) : ℚ) ≤ area c66 := by decide +kernel
private theorem check67 : OK c67 ∧ ((13/5000) : ℚ) ≤ area c67 := by decide +kernel
private theorem check68 : OK c68 ∧ ((19/10000) : ℚ) ≤ area c68 := by decide +kernel
private theorem check69 : OK c69 ∧ ((13/10000) : ℚ) ≤ area c69 := by decide +kernel
private theorem check70 : OK c70 ∧ ((1/1000) : ℚ) ≤ area c70 := by decide +kernel
private theorem check71 : OK c71 ∧ ((3/5000) : ℚ) ≤ area c71 := by decide +kernel
private theorem check72 : OK c72 ∧ ((1/2500) : ℚ) ≤ area c72 := by decide +kernel
private theorem check73 : OK c73 ∧ ((1/5000) : ℚ) ≤ area c73 := by decide +kernel
private theorem check74 : OK c74 ∧ ((1/10000) : ℚ) ≤ area c74 := by decide +kernel
private theorem check75 : OK c75 ∧ (0 : ℚ) ≤ area c75 := by decide +kernel
private theorem check76 : OK c76 ∧ (0 : ℚ) ≤ area c76 := by decide +kernel
private theorem check77 : OK c77 ∧ (0 : ℚ) ≤ area c77 := by decide +kernel
private theorem check78 : OK c78 ∧ (0 : ℚ) ≤ area c78 := by decide +kernel
private theorem check79 : OK c79 ∧ (0 : ℚ) ≤ area c79 := by decide +kernel
private theorem check80 : OK c80 ∧ (0 : ℚ) ≤ area c80 := by decide +kernel
private theorem check81 : OK c81 ∧ (0 : ℚ) ≤ area c81 := by decide +kernel

theorem finite_lower {A C : ℝ} (ha : 313/100 ≤ A) (hb : A ≤ 315/100)
    (hC : -2 ≤ C) (hC' : C ≤ 0) :
    (7/10 : ℝ) ≤ ∫ t in (1:ℝ)..200, integrand A C t := by
  let I (t : ℝ) := ∫ s in (1:ℝ)..t, integrand A C s
  have step (c : Cell) (b : ℚ) (h : OK c ∧ b ≤ area c) :
      (b:ℝ) ≤ I c.y - I c.x := by
    have x1 : (1:ℝ) ≤ c.x := by exact_mod_cast h.1.1
    have xy : (c.x:ℝ) ≤ c.y := by exact_mod_cast h.1.2.1
    have eqn := intervalIntegral.integral_add_adjacent_intervals
      (integrable389 A C (by norm_num : (1:ℝ) ≤ 1) x1) (integrable389 A C x1 xy)
    have hh := (show (b:ℝ) ≤ (area c:ℝ) by exact_mod_cast h.2).trans (integrate_cell c h.1 ha hb hC hC')
    dsimp [I]
    linarith
  have s0 : ((-1/80):ℝ) ≤ I (5/4) - I 1 := by simpa only [c0, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check0
  have s1 : ((-77/2500):ℝ) ≤ I (3/2) - I (5/4) := by simpa only [c1, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check1
  have s2 : ((-429/10000):ℝ) ≤ I (7/4) - I (3/2) := by simpa only [c2, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check2
  have s3 : ((-473/10000):ℝ) ≤ I 2 - I (7/4) := by simpa only [c3, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check3
  have s4 : ((-449/10000):ℝ) ≤ I (9/4) - I 2 := by simpa only [c4, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check4
  have s5 : ((-377/10000):ℝ) ≤ I (5/2) - I (9/4) := by simpa only [c5, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check5
  have s6 : ((-17/625):ℝ) ≤ I (11/4) - I (5/2) := by simpa only [c6, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check6
  have s7 : ((-3/200):ℝ) ≤ I 3 - I (11/4) := by simpa only [c7, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check7
  have s8 : ((-21/2500):ℝ) ≤ I (13/4) - I 3 := by simpa only [c8, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check8
  have s9 : ((-21/2000):ℝ) ≤ I (7/2) - I (13/4) := by simpa only [c9, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check9
  have s10 : ((-97/10000):ℝ) ≤ I (15/4) - I (7/2) := by simpa only [c10, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check10
  have s11 : ((-17/2500):ℝ) ≤ I 4 - I (15/4) := by simpa only [c11, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check11
  have s12 : ((-7/2500):ℝ) ≤ I (17/4) - I 4 := by simpa only [c12, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check12
  have s13 : ((7/5000):ℝ) ≤ I (9/2) - I (17/4) := by simpa only [c13, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check13
  have s14 : ((53/10000):ℝ) ≤ I (19/4) - I (9/2) := by simpa only [c14, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check14
  have s15 : ((93/10000):ℝ) ≤ I 5 - I (19/4) := by simpa only [c15, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check15
  have s16 : ((33/2500):ℝ) ≤ I (21/4) - I 5 := by simpa only [c16, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check16
  have s17 : ((21/1250):ℝ) ≤ I (11/2) - I (21/4) := by simpa only [c17, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check17
  have s18 : ((201/10000):ℝ) ≤ I (23/4) - I (11/2) := by simpa only [c18, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check18
  have s19 : ((23/1000):ℝ) ≤ I 6 - I (23/4) := by simpa only [c19, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check19
  have s20 : ((51/2000):ℝ) ≤ I (25/4) - I 6 := by simpa only [c20, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check20
  have s21 : ((69/2500):ℝ) ≤ I (13/2) - I (25/4) := by simpa only [c21, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check21
  have s22 : ((293/10000):ℝ) ≤ I (27/4) - I (13/2) := by simpa only [c22, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check22
  have s23 : ((153/5000):ℝ) ≤ I 7 - I (27/4) := by simpa only [c23, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check23
  have s24 : ((63/2000):ℝ) ≤ I (29/4) - I 7 := by simpa only [c24, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check24
  have s25 : ((321/10000):ℝ) ≤ I (15/2) - I (29/4) := by simpa only [c25, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check25
  have s26 : ((13/400):ℝ) ≤ I (31/4) - I (15/2) := by simpa only [c26, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check26
  have s27 : ((13/400):ℝ) ≤ I 8 - I (31/4) := by simpa only [c27, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check27
  have s28 : ((81/2500):ℝ) ≤ I (33/4) - I 8 := by simpa only [c28, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check28
  have s29 : ((4/125):ℝ) ≤ I (17/2) - I (33/4) := by simpa only [c29, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check29
  have s30 : ((63/2000):ℝ) ≤ I (35/4) - I (17/2) := by simpa only [c30, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check30
  have s31 : ((309/10000):ℝ) ≤ I 9 - I (35/4) := by simpa only [c31, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check31
  have s32 : ((301/10000):ℝ) ≤ I (37/4) - I 9 := by simpa only [c32, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check32
  have s33 : ((293/10000):ℝ) ≤ I (19/2) - I (37/4) := by simpa only [c33, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check33
  have s34 : ((71/2500):ℝ) ≤ I (39/4) - I (19/2) := by simpa only [c34, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check34
  have s35 : ((137/5000):ℝ) ≤ I 10 - I (39/4) := by simpa only [c35, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check35
  have s36 : ((33/1250):ℝ) ≤ I (41/4) - I 10 := by simpa only [c36, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check36
  have s37 : ((253/10000):ℝ) ≤ I (21/2) - I (41/4) := by simpa only [c37, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check37
  have s38 : ((243/10000):ℝ) ≤ I (43/4) - I (21/2) := by simpa only [c38, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check38
  have s39 : ((29/1250):ℝ) ≤ I 11 - I (43/4) := by simpa only [c39, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check39
  have s40 : ((221/10000):ℝ) ≤ I (45/4) - I 11 := by simpa only [c40, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check40
  have s41 : ((211/10000):ℝ) ≤ I (23/2) - I (45/4) := by simpa only [c41, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check41
  have s42 : ((201/10000):ℝ) ≤ I (47/4) - I (23/2) := by simpa only [c42, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check42
  have s43 : ((191/10000):ℝ) ≤ I 12 - I (47/4) := by simpa only [c43, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check43
  have s44 : ((181/10000):ℝ) ≤ I (49/4) - I 12 := by simpa only [c44, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check44
  have s45 : ((171/10000):ℝ) ≤ I (25/2) - I (49/4) := by simpa only [c45, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check45
  have s46 : ((81/5000):ℝ) ≤ I (51/4) - I (25/2) := by simpa only [c46, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check46
  have s47 : ((153/10000):ℝ) ≤ I 13 - I (51/4) := by simpa only [c47, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check47
  have s48 : ((9/625):ℝ) ≤ I (53/4) - I 13 := by simpa only [c48, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check48
  have s49 : ((17/1250):ℝ) ≤ I (27/2) - I (53/4) := by simpa only [c49, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check49
  have s50 : ((8/625):ℝ) ≤ I (55/4) - I (27/2) := by simpa only [c50, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check50
  have s51 : ((3/250):ℝ) ≤ I 14 - I (55/4) := by simpa only [c51, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check51
  have s52 : ((113/10000):ℝ) ≤ I (57/4) - I 14 := by simpa only [c52, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check52
  have s53 : ((53/5000):ℝ) ≤ I (29/2) - I (57/4) := by simpa only [c53, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check53
  have s54 : ((1/100):ℝ) ≤ I (59/4) - I (29/2) := by simpa only [c54, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check54
  have s55 : ((47/5000):ℝ) ≤ I 15 - I (59/4) := by simpa only [c55, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check55
  have s56 : ((11/1250):ℝ) ≤ I (61/4) - I 15 := by simpa only [c56, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check56
  have s57 : ((41/5000):ℝ) ≤ I (31/2) - I (61/4) := by simpa only [c57, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check57
  have s58 : ((77/10000):ℝ) ≤ I (63/4) - I (31/2) := by simpa only [c58, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check58
  have s59 : ((9/1250):ℝ) ≤ I 16 - I (63/4) := by simpa only [c59, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check59
  have s60 : ((21/1000):ℝ) ≤ I 17 - I 16 := by simpa only [c60, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check60
  have s61 : ((2/125):ℝ) ≤ I 18 - I 17 := by simpa only [c61, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check61
  have s62 : ((121/10000):ℝ) ≤ I 19 - I 18 := by simpa only [c62, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check62
  have s63 : ((9/1000):ℝ) ≤ I 20 - I 19 := by simpa only [c63, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check63
  have s64 : ((67/10000):ℝ) ≤ I 21 - I 20 := by simpa only [c64, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check64
  have s65 : ((49/10000):ℝ) ≤ I 22 - I 21 := by simpa only [c65, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check65
  have s66 : ((9/2500):ℝ) ≤ I 23 - I 22 := by simpa only [c66, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check66
  have s67 : ((13/5000):ℝ) ≤ I 24 - I 23 := by simpa only [c67, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check67
  have s68 : ((19/10000):ℝ) ≤ I 25 - I 24 := by simpa only [c68, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check68
  have s69 : ((13/10000):ℝ) ≤ I 26 - I 25 := by simpa only [c69, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check69
  have s70 : ((1/1000):ℝ) ≤ I 27 - I 26 := by simpa only [c70, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check70
  have s71 : ((3/5000):ℝ) ≤ I 28 - I 27 := by simpa only [c71, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check71
  have s72 : ((1/2500):ℝ) ≤ I 29 - I 28 := by simpa only [c72, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check72
  have s73 : ((1/5000):ℝ) ≤ I 30 - I 29 := by simpa only [c73, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check73
  have s74 : ((1/10000):ℝ) ≤ I 31 - I 30 := by simpa only [c74, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check74
  have s75 : (0:ℝ) ≤ I 32 - I 31 := by simpa only [c75, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check75
  have s76 : (0:ℝ) ≤ I 40 - I 32 := by simpa only [c76, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check76
  have s77 : (0:ℝ) ≤ I 50 - I 40 := by simpa only [c77, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check77
  have s78 : (0:ℝ) ≤ I 75 - I 50 := by simpa only [c78, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check78
  have s79 : (0:ℝ) ≤ I 100 - I 75 := by simpa only [c79, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check79
  have s80 : (0:ℝ) ≤ I 150 - I 100 := by simpa only [c80, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check80
  have s81 : (0:ℝ) ≤ I 200 - I 150 := by simpa only [c81, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using step _ _ check81
  change _ ≤ I 200
  have h1 : I 1 = 0 := by simp [I]
  linarith only [h1,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81]
noncomputable def scale389 := Real.sqrt 389 / (2 * Real.pi)
noncomputable def gamma389 := (Real.log scale389 - Real.eulerMascheroniConstant)^2 - Real.pi^2/6

theorem finite389_positive :
    (35/100 : ℝ) ≤ (2/scale389) * ∫ t in (1:ℝ)..200, integrand scale389 gamma389 t := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 389)
  have sqrt0 := Real.sqrt_nonneg 389
  have hp := Real.pi_gt_d4
  have hp' := Real.pi_lt_d4
  have ha : 313/100 ≤ scale389 := by
    unfold scale389
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  have hb : scale389 ≤ 315/100 := by
    unfold scale389
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hl : 0 ≤ Real.log scale389 := Real.log_nonneg (by linarith)
  have hu : Real.log scale389 ≤ 3/2 := by
    apply (Real.log_le_iff_le_exp (by linarith)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (3/2:ℝ)) 3
    norm_num [Finset.sum_range_succ] at h
    linarith
  have e1 := Real.one_half_lt_eulerMascheroniConstant
  have e2 := Real.eulerMascheroniConstant_lt_two_thirds
  have hC : -2 ≤ gamma389 := by
    unfold gamma389
    nlinarith [sq_nonneg (log scale389-eulerMascheroniConstant), mul_self_le_mul_self Real.pi_pos.le hp'.le]
  have hC' : gamma389 ≤ 0 := by
    unfold gamma389
    have := sq_le_sq' (by linarith : -(1:ℝ) ≤ log scale389-eulerMascheroniConstant)
      (by linarith : log scale389-eulerMascheroniConstant ≤ 1)
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le]
  have h := finite_lower ha hb hC hC'
  have hs : (1/2:ℝ) ≤ 2/scale389 := (le_div_iff₀ (by linarith)).2 (by linarith)
  exact (by norm_num : (35/100:ℝ) ≤ 1/2*(7/10)).trans (mul_le_mul hs h (by norm_num) (by linarith))

#print axioms finite389_positive
/-- Count the affine solutions to y²+y=x³+x²−2x modulo p. -/
def pointTrace (p : ℕ) : ℤ :=
  (p:ℤ) - ((List.range p).map fun x => ((List.range p).countP fun y =>
    (y*y+y+2*x) % p == (x^3+x^2) % p : ℕ)).sum

/-- The good-prime Hecke recurrence; all indices here are smaller than 389. -/
def rebuild (n : ℕ) : List ℤ :=
  match n with
  | 0 => [0]
  | 1 => [0,1]
  | k+2 =>
    let prev := rebuild (k+1)
    let p := (k+2).minFac
    let m := (k+2)/p
    prev ++ [if p == k+2 then pointTrace p else
      prev[p]! * prev[m]! - (if m % p == 0 then (p:ℤ)*prev[m/p]! else 0)]

theorem coefficient_table : (rebuild 100).map (fun z => (z:ℚ)) = coeff := by decide +kernel

#print axioms coefficient_table
end Finite389
