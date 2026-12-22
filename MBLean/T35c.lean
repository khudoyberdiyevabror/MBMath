import MBLean.T35a
/-! # Proposition 41: kernel checks on the 444 quadruples for `N(ℂ⁴)`. -/
set_option linter.all false
namespace MBLean
namespace C4
def f3 (T : Code × Code × Code × Code) : Bool :=
  valid4 T.1 T.2.1 T.2.2.1 T.2.2.2 && V.contains T.1 && V.contains T.2.1 && V.contains T.2.2.1 &&
    V.contains T.2.2.2 && decide (key T.1 < key T.2.1) && decide (key T.2.1 < key T.2.2.1) &&
    decide (key T.2.2.1 < key T.2.2.2)
theorem stepV {l : List (Code × Code × Code × Code)} (k n : ℕ) (h1 : ((l.drop k).take n).all f3 = true)
    (h2 : (l.drop (k + n)).all f3 = true) : (l.drop k).all f3 = true := by
  rw [← List.take_append_drop n (l.drop k), List.all_append, h1, List.drop_drop]
  simpa [add_comm] using h2
theorem q0 : ((VL4.drop 0).take 37).all f3 = true := by decide +kernel
theorem q1 : ((VL4.drop 37).take 37).all f3 = true := by decide +kernel
theorem q2 : ((VL4.drop 74).take 37).all f3 = true := by decide +kernel
theorem q3 : ((VL4.drop 111).take 37).all f3 = true := by decide +kernel
theorem q4 : ((VL4.drop 148).take 37).all f3 = true := by decide +kernel
theorem q5 : ((VL4.drop 185).take 37).all f3 = true := by decide +kernel
theorem q6 : ((VL4.drop 222).take 37).all f3 = true := by decide +kernel
theorem q7 : ((VL4.drop 259).take 37).all f3 = true := by decide +kernel
theorem q8 : ((VL4.drop 296).take 37).all f3 = true := by decide +kernel
theorem q9 : ((VL4.drop 333).take 37).all f3 = true := by decide +kernel
theorem q10 : ((VL4.drop 370).take 37).all f3 = true := by decide +kernel
theorem q11 : ((VL4.drop 407).take 37).all f3 = true := by decide +kernel
theorem d444 : (VL4.drop 444).all f3 = true := by decide +kernel
theorem d407 : (VL4.drop 407).all f3 = true := stepV 407 37 q11 d444
theorem d370 : (VL4.drop 370).all f3 = true := stepV 370 37 q10 d407
theorem d333 : (VL4.drop 333).all f3 = true := stepV 333 37 q9 d370
theorem d296 : (VL4.drop 296).all f3 = true := stepV 296 37 q8 d333
theorem d259 : (VL4.drop 259).all f3 = true := stepV 259 37 q7 d296
theorem d222 : (VL4.drop 222).all f3 = true := stepV 222 37 q6 d259
theorem d185 : (VL4.drop 185).all f3 = true := stepV 185 37 q5 d222
theorem d148 : (VL4.drop 148).all f3 = true := stepV 148 37 q4 d185
theorem d111 : (VL4.drop 111).all f3 = true := stepV 111 37 q3 d148
theorem d74 : (VL4.drop 74).all f3 = true := stepV 74 37 q2 d111
theorem d37 : (VL4.drop 37).all f3 = true := stepV 37 37 q1 d74
theorem K3 : VL4.all f3 = true := by simpa using stepV 0 37 q0 d37
def lexkey (T : Code × Code × Code × Code) : ℕ :=
  ((key T.1 * 28561 + key T.2.1) * 28561 + key T.2.2.1) * 28561 + key T.2.2.2
theorem K4 : VL4.IsChain (fun T T' => lexkey T < lexkey T') := by decide +kernel
theorem K5 : VL4.length = 444 := by decide +kernel
end C4
end MBLean
