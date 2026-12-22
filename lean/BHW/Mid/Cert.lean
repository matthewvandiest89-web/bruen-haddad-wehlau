import BHW.Mid.Check

/-! # The certificates and the check that they are negative on all caps

For every type `t < 11` the matrices `LF`, `LL` are stored as lists of columns.  A column with entries
`x_i` is packed as `C = Σ x_i Y^i` and `D = Σ x_i Y^(19 i)`; then `Σ C·D` over the columns is the packed
Gram matrix, with entry `(i, j)` at position `i + 19 j`. -/

namespace BHW

structure Cell where
  pa : ℕ
  pb : ℕ
  LF : List (List (List ℤ))
  LL : List (List (List ℤ))
  LM : List (List ℤ)
  m : List ℤ
  y0 : ℤ
  y1 : ℤ
  u : ℤ
  v : ℤ

/-- Entry `(i, j)` of the Gram matrix of a list of columns. -/
def gram (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.map fun c => c.getD i 0 * c.getD j 0).sum

/-- Weight of a pair of flags. -/
def wt (C : Cell) (p : ℤ) (t i j : ℕ) : ℤ :=
  1000 * gram (C.LF.getD t []) i j + (2000 - 32 * p) * gram (C.LL.getD t []) i j +
    (8 * p - 1000) * (gram (C.LL.getD t []) i i + gram (C.LL.getD t []) j j)

/-- Coefficient of the size of the third slice. -/
def gt (C : Cell) (t i j : ℕ) : ℤ := 1000 * gram (C.LL.getD t []) i j

def OFF : ℕ := 2 ^ 80
def Y1 : ℤ := 2 ^ 81
def Y2 : ℤ := 2 ^ 1539

def pk (Y : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + Y * pk Y l

/-- The packed Gram matrix. -/
def pg : List (List ℤ) → ℤ
  | [] => 0
  | c :: L => pk Y1 c * pk Y2 c + pg L

/-- The packed diagonal. -/
def pd (Y : ℤ) : List (List ℤ) → ℤ
  | [] => 0
  | c :: L => pk Y (c.map fun x => x * x) + pd Y L

def ones : List ℤ := List.replicate 19 1

/-- The packed weights of the type with columns `F`, `G`. -/
def tabW (F G : List (List ℤ)) (p : ℤ) : ℕ :=
  (OFF * (pk Y1 ones * pk Y2 ones) + 1000 * pg F + (2000 - 32 * p) * pg G +
    (8 * p - 1000) * (pd Y1 G * pk Y2 ones + pk Y1 ones * pd Y2 G)).toNat

def tabG (G : List (List ℤ)) : ℕ := (OFF * (pk Y1 ones * pk Y2 ones) + 1000 * pg G).toNat

/-- At most 19 columns, of length at most 19, with entries of at most 25 bits. -/
def okL (L : List (List (List ℤ))) : Bool := L.all fun L => Nat.ble L.length 19 &&
  L.all fun c => Nat.ble c.length 19 && c.all fun x => Nat.ble x.natAbs (2 ^ 25)

def look (T : List ℕ) (x : ℕ) : ℕ := (T.getD (x / 361) 0) >>> (81 * (x % 361)) % 2 ^ 81

def pairSum (T G : List ℕ) : List ℕ → ℕ → ℕ
  | [], s => s
  | e :: l, s => pairSum T G l (s + eA e * look T (eP e) + eB e * look G (eP e))

/-- The part of the certificate that does not come from pairs of flags. -/
def rest (C : Cell) (p : ℤ) (z : List ℕ) : ℤ :=
  let q (i : ℕ) : ℤ := match i with
    | 0 => 2222080 * z.getD 0 0
    | 1 => 0
    | 2 => 14336 * z.getD 1 0
    | 3 => 1280 * z.getD 2 0
    | 4 => 160 * z.getD 3 0
    | _ => 35 * z.getD 4 0
  let f (s : ℕ) : ℤ := C.m.getD s 0 * (8000 * q (s + 1) + (8 * p - 1000) * q s)
  f 0 + f 1 + f 2 + f 3 + f 4 + 1000 * z.getD 0 0 * (C.y0 + C.y1 * p) + C.u + C.v * p

def neg1 (C : Cell) (p : ℤ) (T G : List ℕ) (P : ℕ) (z : List ℕ) : Bool :=
  let l := unp 400 P
  decide ((pairSum T G l 0 : ℤ) + rest C p z < OFF * tots l 0)

/-- The certificate of the cell is negative at both ends for all caps in the list. -/
def chk3 (C : Cell) (Ta Tb G : List ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | (P, z) :: l => neg1 C C.pa Ta G P z && neg1 C C.pb Tb G P z && chk3 C Ta Tb G l

def tabs (f : ℕ → ℕ) : List ℕ := (List.range 11).map f

/-- All checks for the certificate `C` and the caps in the list. -/
def chkC (C : Cell) (l : List (ℕ × List ℕ)) : Bool :=
  chk3 C (tabs fun t => tabW (C.LF.getD t []) (C.LL.getD t []) C.pa)
    (tabs fun t => tabW (C.LF.getD t []) (C.LL.getD t []) C.pb) (tabs fun t => tabG (C.LL.getD t [])) l

end BHW
