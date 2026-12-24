import Shepp.Exponents.LeafSmall
import Shepp.Exponents.TablesCos
import Shepp.Exponents.Tables

/-!
# Cells: the functions that the kernel evaluates

A certificate for one of the ranges is a list of rows; a row is a list of cells `(s, a)` with parameters
`c, d, w` of the comparison function and a tree of bisections. `rowOK` checks one row.
-/

namespace Shepp.Eval

/-- Table lookup. -/
def lk (T i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 24 i)) 16777216

/-- Upper bound of `1 + cos (w x)` for `x0 ≤ x ≤ x1`. -/
def cosC (w x0 x1 : ℕ) : ℕ := cosC' (Nat.div (Nat.mul w (Nat.add x0 x1)) 8589934592)
where
  cosC' (i : ℕ) : ℕ := bif Nat.ble i 4096 then
    Nat.add (lk Tab.cosT i) (mxx (Nat.sub (mulU w x1) (Nat.mul i 4096)) (Nat.sub (Nat.mul i 4096) (mulL w x0)))
    else 2097152

/-! ### Bounds of `h` -/

/-- Crude upper bound; `U` is a bound of the mean divided by the norm, `K` of the density times the norm. -/
def hiC (U K s0 s1 t : ℕ) : ℕ := hiC' (mulU U s1)
where
  hiC' (A : ℕ) : ℕ := mn (mn A (Nat.sub (Nat.add A (divU (mulU K (mulU t t)) s0)) t))
    (bif Nat.ble 262144 t then hiC'' (mulU s1 s1) else A)
  hiC'' (q : ℕ) : ℕ := mn (divU q (Nat.mul 12 t))
    (divU (Nat.mul 9 (mulU q q)) (Nat.mul 256 (mulL t (mulL t t))))

def loC (s0 t : ℕ) : ℕ := Nat.sub (mulL 471859 s0) t

/-- Lower bound if one entry is at least half the norm. -/
def loD (K s0 t : ℕ) : ℕ := mxx (Nat.sub (mulL 474795 s0) t) (loD' (Nat.sub (divL s0 (Nat.mul 2 K)) t))
where
  loD' (z : ℕ) : ℕ := mulL K (divL (mulL z z) s0)

/-- Bounds from the normal law. -/
def hiN (s1 t : ℕ) : ℕ := mulU s1 (lk Tab.etaHiT (mn 3072 (Nat.div (Nat.mul t 1024) s1)))

def loN (s0 t : ℕ) : ℕ := loN' (Nat.add (Nat.div (Nat.mul t 1024) s0) 1)
where
  loN' (i : ℕ) : ℕ := bif Nat.ble i 3072 then mulL s0 (lk Tab.etaLoT i) else 0

/-! ### The six kinds of cells -/

/-- Bounds of `gauss t` and of the normal distribution function. -/
def ix (t : ℕ) : ℕ := mn 3072 (Nat.div t 1024)

def phiU (t : ℕ) : ℕ := bif Nat.ble 3145728 t then 524288 else lk Tab.phiHiT (Nat.add (Nat.div t 1024) 1)

/-- Density bound if all magnitudes are small. -/
def dA (a1 t : ℕ) : ℕ := Nat.add (lk Tab.gaussT (ix t)) (mulU 146801 (mulU a1 a1))

/-- Density bound if all magnitudes but the largest are small. -/
def dB (a0 a1 b1 t : ℕ) : ℕ :=
  Nat.add (divU (bif Nat.ble t 0 then dB' a0 else dB' a1) (Nat.mul 2 a0)) (mulU 146801 (mulU b1 b1))
where
  dB' (e : ℕ) : ℕ := bif Nat.ble e t then Nat.sub (phiU (Nat.add t e)) (lk Tab.phiLoT (ix (Nat.sub t e)))
    else Nat.add (phiU (Nat.add t e)) (phiU (Nat.sub e t))

/-- The check of one box for a cell of the given kind. -/
def leafK (kind K c d w s0 s1 a0 a1 x0 x1 : ℕ) : Bool :=
  Nat.ble 131072 s0 && (Nat.ble 1048576 a0 && match kind with
  | 1 => leaf (hiC 606077 K s0 s1) (loC s0) 0 0 (hiC 606077 K s0 s1 1048576) K c d (cosC w x0 x1) s0 s1 a0 a1 x0 x1
  | 2 => leaf (hiN s1) (loN s0) (Nat.add (divU 94372 (mulL s0 s0)) 1)
      (Nat.add (divU 146801 (mulL s0 (mulL s0 s0))) 1) s1 K c d (cosC w x0 x1) s0 s1 a0 a1 x0 x1
  | 3 => leaf (hiN s1) (loN s0) 26215 (Nat.add (divU 39322 s0) 1) s1 K c d (cosC w x0 x1) s0 s1 a0 a1 x0 x1
  | _ => leaf (hiC 524288 K s0 s1) (loD K s0) 0 0 (hiC 524288 K s0 s1 1048576) K c d (cosC w x0 x1) s0 s1 a0 a1 x0 x1)

/-- The check of one box for many small magnitudes; `one` if the norm of all magnitudes is `1`, otherwise the
norm of all but the largest. -/
def leafB (one : Bool) (c d w b0 b1 a0 a1 x0 x1 : ℕ) : Bool :=
  bif Nat.ble b0 a1 then
    bif one then leafS (dA a1) (Nat.add (mulU b1 b1) (mulU a1 a1)) (Nat.add (mulL b0 b0) (mulL a0 a0))
      c d (cosC w x0 x1) b0 b1 a0 a1 x0 x1
    else Nat.ble 1 a0 && leafS (dB a0 a1 b1) (mulU b1 b1) (mulL b0 b0) c d (cosC w x0 x1) b0 b1 a0 a1 x0 x1
  else true

/-- The check for `x ≥ X`; `M` is a bound of the density, `v` of `b 0 + b 1`, `q` of the square of the norm. -/
def tailOK (M c d q v X : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul 2 (mulU M X)) 838861) d) (mulU c q)) (mulL c (mulL X X)) &&
    (Nat.ble M (mulL c X) && Nat.ble v X)

/-- A cell of a row: upper end `a1`, range `X` of `x`, parameters, depth and tree. -/
structure Cell where
  a1 : ℕ
  X : ℕ
  K : ℕ
  c : ℕ
  d : ℕ
  w : ℕ
  fuel : ℕ
  tree : ℕ

/-- Conditions on the parameters. -/
def parK (kind K w s0 : ℕ) : Bool :=
  Nat.ble w 1646264 && (Nat.ble 1 s0 && match kind with
  | 1 => Nat.ble 806670 K
  | 2 => Nat.ble 734004 K && Nat.ble 2330169 s0
  | 3 => Nat.ble 734004 K
  | _ => (Nat.ble 766510 K && Nat.ble 1747627 s0) || (Nat.ble 744489 K && Nat.ble 1906502 s0))

/-- The check of a cell of the kinds `1` to `4`. -/
def cellK (kind s0 s1 a0 : ℕ) (z : Cell) : Bool :=
  parK kind z.K z.w s0 && (Nat.ble 1048576 a0 &&
    (tailOK 524288 z.c z.d (mulU s1 s1) (Nat.add z.a1 1048576) z.X &&
      Nat.ble 1 (run (leafK kind z.K z.c z.d z.w) z.fuel s0 s1 a0 z.a1 0 z.X z.tree)))

/-- The check of a cell for many small magnitudes. -/
def cellB (one : Bool) (b0 b1 a0 : ℕ) (z : Cell) : Bool :=
  (Nat.ble (mulU z.w b1) 1646264 && (bif one then Nat.ble z.a1 314572 else Nat.ble 1 a0 && Nat.ble b1 314572)) &&
    (tailOK (bif one then dA z.a1 0 else dB a0 z.a1 b1 0) z.c z.d 1048576 (Nat.add z.a1 b1) z.X &&
      Nat.ble 1 (run (leafB one z.c z.d z.w) z.fuel b0 b1 a0 z.a1 0 z.X z.tree))

/-- The check of a row of cells, one after the other from `a0` on. -/
def rowOK (cell : ℕ → Cell → Bool) : ℕ → List Cell → Bool
  | _, [] => true
  | a0, z :: l => cell a0 z && rowOK cell z.a1 l

/-- The upper end of a row. -/
def rowEnd : ℕ → List Cell → ℕ
  | a0, [] => a0
  | _, z :: l => rowEnd z.a1 l

end Shepp.Eval
